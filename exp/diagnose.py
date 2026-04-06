"""
诊断脚本：揭示当前合并树实现的根本问题
Diagnostic: reveal the sequential-absorption artifact in merge tree extraction

问题 1: BA/ER/WS 的合并树退化为顺序吸收（α_i = log(i)），
        不是真正的多重分形结构。
问题 2: α_max = ln(N)，随 N 线性发散，不满足标度不变性。
问题 3: 没有 ε 窗口，把"巨分支吸收"的平凡合并混入了分析。
"""

import sys
import pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))

if sys.platform == 'win32':
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')

import numpy as np
import networkx as nx
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from scipy.spatial.distance import squareform
from scipy.cluster.hierarchy import linkage
from collections import Counter


# ── 辅助：提取带尺度信息的完整合并树 ──────────────────────
def extract_merge_tree_full(G):
    """提取合并树，返回完整的尺度和规模信息。"""
    if not nx.is_connected(G):
        G = G.subgraph(max(nx.connected_components(G), key=len)).copy()
    N = G.number_of_nodes()
    nodes = list(G.nodes())
    node_idx = {v: i for i, v in enumerate(nodes)}

    length_dict = dict(nx.all_pairs_shortest_path_length(G))
    dist_matrix = np.zeros((N, N))
    for u in nodes:
        for v in nodes:
            dist_matrix[node_idx[u], node_idx[v]] = length_dict[u].get(v, 0)

    condensed = squareform(dist_matrix, checks=False)
    Z = linkage(condensed, method='single')

    cluster_sizes = {i: 1 for i in range(N)}
    events = []
    for i, ev in enumerate(Z):
        c1, c2 = int(ev[0]), int(ev[1])
        scale = ev[2]
        s1, s2 = cluster_sizes[c1], cluster_sizes[c2]
        a, b = max(s1, s2), min(s1, s2)
        events.append({'a': a, 'b': b, 'scale': scale,
                        'alpha': float(np.log(a/b)) if b < a else 0.0,
                        'rho': b/a})
        cluster_sizes[N + i] = s1 + s2
    return events, N


# ── 诊断 1: b 值分布（核心问题揭示）─────────────────────────
def diagnose_b_distribution(model='ba', N=300, seed=42):
    G = {'ba': nx.barabasi_albert_graph(N, 2, seed=seed),
         'er': nx.erdos_renyi_graph(N, 2*np.log(N)/N, seed=seed),
         'ws': nx.watts_strogatz_graph(N, 4, 0.3, seed=seed),
         'tree': nx.random_labeled_tree(N, seed=seed),
         'ladder': nx.ladder_graph(N//2)}[model]

    events, n = extract_merge_tree_full(G)

    b_vals = [e['b'] for e in events]
    scale_vals = [e['scale'] for e in events]
    alpha_vals = [e['alpha'] for e in events]

    b_counter = Counter(b_vals)
    frac_b1 = b_counter[1] / len(b_vals) if len(b_vals) > 0 else 0

    print(f"\n{'='*55}")
    print(f"Model: {model.upper()}, N={N}")
    print(f"{'='*55}")
    print(f"  Total merge events: {len(events)}")
    print(f"  b=1 (singleton absorption): {b_counter[1]} ({frac_b1:.1%})")
    print(f"  b=2: {b_counter.get(2,0)},  b≥3: {sum(v for k,v in b_counter.items() if k>=3)}")
    print(f"  Scale distribution: {Counter(int(s) for s in scale_vals)}")
    print(f"  α_min={min(alpha_vals):.3f}, α_max={max(alpha_vals):.3f}, Δα={max(alpha_vals)-min(alpha_vals):.3f}")
    print(f"  → Δα/ln(N) = {(max(alpha_vals)-min(alpha_vals))/np.log(N):.3f}  (→1 means trivial ln(N) artifact)")

    return events, n


# ── 诊断 2: α_max 随 N 的标度行为 ──────────────────────────
def diagnose_N_scaling():
    """真分形：α_max 有界；伪分形：α_max ~ ln(N)"""
    N_vals = [50, 100, 200, 400, 800, 1500]
    results = {}

    for model in ['ba', 'ws', 'tree']:
        alpha_maxes = []
        for N in N_vals:
            G = {'ba': nx.barabasi_albert_graph(N, 2, seed=0),
                 'ws': nx.watts_strogatz_graph(N, 4, 0.3, seed=0),
                 'tree': nx.random_labeled_tree(N, seed=0)}[model]
            evs, _ = extract_merge_tree_full(G)
            amax = max(e['alpha'] for e in evs)
            alpha_maxes.append(amax)
        results[model] = alpha_maxes
        print(f"\n{model.upper()} α_max vs N:")
        for N, am in zip(N_vals, alpha_maxes):
            print(f"  N={N:5d}: α_max={am:.3f}, ln(N)={np.log(N):.3f}, ratio={am/np.log(N):.3f}")

    return N_vals, results


# ── 诊断 3: 尺度分布（哪个 ε 包含了什么合并）─────────────
def diagnose_scale_distribution(N=500, seed=0):
    models = {
        'BA(N,2)': nx.barabasi_albert_graph(N, 2, seed=seed),
        'WS(N,4,0.3)': nx.watts_strogatz_graph(N, 4, 0.3, seed=seed),
        'Tree': nx.random_labeled_tree(N, seed=seed),
    }

    print("\n\n=== Scale distribution of merge events ===")
    for name, G in models.items():
        evs, _ = extract_merge_tree_full(G)
        by_scale = {}
        for e in evs:
            s = int(e['scale'])
            by_scale.setdefault(s, []).append(e)

        print(f"\n{name}:")
        for s in sorted(by_scale.keys()):
            grp = by_scale[s]
            b_vals = [e['b'] for e in grp]
            b1_frac = b_vals.count(1) / len(b_vals)
            alphas = [e['alpha'] for e in grp]
            print(f"  ε={s}: {len(grp):4d} events, "
                  f"b=1 frac={b1_frac:.0%}, "
                  f"α∈[{min(alphas):.2f},{max(alphas):.2f}]")


# ── 图形化诊断 ───────────────────────────────────────────────
def plot_diagnosis(save=True):
    fig = plt.figure(figsize=(14, 9))
    fig.suptitle('合并树分形分析诊断\nMerge Tree Fractal Diagnosis', fontsize=13, fontweight='bold')
    gs = gridspec.GridSpec(2, 3, figure=fig, hspace=0.4, wspace=0.35)

    N = 400
    models = {
        'BA':   nx.barabasi_albert_graph(N, 2, seed=0),
        'WS':   nx.watts_strogatz_graph(N, 4, 0.3, seed=0),
        'Tree': nx.random_labeled_tree(N, seed=0),
    }
    colors = {'BA': '#e74c3c', 'WS': '#27ae60', 'Tree': '#2980b9'}

    # 图1: α 分布对比（关键诊断）
    ax1 = fig.add_subplot(gs[0, :2])
    ax1.set_title('(a) Hölder 指数 α 分布对比\n真分形 α 应集中在某常数附近', fontsize=10)
    for name, G in models.items():
        evs, _ = extract_merge_tree_full(G)
        alphas = [e['alpha'] for e in evs if e['alpha'] > 0]
        ax1.hist(alphas, bins=40, density=True, alpha=0.5,
                 color=colors[name], label=name)
        ax1.axvline(np.mean(alphas), color=colors[name], linestyle='--', linewidth=1.5)
    ax1.axvline(np.log(2), color='k', linestyle=':', linewidth=1, label=f'ln(2)={np.log(2):.3f} (平衡分叉)')
    ax1.axvline(np.log(N), color='gray', linestyle=':', linewidth=1, label=f'ln(N)={np.log(N):.2f} (伪分形极限)')
    ax1.set_xlabel('α = log(a/b)', fontsize=10)
    ax1.set_ylabel('密度', fontsize=10)
    ax1.legend(fontsize=8)
    ax1.grid(True, alpha=0.3)

    # 图2: b 值分布（揭示顺序吸收）
    ax2 = fig.add_subplot(gs[0, 2])
    ax2.set_title('(b) 小分支规模 b 的分布\nb=1 主导 → 顺序吸收问题', fontsize=10)
    for name, G in models.items():
        evs, _ = extract_merge_tree_full(G)
        b_vals = [e['b'] for e in evs]
        counts = Counter(b_vals)
        xs = sorted(counts.keys())[:30]
        ys = [counts[x]/len(b_vals) for x in xs]
        ax2.semilogy(xs, ys, 'o-', color=colors[name], label=name, markersize=3)
    ax2.axvline(1, color='gray', linestyle='--', linewidth=1, alpha=0.5)
    ax2.set_xlabel('b（小分支规模）', fontsize=10)
    ax2.set_ylabel('比例（对数）', fontsize=10)
    ax2.legend(fontsize=8)
    ax2.grid(True, alpha=0.3)

    # 图3: α_max 随 N 的标度（伪分形 vs 真分形）
    ax3 = fig.add_subplot(gs[1, :2])
    ax3.set_title('(c) α_max 随 N 的标度行为\n伪分形: α_max ~ ln(N); 真分形: α_max 有界', fontsize=10)
    N_vals = [50, 100, 200, 400, 800]
    for name, model_fn in [('BA', lambda N: nx.barabasi_albert_graph(N, 2, seed=0)),
                            ('WS', lambda N: nx.watts_strogatz_graph(N, 4, 0.3, seed=0)),
                            ('Tree', lambda N: nx.random_labeled_tree(N, seed=0))]:
        amax_vals = []
        for N_ in N_vals:
            G_ = model_fn(N_)
            evs_, _ = extract_merge_tree_full(G_)
            amax_vals.append(max(e['alpha'] for e in evs_))
        ax3.plot(N_vals, amax_vals, 'o-', color=colors[name], label=name)

    lnN = [np.log(N_) for N_ in N_vals]
    ax3.plot(N_vals, lnN, 'k--', linewidth=1, alpha=0.7, label='ln(N) 参考线')
    ax3.set_xlabel('N（节点数）', fontsize=10)
    ax3.set_ylabel('α_max', fontsize=10)
    ax3.legend(fontsize=8)
    ax3.grid(True, alpha=0.3)

    # 图4: ε 尺度分布（合并事件在哪个尺度发生）
    ax4 = fig.add_subplot(gs[1, 2])
    ax4.set_title('(d) 合并事件的尺度分布\n大多数合并在 ε=1 发生', fontsize=10)
    N_diag = 400
    for name, G in models.items():
        evs, _ = extract_merge_tree_full(G)
        scales = [e['scale'] for e in evs]
        scale_counts = Counter(scales)
        xs = sorted(scale_counts.keys())
        ys = [scale_counts[x] for x in xs]
        ax4.bar([x + list(models.keys()).index(name)*0.2 for x in range(len(xs))],
                ys, width=0.2, color=colors[name], label=name, alpha=0.7)
    ax4.set_xlabel('合并尺度 ε', fontsize=10)
    ax4.set_ylabel('事件数', fontsize=10)
    ax4.legend(fontsize=8)
    ax4.grid(True, alpha=0.3)

    if save:
        out = pathlib.Path(__file__).parent / 'diagnosis.pdf'
        plt.savefig(out, dpi=150, bbox_inches='tight')
        print(f"\nDiagnosis figure saved: {out}")
    plt.show()


if __name__ == '__main__':
    print("=" * 60)
    print("合并树分形诊断 / Merge Tree Fractal Diagnosis")
    print("=" * 60)

    # 1. b 分布诊断
    for m in ['ba', 'ws', 'tree']:
        diagnose_b_distribution(m, N=300)

    # 2. N-scaling 诊断
    print("\n\n=== α_max N-scaling diagnostic ===")
    N_vals, scaling = diagnose_N_scaling()

    # 3. 尺度分布
    diagnose_scale_distribution(N=300)

    # 4. 绘图
    try:
        plot_diagnosis()
    except Exception as e:
        print(f"Plot skipped: {e}")

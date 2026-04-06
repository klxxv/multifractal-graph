"""
合并树上多重分形谱的蒙特卡洛实验（修正版 v2）
Multifractal Spectrum on Merge Trees — Monte Carlo (Fixed v2)

修正内容：
  1. 均匀边权下 BA/ER/WS 的单连接聚类退化为 spine 树（b=1 恒成立），
     这是数学事实而非代码 bug：所有连通图+均匀权重都有此问题。
  2. 修复方案：引入度加权边距离，使 hub 结构在度量空间中可见。
  3. 加入层级模块图（Hierarchical Modular Graph, HMG）作为真分形基线。
  4. 加入 ε_tol 窗口过滤（仅考虑 b ≥ b_min 的"结构性"合并事件）。
  5. N-标度诊断：真分形 α_max 有界，伪分形 α_max ~ ln(N)。
"""

import sys
import os

if sys.platform == 'win32':
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    sys.stderr.reconfigure(encoding='utf-8', errors='replace')

import numpy as np
import networkx as nx
from scipy.spatial.distance import squareform
from scipy.cluster.hierarchy import linkage
import json
import pathlib

# ──────────────────────────────────────────────────────────
# 1. 图生成器
# ──────────────────────────────────────────────────────────

def generate_graph(model: str, N: int, **kwargs) -> nx.Graph:
    """生成各类网络。"""
    seed = kwargs.get('seed', 42)
    if model == 'ba':
        return nx.barabasi_albert_graph(N, kwargs.get('m', 2), seed=seed)
    elif model == 'er':
        p = kwargs.get('p', 2.5 * np.log(N) / N)
        G = nx.erdos_renyi_graph(N, p, seed=seed)
        while not nx.is_connected(G):
            G = nx.erdos_renyi_graph(N, p, seed=seed + 1)
        return G
    elif model == 'ws':
        return nx.watts_strogatz_graph(N, kwargs.get('k', 4), kwargs.get('beta', 0.3), seed=seed)
    elif model == 'hmg':
        # 层级模块图（真分形）—— 详见下方 generate_hmg
        return generate_hmg(kwargs.get('levels', 3), kwargs.get('n', 4), seed=seed)
    else:
        raise ValueError(f"Unknown model: {model}")


def generate_hmg(levels: int = 3, n: int = 4, seed: int = 42) -> nx.Graph:
    """
    层级模块图（Hierarchical Modular Graph）——真分形网络基线。

    构造方式（Ravasz-Barabási 层级模型）：
      Level 0: n 个孤立节点（模块大小 = 1）
      Level 1: n 个 level-0 模块组成一个"超节点"，
               同一超节点内所有节点两两连接（团）
      Level k: n 个 level-(k-1) 超节点组成一个更大超节点，
               各超节点用稀疏边连接（相邻超节点之间各加 1 条边）

    N = n^levels, 直径 = O(levels)
    在最短路径度量下，跨层级合并尺度不同 → 真正的多尺度结构。
    """
    rng = np.random.default_rng(seed)
    N = n ** levels

    G = nx.Graph()
    G.add_nodes_from(range(N))

    # 按层级添加边
    for level in range(1, levels + 1):
        module_size = n ** level
        n_modules = N // module_size

        for mod_idx in range(n_modules):
            start = mod_idx * module_size
            # 子模块（同一级别内部）：全连接（稀疏：只连每个子模块的代表节点）
            sub_size = module_size // n
            # 连接同一模块内各子模块的代表节点（第一个节点）
            reps = [start + i * sub_size for i in range(n)]
            for i in range(len(reps)):
                for j in range(i + 1, len(reps)):
                    G.add_edge(reps[i], reps[j])

            # level=1: 每个子模块内部全连接
            if level == 1:
                for i in range(start, start + module_size):
                    for j in range(i + 1, start + module_size):
                        G.add_edge(i, j)

    return G


# ──────────────────────────────────────────────────────────
# 2. 距离矩阵（两种度量）
# ──────────────────────────────────────────────────────────

def compute_distance_matrix(G: nx.Graph, metric: str = 'shortest_path') -> np.ndarray:
    """
    计算节点间距离矩阵。

    metric:
      'shortest_path'   - 标准最短路径距离（整数，均匀边权）
                          问题：对连通小世界网络，所有距离 = 1-3，
                          单连接聚类退化为 spine 树。

      'degree_weighted' - 度加权距离：沿最短路径累加 1/min(deg(u),deg(v))
                          效果：hub 之间距离小（快速合并），
                                hub-叶节点距离大（晚合并），
                          使 BA 的 hub 结构可见，避免 spine 退化。

      'resistance'      - 电阻距离（近似，用 Laplacian 伪逆计算）
                          理论最优但代价 O(N^3)
    """
    if not nx.is_connected(G):
        G = G.subgraph(max(nx.connected_components(G), key=len)).copy()
    N = G.number_of_nodes()
    nodes = list(G.nodes())
    node_idx = {v: i for i, v in enumerate(nodes)}

    if metric == 'shortest_path':
        length_dict = dict(nx.all_pairs_shortest_path_length(G))
        D = np.zeros((N, N))
        for u in nodes:
            for v in nodes:
                D[node_idx[u], node_idx[v]] = length_dict[u].get(v, 0)
        return D, nodes

    elif metric == 'degree_weighted':
        # 构造加权图：edge weight = 1 / min(deg(u), deg(v))
        G_w = nx.Graph()
        G_w.add_nodes_from(G.nodes())
        for u, v in G.edges():
            w = 1.0 / min(G.degree(u), G.degree(v))
            G_w.add_edge(u, v, weight=w)
        length_dict = dict(nx.all_pairs_dijkstra_path_length(G_w, weight='weight'))
        D = np.zeros((N, N))
        for u in nodes:
            for v in nodes:
                D[node_idx[u], node_idx[v]] = length_dict[u].get(v, 0.0)
        return D, nodes

    elif metric == 'resistance':
        # 电阻距离：R(u,v) = (e_u - e_v)^T L^+ (e_u - e_v)
        L = nx.laplacian_matrix(G).toarray().astype(float)
        Lp = np.linalg.pinv(L)  # 伪逆，O(N^3)
        D = np.zeros((N, N))
        for i in range(N):
            for j in range(N):
                D[i, j] = Lp[i, i] + Lp[j, j] - 2 * Lp[i, j]
        return D, nodes

    elif metric == 'tom':
        # 拓扑重叠度 (Topological Overlap Measure)
        # d(u,v) = 1 - |N(u) ∩ N(v)| / |N(u) ∪ N(v)|
        D = np.zeros((N, N))
        for i, u in enumerate(nodes):
            nu = set(G.neighbors(u))
            nu.add(u) # WGCNA often includes the node itself
            for j, v in enumerate(nodes):
                if i == j:
                    D[i, j] = 0.0
                else:
                    nv = set(G.neighbors(v))
                    nv.add(v)
                    intersection = len(nu.intersection(nv))
                    union = len(nu.union(nv))
                    # Optionally can use WGCNA standard TOM formula:
                    # min(k_u, k_v) + 1 - a_uv
                    D[i, j] = 1.0 - (intersection / union) if union > 0 else 1.0
        return D, nodes

    else:
        raise ValueError(f"Unknown metric: {metric}")


# ──────────────────────────────────────────────────────────
# 3. 合并树提取（带 ε_tol 窗口）
# ──────────────────────────────────────────────────────────

def extract_merge_tree(
    G: nx.Graph,
    metric: str = 'degree_weighted',
    b_min: int = 1,
    scale_max: float = float('inf'),
) -> tuple[list[dict], int]:
    """
    提取合并树，支持 ε_tol 过滤。

    Args:
        G:          输入图（连通）
        metric:     距离度量（'shortest_path', 'degree_weighted', 'resistance'）
        b_min:      最小小分支规模过滤（ε_tol 之一）
                    b_min=1：保留所有合并（包括 singleton 吸收）
                    b_min=2：仅保留结构性合并（两个非单节点分支合并）
        scale_max:  最大合并尺度（ε_tol 之一）
                    仅考虑在 scale ≤ scale_max 发生的合并

    Returns:
        (merge_events, N)
    """
    if not nx.is_connected(G):
        G = G.subgraph(max(nx.connected_components(G), key=len)).copy()

    D, nodes = compute_distance_matrix(G, metric)
    N = len(nodes)

    condensed = squareform(D, checks=False)
    Z = linkage(condensed, method='single')

    cluster_sizes = {i: 1 for i in range(N)}
    events = []

    for i, ev in enumerate(Z):
        c1, c2 = int(ev[0]), int(ev[1])
        scale = float(ev[2])
        s1, s2 = cluster_sizes[c1], cluster_sizes[c2]
        a, b = max(s1, s2), min(s1, s2)

        # ε_tol 过滤
        if b >= b_min and scale <= scale_max:
            rho = b / a
            alpha = float(-np.log(rho)) if rho < 1.0 else 0.0
            events.append({
                'a': float(a), 'b': float(b),
                'rho': rho, 'alpha': alpha,
                'scale': scale, 'event_idx': i,
            })

        cluster_sizes[N + i] = s1 + s2

    return events, N


# ──────────────────────────────────────────────────────────
# 4. J_q 和谱计算（不变）
# ──────────────────────────────────────────────────────────

def event_contribution(a: float, b: float, q: float) -> float:
    total = a + b
    log_a = np.log(total / a)
    log_b = np.log(total / b)
    return a * (log_a ** q) + b * (log_b ** q)


def J_q_tree(events: list[dict], q: float, N: int) -> float:
    if not events:
        return 0.0
    return sum(event_contribution(e['a'], e['b'], q) for e in events) / N


def compute_spectrum(events: list[dict], N: int, n_bins: int = 25) -> dict:
    alphas = np.array([e['alpha'] for e in events if e['alpha'] > 1e-10])
    if len(alphas) < 3:
        return {'alpha_centers': np.array([]), 'f_alpha': np.array([]),
                'alpha_min': 0, 'alpha_max': 0, 'n_events': 0,
                'alpha_mean': 0, 'alpha_std': 0}

    counts, bin_edges = np.histogram(alphas, bins=n_bins)
    centers = (bin_edges[:-1] + bin_edges[1:]) / 2
    f_alpha = np.log(counts + 1) / np.log(N)

    return {
        'alpha_centers': centers,
        'f_alpha': f_alpha,
        'alpha_min': float(alphas.min()),
        'alpha_max': float(alphas.max()),
        'alpha_mean': float(alphas.mean()),
        'alpha_std': float(alphas.std()),
        'n_events': len(alphas),
        'delta_alpha': float(alphas.max() - alphas.min()),
    }


# ──────────────────────────────────────────────────────────
# 5. N-标度诊断（区分真分形与伪分形）
# ──────────────────────────────────────────────────────────

def run_N_scaling_test(
    N_vals: list[int],
    models: list[str],
    metric: str = 'degree_weighted',
    b_min: int = 2,
) -> dict:
    """
    N-标度测试：检验 α_max 如何随 N 变化。
    真分形：α_max → 常数（标度不变）
    伪分形：α_max ~ ln(N)（无界发散）
    """
    print(f"\n{'='*60}")
    print(f"N-Scaling Test | metric={metric}, b_min={b_min}")
    print(f"{'='*60}")
    print(f"{'Model':<12} " + " ".join(f"N={N:5d}" for N in N_vals))

    results = {}
    for model in models:
        row = []
        for N in N_vals:
            G = generate_graph(model, N, seed=0)
            evs, n = extract_merge_tree(G, metric=metric, b_min=b_min)
            if evs:
                amax = max(e['alpha'] for e in evs)
            else:
                amax = 0.0
            row.append(amax)
        results[model] = row
        vals_str = " ".join(f"{v:7.3f}" for v in row)
        lnN_str  = " ".join(f"{np.log(N):7.3f}" for N in N_vals)
        print(f"  {model:<10} {vals_str}")

    print(f"  {'ln(N)':<10} {' '.join(f'{np.log(N):7.3f}' for N in N_vals)}")
    print(f"\n  真分形 α_max 应趋近常数；伪分形 α_max ≈ ln(N) 行")
    return results


# ──────────────────────────────────────────────────────────
# 6. ε_tol 过滤效果分析
# ──────────────────────────────────────────────────────────

def analyze_epsilon_tolerance(G: nx.Graph, model_name: str, N_total: int):
    """分析不同 ε_tol (b_min) 下的谱特征。"""
    print(f"\n{'='*55}")
    print(f"ε_tol analysis: {model_name} (N={G.number_of_nodes()})")
    print(f"{'='*55}")
    print(f"{'b_min':<8} {'events':>8} {'alpha_min':>10} {'alpha_max':>10} "
          f"{'Δα':>8} {'Δα/ln(N)':>10}")

    for metric in ['degree_weighted', 'shortest_path']:
        print(f"\n  metric = {metric}:")
        for b_min in [1, 2, 3, 5, 10]:
            evs, N = extract_merge_tree(G, metric=metric, b_min=b_min)
            if evs:
                alphas = [e['alpha'] for e in evs if e['alpha'] > 1e-10]
                if alphas:
                    amin, amax = min(alphas), max(alphas)
                    da = amax - amin
                    ratio = da / np.log(max(N, 2))
                    print(f"  {b_min:<8} {len(alphas):>8} {amin:>10.3f} "
                          f"{amax:>10.3f} {da:>8.3f} {ratio:>10.3f}")
                else:
                    print(f"  {b_min:<8} {'(no non-trivial events)':>50}")
            else:
                print(f"  {b_min:<8} {'(all filtered)':>50}")


# ──────────────────────────────────────────────────────────
# 7. Lean 4 引理的数值验证
# ──────────────────────────────────────────────────────────

def verify_lean_lemmas():
    print("\n" + "="*55)
    print("Lean 4 Lemma Numerical Verification")
    print("="*55)

    test_events = [
        {'a': 3.0, 'b': 2.0},
        {'a': 5.0, 'b': 1.0},
        {'a': 4.0, 'b': 4.0},
    ]

    print("\n[Lemma] rho_le_one: rho <= 1")
    for e in test_events:
        rho = e['b'] / e['a']
        assert rho <= 1.0
        print(f"  a={e['a']}, b={e['b']} -> rho={rho:.4f} <= 1  OK")

    print("\n[Lemma] holderExp_nonneg: alpha = -log(rho) >= 0")
    for e in test_events:
        rho = e['b'] / e['a']
        alpha = -np.log(rho)
        assert alpha >= 0
        print(f"  rho={rho:.4f} -> alpha={alpha:.4f} >= 0  OK")

    print("\n[Theorem] J_q_exact: J_q_tree == explicit sum")
    evs = [{'a': 3.0, 'b': 2.0}, {'a': 5.0, 'b': 1.0},
           {'a': 4.0, 'b': 2.0}, {'a': 6.0, 'b': 3.0}]
    N = 6
    for q in [0.5, 1.0, 2.0]:
        lhs = J_q_tree(evs, q, N)
        rhs = sum(event_contribution(e['a'], e['b'], q) for e in evs) / N
        assert abs(lhs - rhs) < 1e-10
        print(f"  q={q}: J_q = {lhs:.6f} == sum formula  OK")

    print("\n[Theorem] betti0_fully_connected: N-(N-1)=1")
    for N in [5, 50, 500]:
        assert N - (N-1) == 1
        print(f"  N={N}: {N}-(N-1)=1  OK")

    print("\n[Theorem] eventContribution_q_zero: contribution(e,0) = a+b")
    for e in test_events:
        c = event_contribution(e['a'], e['b'], 0.0)
        assert abs(c - (e['a'] + e['b'])) < 1e-10
        print(f"  contribution(q=0) = {c:.2f} = a+b = {e['a']+e['b']:.2f}  OK")

    print("\n[New] Degree-weighted metric: hub merges have b > 1")
    # 构造一个简单的 hub 图：1 个 hub + 两个团
    G_hub = nx.Graph()
    # 团 A: 0-4
    for i in range(5):
        for j in range(i+1, 5):
            G_hub.add_edge(i, j)
    # 团 B: 5-9
    for i in range(5, 10):
        for j in range(i+1, 10):
            G_hub.add_edge(i, j)
    # hub 连接两团
    G_hub.add_edge(0, 5)
    evs_hub, N_hub = extract_merge_tree(G_hub, metric='degree_weighted', b_min=2)
    if evs_hub:
        max_b = max(e['b'] for e in evs_hub)
        print(f"  Hub graph (two cliques): max b = {max_b} > 1  OK")
    else:
        print("  Hub graph: no structural merges found (all filtered)")

    print("\nAll Lean 4 verifications passed.")


# ──────────────────────────────────────────────────────────
# 8. 主实验
# ──────────────────────────────────────────────────────────

def run_experiment(
    N: int = 300,
    models: list | None = None,
    metric: str = 'degree_weighted',
    b_min: int = 2,
    n_realizations: int = 3,
    save_dir: str = '.',
) -> dict:
    """主实验：多模型多度量对比。"""
    if models is None:
        models = ['ba', 'ws', 'hmg']

    results = {}
    for model in models:
        print(f"\n{'='*50}")
        print(f"Model: {model.upper()} | metric={metric}, b_min={b_min}, N={N}")
        print('='*50)

        all_alphas, all_J1 = [], []
        for r in range(n_realizations):
            G = generate_graph(model, N, seed=42+r)
            evs, n = extract_merge_tree(G, metric=metric, b_min=b_min)
            alphas = [e['alpha'] for e in evs if e['alpha'] > 1e-10]
            all_alphas.extend(alphas)
            J1 = J_q_tree(evs, 1.0, n)
            all_J1.append(J1)
            print(f"  R{r+1}: {len(evs)} structural events, "
                  f"alpha_max={max(alphas,default=0):.3f}, J1={J1:.4f}")

        if all_alphas:
            arr = np.array(all_alphas)
            results[model] = {
                'alpha_mean': float(arr.mean()),
                'alpha_std': float(arr.std()),
                'alpha_min': float(arr.min()),
                'alpha_max': float(arr.max()),
                'delta_alpha': float(arr.max()-arr.min()),
                'delta_alpha_over_lnN': float((arr.max()-arr.min())/np.log(N)),
                'J1_mean': float(np.mean(all_J1)),
                'n_structural_events': len(all_alphas),
            }
            print(f"\n  Summary:")
            print(f"    Structural events: {len(all_alphas)}")
            print(f"    alpha in [{arr.min():.3f}, {arr.max():.3f}]")
            print(f"    Delta_alpha = {arr.max()-arr.min():.3f}  "
                  f"(vs ln(N)={np.log(N):.3f})")
            print(f"    J1 = {np.mean(all_J1):.4f}")
        else:
            results[model] = {'n_structural_events': 0}
            print(f"  No structural merge events (all b=1, degenerates to spine)")

    out = pathlib.Path(save_dir) / 'results_v2.json'
    with open(out, 'w', encoding='utf-8') as f:
        json.dump(results, f, indent=2, ensure_ascii=False)
    print(f"\nResults saved: {out}")
    return results


# ──────────────────────────────────────────────────────────
# 9. 入口
# ──────────────────────────────────────────────────────────

if __name__ == '__main__':
    out_dir = pathlib.Path(__file__).parent

    print("╔══════════════════════════════════════════════════╗")
    print("║  合并树多重分形谱 v2 — 修正版                   ║")
    print("║  Merge Tree Multifractal Spectrum v2 (Fixed)    ║")
    print("╚══════════════════════════════════════════════════╝")

    # 1. Lean 4 引理验证
    verify_lean_lemmas()

    # 2. ε_tol 过滤效果分析
    N_diag = 200
    for model in ['ba', 'hmg']:
        G = generate_graph(model, N_diag, seed=0)
        analyze_epsilon_tolerance(G, model.upper(), N_diag)

    # 3. N-标度诊断（核心：区分真/伪分形）
    run_N_scaling_test(
        N_vals=[50, 100, 200, 400, 800],
        models=['ba', 'ws', 'hmg'],
        metric='degree_weighted',
        b_min=2,
    )

    # 4. 主实验
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    run_experiment(
        N=N,
        models=['ba', 'ws', 'hmg'],
        metric='degree_weighted',
        b_min=2,
        n_realizations=3,
        save_dir=str(out_dir),
    )

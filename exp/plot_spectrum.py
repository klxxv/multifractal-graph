"""
多重分形谱可视化脚本
Multifractal Spectrum Visualization

运行：
  python monte_carlo.py      # 先生成数据
  python plot_spectrum.py    # 再绘图

生成四张子图：
  1. f(α) 奇异谱（三种网络模型对比）
  2. Hölder 指数 α 的分布直方图
  3. J_q^tree 的 q 扫描（矩谱）
  4. τ(q) 标度指数曲线
"""

import numpy as np
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
import networkx as nx
import pathlib
import sys

# 将 monte_carlo 作为模块导入
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from monte_carlo import (
    generate_graph, extract_merge_tree, compute_spectrum,
    scan_q_spectrum, J_q_tree
)

# ──────────────────────────────────────────────────────────
# 配置
# ──────────────────────────────────────────────────────────

MODELS = {
    'ba': {'label': 'Barabasi-Albert (无标度)', 'color': '#e74c3c', 'marker': 'o'},
    'er': {'label': 'Erdős-Rényi (随机)',        'color': '#2980b9', 'marker': 's'},
    'ws': {'label': 'Watts-Strogatz (小世界)',   'color': '#27ae60', 'marker': '^'},
}

N = 400
N_REAL = 3    # 实现次数（用于平均）
N_BINS = 25
Q_RANGE = (-2.5, 2.5)

# ──────────────────────────────────────────────────────────
# 数据生成
# ──────────────────────────────────────────────────────────

def collect_data():
    data = {}
    for model in MODELS:
        print(f"Processing {model.upper()}...")
        all_events = []
        for r in range(N_REAL):
            G = generate_graph(model, N, seed=42 + r)
            events = extract_merge_tree(G)
            all_events.extend(events)

        n_nodes = N  # 近似
        data[model] = {
            'events': all_events,
            'spectrum': compute_spectrum(all_events, n_nodes, n_bins=N_BINS),
            'q_scan': scan_q_spectrum(all_events, n_nodes, q_range=Q_RANGE, n_q=51),
        }
    return data


# ──────────────────────────────────────────────────────────
# 绘图
# ──────────────────────────────────────────────────────────

def plot_all(data: dict, save_path: str = 'multifractal_spectrum.pdf'):
    fig = plt.figure(figsize=(14, 10))
    fig.suptitle(
        '合并树上的多重分形谱验证\nMerge Tree Multifractal Spectrum — Monte Carlo Validation',
        fontsize=13, fontweight='bold', y=0.98
    )

    gs = gridspec.GridSpec(2, 2, figure=fig, hspace=0.38, wspace=0.32)
    ax1 = fig.add_subplot(gs[0, 0])  # f(α) 谱
    ax2 = fig.add_subplot(gs[0, 1])  # α 分布
    ax3 = fig.add_subplot(gs[1, 0])  # J_q(q)
    ax4 = fig.add_subplot(gs[1, 1])  # τ(q)

    # ── 图1：f(α) 奇异谱 ──────────────────────────────────
    ax1.set_title('(a) 奇异谱 f(α)', fontsize=11, pad=8)
    for model, cfg in MODELS.items():
        spec = data[model]['spectrum']
        ac = spec['alpha_centers']
        fa = spec['f_alpha']
        mask = fa > 0
        if mask.sum() > 1:
            ax1.plot(ac[mask], fa[mask], color=cfg['color'],
                     marker=cfg['marker'], markersize=4,
                     linewidth=1.8, label=cfg['label'])

    ax1.set_xlabel('Hölder 指数 α = -log(ρ)', fontsize=10)
    ax1.set_ylabel('f(α) = log(N_α)/log(N)', fontsize=10)
    ax1.legend(fontsize=8, loc='lower center')
    ax1.axhline(y=1, color='gray', linestyle='--', linewidth=0.8, alpha=0.6,
                label='f=1（最高维奇异集）')
    ax1.set_ylim(bottom=0)
    ax1.grid(True, alpha=0.3)

    # ── 图2：α 分布直方图 ─────────────────────────────────
    ax2.set_title('(b) Hölder 指数 α 的分布', fontsize=11, pad=8)
    for model, cfg in MODELS.items():
        alphas = [e['alpha'] for e in data[model]['events'] if e['alpha'] > 0]
        ax2.hist(alphas, bins=40, density=True, alpha=0.55,
                 color=cfg['color'], label=cfg['label'])
        # 标注均值
        mu = np.mean(alphas)
        ax2.axvline(mu, color=cfg['color'], linestyle='--', linewidth=1.2)

    ax2.set_xlabel('α', fontsize=10)
    ax2.set_ylabel('密度 (归一化)', fontsize=10)
    ax2.legend(fontsize=8)
    ax2.grid(True, alpha=0.3)

    # ── 图3：J_q(q) 矩谱 ─────────────────────────────────
    ax3.set_title('(c) 矩谱 J_q(q)', fontsize=11, pad=8)
    for model, cfg in MODELS.items():
        qs = data[model]['q_scan']
        q_vals = qs['q']
        J_vals = qs['J_q']
        ax3.semilogy(q_vals, J_vals, color=cfg['color'],
                     linewidth=1.8, label=cfg['label'])

    ax3.axvline(x=0, color='gray', linestyle=':', linewidth=0.8)
    ax3.axvline(x=1, color='gray', linestyle='--', linewidth=0.8, alpha=0.6)
    ax3.set_xlabel('矩阶 q', fontsize=10)
    ax3.set_ylabel('J_q^tree（对数尺度）', fontsize=10)
    ax3.legend(fontsize=8)
    ax3.grid(True, alpha=0.3)

    # ── 图4：τ(q) 标度指数 ───────────────────────────────
    ax4.set_title('(d) 标度指数 τ(q)', fontsize=11, pad=8)
    for model, cfg in MODELS.items():
        qs = data[model]['q_scan']
        q_vals = qs['q']
        tau_vals = qs['tau_q']
        mask = np.isfinite(tau_vals)
        ax4.plot(q_vals[mask], tau_vals[mask], color=cfg['color'],
                 linewidth=1.8, label=cfg['label'])

    # 单分形参考线：τ(q) = q - 1（纯标度）
    q_ref = np.linspace(Q_RANGE[0], Q_RANGE[1], 100)
    ax4.plot(q_ref, q_ref - 1, 'k--', linewidth=0.8, alpha=0.5,
             label='τ=q-1（单分形基准）')
    ax4.axhline(y=0, color='gray', linestyle=':', linewidth=0.6)
    ax4.set_xlabel('矩阶 q', fontsize=10)
    ax4.set_ylabel('τ(q) = log(J_q·N)/log(N)', fontsize=10)
    ax4.legend(fontsize=8)
    ax4.grid(True, alpha=0.3)

    # 添加理论注释框
    theory_text = (
        "核心定理（PDF §1）：\n"
        r"$J_q^{tree} = \frac{1}{N}\sum_{i=1}^{N-1}$"
        "\n"
        r"$\left[a_i\!\left(\log\frac{a_i+b_i}{a_i}\right)^{\!q}\!\!\!+\,b_i\!\left(\log\frac{a_i+b_i}{b_i}\right)^{\!q}\right]$"
    )
    fig.text(0.5, 0.01, theory_text, ha='center', va='bottom',
             fontsize=8.5, style='italic',
             bbox=dict(boxstyle='round,pad=0.4', facecolor='lightyellow',
                       edgecolor='orange', alpha=0.8))

    plt.savefig(save_path, dpi=150, bbox_inches='tight')
    print(f"Figure saved to: {save_path}")
    plt.show()


# ──────────────────────────────────────────────────────────
# 额外：单次详细分析（用于论文图）
# ──────────────────────────────────────────────────────────

def plot_single_network(model: str = 'ba', N: int = 1000):
    """对单个网络进行详细的多重分形分析。"""
    print(f"\nDetailed analysis: {model.upper()}, N={N}")
    G = generate_graph(model, N, seed=0)
    events = extract_merge_tree(G)

    alphas = np.array([e['alpha'] for e in events if e['alpha'] > 0])
    print(f"  Merge events: {len(events)}")
    print(f"  α range: [{alphas.min():.3f}, {alphas.max():.3f}]")
    print(f"  α mean ± std: {alphas.mean():.3f} ± {alphas.std():.3f}")

    # J_q 扫描
    q_data = scan_q_spectrum(events, N, q_range=(-3, 3), n_q=61)
    print(f"  J_q(q=0) = {J_q_tree(events, 0.0, N):.4f}")
    print(f"  J_q(q=1) = {J_q_tree(events, 1.0, N):.6f}  [Shannon entropy]")
    print(f"  J_q(q=2) = {J_q_tree(events, 2.0, N):.4f}")

    spec = compute_spectrum(events, N, n_bins=30)
    print(f"\n  f(α) spectrum computed over {spec['n_events']} non-trivial events.")


# ──────────────────────────────────────────────────────────
# 入口
# ──────────────────────────────────────────────────────────

if __name__ == '__main__':
    out_dir = pathlib.Path(__file__).parent
    save_path = str(out_dir / 'multifractal_spectrum.pdf')

    try:
        plt.rcParams['font.family'] = ['Microsoft YaHei', 'DejaVu Sans']
    except Exception:
        pass

    print("Collecting data for all models...")
    data = collect_data()

    print("\nPlotting...")
    plot_all(data, save_path=save_path)

    # 详细单网络分析
    plot_single_network('ba', N=800)

#set page(paper: "a4", margin: 2cm)
#set text(font: ("New Computer Modern", "SimSun"), size: 10pt)
#set heading(numbering: "1.1")

// --- 定理环境样式 ---
#let theorem_box(title, body, fill_color: rgb("#f0f4ff"), stroke_color: blue.darken(20%)) = {
  rect(
    width: 100%,
    fill: fill_color,
    stroke: 0.5pt + stroke_color,
    inset: 10pt,
    radius: 3pt
  )[
    #text(weight: "bold")[#title] \
    #body
  ]
}

#let definition_box(title, body) = theorem_box(title, body, fill_color: rgb("#fff0f5"), stroke_color: rgb("#901e8c"))
#let lemma_box(title, body) = theorem_box(title, body, fill_color: rgb("#f8fffb"), stroke_color: rgb("#146e32"))
#let corollary_box(title, body) = theorem_box(title, body, fill_color: rgb("#fffcf5"), stroke_color: orange.darken(20%))

// 定义常用数学宏 (使用 Typst 2026 推荐的变量命名方式)
#let GH = $sans("GH")$
#let Jq = $cal(J)_q$
#let tauh = $hat(tau)$
#let phitl = $tilde(phi)_0$
#let lmax = $lambda_max$
#let dgap = $Delta lambda$
#let Bvr = $italic("B")(v, r)$
#let Cve = $italic("C")(v, epsilon)$
#let VRe = $cal(R)_epsilon$
#let kmax = $k_max$
#let vhub = $v^*$
#let gKPZ = $gamma_sans("KPZ")$

#align(center)[
  #text(size: 24pt, weight: "bold")[有限图上的多重分形谱理论] \
  #v(0.5em)
  #text(size: 14pt)[$gamma > 2$ 无标度网络的完整形式化表述] \
  #v(1.5em)
]

#rect(fill: rgb("#f9f9f9"), stroke: 0.5pt + gray, inset: 12pt)[
  #text(weight: "bold")[摘要：] 本文针对度分布满足幂律 $P("deg"(v)=k) approx C k^(-gamma) (gamma > 2)$ 的无标度网络，建立有限图上多重分形谱理论的完整形式化框架。核心贡献包括：(1) 通过 Vietoris--Rips filtration 的 Fisher 信息 #Jq(epsilon) 建立从持久同调直接计算分形维数的信息论路径；(2) 在树、有环图、无穷极限三类结构上给出 #tauh(q) 的精确封闭表达式；(3) 利用热力学形式主义将规范化函数 $phi(n)$ 的唯一性化归为 Ruelle 定理；(4) 处理强耦合区的发散问题，并在 $2 < gamma <= 3$ 给出精确公式 $#tauh(q) = sigma^(gamma-2) (q^(gamma-2) - q)$。
]

#outline(indent: 2em)

= 基础设置与符号约定

== 图的基本对象
贯穿全文，$G=(V,E)$ 表示有限连通无向简单图，节点数 $N=|V|$。赋予图距离（最短路径距离）$d_G: V times V arrow ZZ_(>=0)$。

#definition_box("定义 1.1 (图的代数结构)", [
  设 $A$ 为邻接矩阵，$D = "diag"("deg"(v_i))$ 为度矩阵，$L = D - A$ 为图拉普拉斯。
  $A$ 的特征值记为 $#lmax = lambda_1 >= lambda_2 >= dots >= lambda_N$，谱间隙 $#dgap = #lmax - lambda_2$。
])

#definition_box("定义 1.2 (非二部连通性)", [
  称 $G$ 是*非二部连通图*，若 $G$ 连通且不是二部图。在此条件下，#lmax 是 $A$ 的单重最大特征值，且对应特征向量 $bold(x) = (x_v)$ 满足 $x_v > 0$。
])

== 核心量的定义

#definition_box("定义 1.3 (度分布与无标度条件)", [
  称 $G$ 的度分布满足*无标度条件*（参数 $gamma > 2$），若存在 $C_0 > 0$ 使得：
  $ P("deg"(v) = k) approx C_0 k^(-gamma), quad k arrow infinity $
  最大度节点（Hub 节点）记为 #vhub, 其度数 $#kmax approx N^(1/(gamma-1))$。
])

#definition_box("定义 1.4 (体积增长条件)", [
  称 $G$ 满足*体积增长条件*（参数 $d_f > 0$），若存在 $c_1, c_2 > 0$ 使得对所有 $v in V, r >= 1$：
  $ c_1 r^(d_f) <= |B(v, r)| <= c_2 r^(d_f) $
  游走维数 $d_w >= 2$ 由热核衰减 $K_v(v, t) approx t^(-d_f/d_w)$ 定义。
])

= 树上的精确多重分形展开

#theorem_box("定理 2.1 (树上的 " + $#Jq$ + " 精确公式)", [
  对于树 $T$，
  $ #Jq^"tree" = 1/N sum_(i=1)^(N-1) [ a_i (log (a_i + b_i)/a_i)^q + b_i (log (a_i + b_i)/b_i)^q ] $
  其中 $a_i, b_i$ 为第 $i$ 次合并的两个分支大小。
])

主要阶展开 $rho_i = b_i / a_i << 1$：
$ #Jq^"tree" approx 1/N sum_(i=1)^(N-1) b_i (log a_i/b_i)^q $
局部维数：$alpha(v) approx log(a_i/b_i)$。多重分形谱由分支比分布完全决定。

= 有限有环图的修正

设 $G$ 是在生成树 $T$ 上添加 $m$ 条额外边得到的图，$H_1(G) approx ZZ^m$。

#theorem_box("定理 3.1 (Jq 的加性分解)", [
  在几何分离条件下（各环直径 $<<$ 树的直径）：
  $ #Jq^G = #Jq^T + #Jq^"cycle", quad #Jq^"cycle" = 1/N sum_(j=1)^m sum_(v in "cycle"_j) (Delta alpha_j(v))^q $
  当 $m = O(1)$ 时，环的贡献是有限阶修正。
])

= 生长规则与无穷分形

层级复制规则：$G_(n+1)$ 由 $k$ 个 $G_n$ 副本拼接，$|V(G_n)| = N_0 k^n$。

#theorem_box("定理 4.1 (phi(n) 的渐近唯一性)", [
  若两个规范化函数 $phi_1, phi_2$ 均使极限有限，则 $phi_1(n) / phi_2(n) arrow C$ ($n arrow infinity$)。
  对层级复制规则，$phi(n) = N_0 k^n dot n hat(cal(J))_q approx (log 2)^q / k$。
])

= 热力学形式主义

#definition_box("定义 5.1 (压力函数)", [
  势函数族 $phi_q(v) = -q log "deg"(v)$，转移算子 $cal(L)_q = A D^(-q)$。
  压力函数 $P(q) = log rho(cal(L)_q)$。
])

#theorem_box("定理 5.2 (tauh 与压力函数)", [
  $ #tauh(q) = -[P(q) - P(0) - q P'(0)] $
])

#corollary_box("推论 5.3 (Legendre 对偶)", [
  $ f(alpha) = min_q [q alpha + P(q)] - P(0) $
])

= GH 距离框架与信息度量

#theorem_box("定理 6.1 (GH 距离的显式界)", [
  $ #GH(pi_0(#VRe), G / cal(B)(l)) <= l + epsilon $
])

#definition_box("定义 6.2 (tau 空间度量)", [
  $ hat(d)_tau(G_1, G_2) = (integral_(-infinity)^(+infinity) e^(-q^2/2) (#tauh_1(q) - #tauh_2(q))^2 d q)^(1/2) $
])

= 重整化群分析

$beta$ 函数：$beta_n(v) = log(x_v^(n+1) / x_v^n)$。
#theorem_box("定理 7.1 (图版 Bowen 方程)", [
  $ sum_(i=1)^k r_("eff",i)^(d_f) = 1, quad r_("eff",i) = "diam"(G_n^((i))) / "diam"(G_(n+1)) $
  等价于 $P(-d_f dot #phitl^*) = 0$。
])

= 共形场论：RG 不动点处的精确谱

#theorem_box("定理 8.1 (KPZ 多重分形谱)", [
  在 CFT 不动点处（二维平面图，$#dgap arrow 0$）：
  $ #tauh(q) = (#gKPZ q^2) / (1 - #gKPZ q) $
])

= 强耦合区的处理：gamma > 2 的完整理论

== 强耦合发散
$#phitl(#vhub) = log x_#vhub approx (log N) / (2(gamma-1)) arrow infinity$。微扰 RG 失效。

== 大-N 展开与 Dyson 方程
$ G(v, u; z) = G_0(v, u; z) + K / (z - K G_0(#vhub, #vhub; z)) G_0(v, #vhub) G_0(#vhub, u) $
在 $K arrow infinity$ 时，$#tauh^"hub"(q) arrow 0$，Hub 贡献在热力学极限下不相关。

== Kondo 类比：临界尺度
$epsilon_K = epsilon_0 exp(-1 / (2 rho_G K))$。当 $epsilon < epsilon_K$ 时进入强耦合区，Hub 形成 Kondo 簇。

== 副本方法：精确 Burgers 方程
势函数分布 $P(phi, epsilon)$ 满足：
$ (partial P) / (partial log epsilon) = -1/2 partial / (partial phi) [ P partial / (partial phi) P - partial^2 / (partial phi^2) P ] $
通过 Cole-Hopf 变换可化为热方程求解。

== 随机矩阵理论与极值统计
#theorem_box("定理 9.2 (最大特征值的涨落分布)", [
  (i) $gamma > 4$：Tracy-Widom 分布。
  (ii) $2 < gamma < 4$：Fréchet 分布：$P(#lmax - E[#lmax] > t) approx t^(-(gamma-2))$。
])

== 空腔方法：精确局部解
#theorem_box("定理 9.3 (势函数分布的解析解)", [
  (i) $gamma > 3$：$nu(h) approx cal(N)(h_bar, sigma_h^2)$。
  (ii) $2 < gamma <= 3$：稳定分布 $cal(S)(gamma-2, 1, mu, sigma)$。
])

#theorem_box("定理 9.4 (强耦合多重分形谱)", [
  强多重分形 ($2 < gamma <= 3$): $#tauh(q) = sigma^(gamma-2) (q^(gamma-2) - q)$。
])

= 主定理：完整的 tauh(q) 表达式

#theorem_box("定理 10.1 (主定理)", [
  $ #tauh(q) = cases(
    q(q-1)/2 sigma_h^2 + O(q^3 sigma_h^3) & quad gamma > 3,
    sigma^(gamma-2) (q^(gamma-2) - q) & quad 2 < gamma <= 3,
    "未定义" (#lmax " 发散") & quad gamma <= 2
  ) $
])

= 各方法的汇总与开放问题

- **方法汇总**：大-N 展开（严格）、Kondo 类比（定性）、副本方法（RSB 内严格）、空腔方法（精确）。
- **开放问题**：$gamma <= 2$ 的非交换几何描述、稠密图交叉项的完整表达。

#pagebreak()
= 附录 A：关键不等式汇总

1. GH 距离改进界：$#GH <= (l+epsilon)(1 + C(l/"diam"(G))^(d_f))$。
2. 热核误差界：$|#Jq^"heat" - #Jq^"step"| = O(epsilon^(2/d_w-1))$。
3. 强耦合区误差嵌套：$Delta d_f approx (C delta^(1/d_w)) / (2 d_f) (1 + (Delta d_w) / d_w^2 |log delta|)$。

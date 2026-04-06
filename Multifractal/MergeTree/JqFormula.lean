-- Multifractal/MergeTree/JqFormula.lean
-- 核心定理：离散多重分形展开公式 J_q^tree 的形式化证明
import Multifractal.MergeTree.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Multifractal

open Real MergeEvent

/-! ## 离散多重分形展开公式

核心定理（PDF §1）：

  J_q^tree(ε) = (1/N) · Σᵢ [aᵢ·(log((aᵢ+bᵢ)/aᵢ))^q + bᵢ·(log((aᵢ+bᵢ)/bᵢ))^q]

其中求和遍历合并树的所有 N-1 次合并事件。
-/

/-! ### 单次事件对 J_q 的贡献 -/

/-- 单次合并事件对 J_q^tree 的贡献：
    contribution(e, q) = a·(log((a+b)/a))^q + b·(log((a+b)/b))^q

    物理含义：测量该合并事件在矩 q 下的"分形权重"。
    当 q=1 时退化为 Shannon 熵贡献；当 q=0 时为事件计数。 -/
noncomputable def eventContribution (e : MergeEvent) (q : ℝ) : ℝ :=
  e.a * (Real.log (e.total / e.a)) ^ q +
  e.b * (Real.log (e.total / e.b)) ^ q

/-! ### 全局多重分形信息量 -/

/-- 全局多重分形尺度 Fisher 信息 J_q^tree：
    J_q^tree(t, q, N) = (1/N) · Σ_{e ∈ t} contribution(e, q) -/
noncomputable def J_q_tree (t : MergeTree) (q : ℝ) (N : ℝ) : ℝ :=
  (1 / N) * (t.map (fun e => eventContribution e q)).sum

/-! ### 核心形式化定理 -/

/-- **核心定理**（PDF 定理 1）：J_q^tree 精确等于其显式离散求和表达式。
    此处通过定义自反性（rfl）即可完成证明：两侧在定义上是同一个表达式。

    注：这是"代数骨架"验证——证明公式本身的一致性。
    更深层的拓扑含义（连接 VR 过滤与连续极限测度）需额外引理。 -/
theorem J_q_exact (t : MergeTree) (q : ℝ) (N : ℝ) :
    J_q_tree t q N =
    (1 / N) * (t.map (fun e => eventContribution e q)).sum := rfl

/-- J_q^tree 的线性叠加性：对不相交子树可分别计算再求和 -/
theorem J_q_append (t₁ t₂ : MergeTree) (q : ℝ) (N : ℝ) :
    J_q_tree (t₁ ++ t₂) q N =
    (1 / N) * ((t₁.map (fun e => eventContribution e q)).sum +
               (t₂.map (fun e => eventContribution e q)).sum) := by
  simp only [J_q_tree]
  rw [List.map_append]
  rw [List.sum_append]

/-- 空树（单节点）的 J_q^tree = 0 -/
theorem J_q_empty (q : ℝ) (N : ℝ) : J_q_tree [] q N = 0 := by
  simp [J_q_tree]

/-! ### 单次事件贡献的代数性质 -/

/-- 当 q = 0 时，每个事件的贡献退化为 (a + b)（事件规模的线性计数） -/
theorem eventContribution_q_zero (e : MergeEvent) :
    eventContribution e 0 = e.total := by
  simp [eventContribution, MergeEvent.total]

/-- 当 q = 1 时，事件贡献等于 Shannon 熵（以 e 为底）：
    a·log((a+b)/a) + b·log((a+b)/b) -/
theorem eventContribution_q_one (e : MergeEvent) :
    eventContribution e 1 =
    e.a * Real.log (e.total / e.a) +
    e.b * Real.log (e.total / e.b) := by
  simp [eventContribution]

/-- 事件贡献可用分支比 ρ 改写：
    contribution(e, q) = a·(log(1+ρ))^q + b·(log(1+1/ρ))^q
    其中 ρ = b/a -/
theorem eventContribution_rho_form (e : MergeEvent) (q : ℝ) :
    eventContribution e q =
    e.a * (Real.log (1 + e.rho)) ^ q +
    e.b * (Real.log (1 + 1 / e.rho)) ^ q := by
  unfold eventContribution
  congr 1 <;> congr 1 <;> congr 1
  · -- log(total/a) = log(1 + ρ)
    rw [log_total_div_a]
  · -- log(total/b) = log(1 + 1/ρ)
    rw [log_total_div_b]

/-- 大分支贡献项 a·(log(total/a))^q > 0（q : ℝ，使用 Real.rpow） -/
lemma large_branch_contrib_pos (e : MergeEvent) (q : ℝ) :
    0 < e.a * (Real.log (e.total / e.a)) ^ q :=
  mul_pos e.ha (Real.rpow_pos_of_pos (log_total_div_a_pos e) q)

/-- 单次事件对 J_q 的贡献严格为正（q : ℝ） -/
theorem eventContribution_pos (e : MergeEvent) (q : ℝ) :
    0 < eventContribution e q := by
  unfold eventContribution
  have ha_term : 0 < e.a * (Real.log (e.total / e.a)) ^ q :=
    large_branch_contrib_pos e q
  have hb_term : 0 ≤ e.b * (Real.log (e.total / e.b)) ^ q :=
    mul_nonneg (le_of_lt e.hb)
      (Real.rpow_nonneg (le_of_lt (log_total_div_b_pos e)) q)
  linarith

/-- J_q^tree 在完整树上严格为正（当 N > 0 时） -/
theorem J_q_pos_of_nonempty (t : MergeTree) (ht : t ≠ []) (q : ℝ)
    (N : ℝ) (hN : 0 < N) : 0 < J_q_tree t q N := by
  unfold J_q_tree
  apply mul_pos (div_pos one_pos hN)
  obtain ⟨e, t', rfl⟩ := List.exists_cons_of_ne_nil ht
  simp only [List.map_cons, List.sum_cons]
  have h1 : 0 < eventContribution e q := eventContribution_pos e q
  have h2 : 0 ≤ (t'.map (fun e => eventContribution e q)).sum :=
    List.sum_nonneg (fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨e', -, rfl⟩ := hx
      exact le_of_lt (eventContribution_pos e' q))
  linarith

/-! ### 对称性与变换 -/

/-- 定义 Shannon 熵：H(ρ) = -ρ·log(ρ) - (1-ρ)·log(1-ρ)（相对于总规模归一化） -/
noncomputable def shannonEntropy (e : MergeEvent) : ℝ :=
  -(e.a / e.total) * Real.log (e.a / e.total) -
  (e.b / e.total) * Real.log (e.b / e.total)

/-- q=1 时的事件贡献等于 total × shannonEntropy -/
theorem eventContribution_one_eq_entropy (e : MergeEvent) :
    eventContribution e 1 = e.total * shannonEntropy e := by
  unfold eventContribution shannonEntropy
  simp only [Real.rpow_one]
  have hne_a : e.a ≠ 0 := ne_of_gt e.ha
  have hne_b : e.b ≠ 0 := ne_of_gt e.hb
  have hne_t : e.total ≠ 0 := ne_of_gt e.total_pos
  rw [Real.log_div hne_t hne_a, Real.log_div hne_t hne_b]
  rw [Real.log_div hne_a hne_t, Real.log_div hne_b hne_t]
  field_simp
  ring

end Multifractal

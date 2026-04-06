-- Multifractal/MergeTree/Basic.lean
-- 合并树的核心代数结构定义
import Multifractal.BasicSetup.Basic

namespace Multifractal

/-! ## 合并事件与合并树

Vietoris-Rips (VR) 过滤过程中，随尺度 ε 增大，连通分支依次合并。
每次合并事件由两个连通分支组成：大分支（规模 a）吸收小分支（规模 b）。

该结构是 0 维持久同调 H₀ 的离散记录：每次合并对应一个 H₀ 生成元"消亡"。
-/

/-- 单次拓扑合并事件：记录 VR 复形中两个连通分支的合并。
    a = 大分支节点数（实数化），b = 小分支节点数，满足 b ≤ a。 -/
structure MergeEvent where
  /-- 大分支节点数（实数化） -/
  a : ℝ
  /-- 小分支节点数（实数化） -/
  b : ℝ
  /-- 大分支节点数为正 -/
  ha : 0 < a
  /-- 小分支节点数为正 -/
  hb : 0 < b
  /-- 约定：b ≤ a（b 为较小分支） -/
  hab : b ≤ a

namespace MergeEvent

/-- 分支比 ρ = b/a ∈ (0, 1]：小分支与大分支的规模比 -/
noncomputable def rho (e : MergeEvent) : ℝ := e.b / e.a

/-- 合并后的总规模 a + b -/
noncomputable def total (e : MergeEvent) : ℝ := e.a + e.b

/-- 局部 Hölder 指数 α = -log(ρ) = log(a/b) ≥ 0
    α = 0 对应完全平衡的合并（a = b），α 大意味着极不平衡的合并。 -/
noncomputable def holderExp (e : MergeEvent) : ℝ := -Real.log e.rho

/-! ### 基本代数性质 -/

/-- 分支比严格为正 -/
lemma rho_pos (e : MergeEvent) : 0 < e.rho :=
  div_pos e.hb e.ha

/-- 分支比 ≤ 1（因为 b ≤ a） -/
lemma rho_le_one (e : MergeEvent) : e.rho ≤ 1 :=
  div_le_one_of_le₀ e.hab (le_of_lt e.ha)

/-- 合并后总规模严格为正 -/
lemma total_pos (e : MergeEvent) : 0 < e.total :=
  add_pos e.ha e.hb

/-- 大分支规模 < 总规模 -/
lemma a_lt_total (e : MergeEvent) : e.a < e.total := by
  unfold total; linarith [e.hb]

/-- 小分支规模 < 总规模 -/
lemma b_lt_total (e : MergeEvent) : e.b < e.total := by
  unfold total; linarith [e.ha]

/-- 总规模 / 大分支 > 1 -/
lemma total_div_a_gt_one (e : MergeEvent) : 1 < e.total / e.a := by
  rw [one_lt_div e.ha]
  simp [total]; linarith [e.hb]

/-- 总规模 / 小分支 > 1 -/
lemma total_div_b_gt_one (e : MergeEvent) : 1 < e.total / e.b := by
  rw [one_lt_div e.hb]
  simp [total]; linarith [e.ha]

/-- Hölder 指数非负（因为 ρ ∈ (0,1]，log(ρ) ≤ 0） -/
lemma holderExp_nonneg (e : MergeEvent) : 0 ≤ e.holderExp := by
  unfold holderExp
  linarith [log_nonpos_of_le_one e.rho_pos e.rho_le_one]

/-- 完全平衡合并（a = b）时，ρ = 1，Hölder 指数 = 0 -/
lemma holderExp_eq_zero_of_balanced (e : MergeEvent) (heq : e.a = e.b) :
    e.holderExp = 0 := by
  unfold holderExp rho
  rw [← heq, div_self (ne_of_gt e.ha), Real.log_one, neg_zero]

/-- log(total/a) = log(1 + ρ)，用于重写事件贡献 -/
lemma log_total_div_a (e : MergeEvent) :
    Real.log (e.total / e.a) = Real.log (1 + e.rho) := by
  unfold total rho
  have ha := ne_of_gt e.ha
  congr 1; field_simp

/-- log(total/b) = log(1 + 1/ρ) = log((a+b)/b) -/
lemma log_total_div_b (e : MergeEvent) :
    Real.log (e.total / e.b) = Real.log (1 + 1 / e.rho) := by
  unfold total rho
  have hb := ne_of_gt e.hb
  have ha := ne_of_gt e.ha
  congr 1; field_simp; ring

/-- log(total/a) > 0（因为 total/a > 1） -/
lemma log_total_div_a_pos (e : MergeEvent) : 0 < Real.log (e.total / e.a) :=
  Real.log_pos e.total_div_a_gt_one

/-- log(total/b) > 0（因为 total/b > 1） -/
lemma log_total_div_b_pos (e : MergeEvent) : 0 < Real.log (e.total / e.b) :=
  Real.log_pos e.total_div_b_gt_one

end MergeEvent

/-! ## 合并树 -/

/-- 合并树：N 个节点构成的网络中恰好有 N-1 次合并事件的有序列表 -/
abbrev MergeTree := List MergeEvent

namespace MergeTree

/-- 完整合并树：恰好包含 N-1 次事件（从 N 个分支合并为 1 个） -/
def isComplete (t : MergeTree) (N : ℕ) : Prop :=
  t.length = N - 1 ∧ 0 < N

/-- 空树（单节点网络，无需合并） -/
def empty : MergeTree := []

/-- 将新合并事件追加到树中 -/
def cons (e : MergeEvent) (t : MergeTree) : MergeTree := e :: t

/-- 完整树的节点数 = 事件数 + 1 -/
theorem nodeCount_eq_events_plus_one (t : MergeTree) (N : ℕ)
    (hc : t.isComplete N) : t.length + 1 = N := by
  obtain ⟨hlen, hN⟩ := hc
  omega

end MergeTree

end Multifractal

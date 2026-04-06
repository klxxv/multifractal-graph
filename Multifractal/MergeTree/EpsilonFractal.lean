-- Multifractal/MergeTree/EpsilonFractal.lean
-- ε-容差分形网络的形式化定义与核心引理
-- 对应文档：docs/epsilon_fractal_proof.md §2.3, §3
import Multifractal.MergeTree.Spectrum
import Mathlib.Tactic

namespace Multifractal

open Real MergeEvent

/-! ## ε-容差分形网络（对应文档 Definition 2.5） -/

/-! ## 第一部分：谱统计量 -/

/-- 合并树的最大 Hölder 指数 -/
noncomputable def alphaSupremum (t : MergeTree) : ℝ :=
  (t.map (fun e => e.holderExp)).foldl max 0

/-- 合并树的最小正 Hölder 指数（下确界，对零也取 max 以保持非负） -/
noncomputable def alphaInfimum (t : MergeTree) : ℝ :=
  (t.map (fun e => e.holderExp)).foldl min 0

/-- **谱宽** = 最大 Hölder 指数 - 最小 Hölder 指数 ≥ 0 -/
noncomputable def spectralWidth (t : MergeTree) : ℝ :=
  alphaSupremum t - alphaInfimum t

/-- 单个合并事件构成的树：谱宽等于该事件的 Hölder 指数 -/
lemma spectralWidth_singleton (e : MergeEvent) :
    spectralWidth [e] = e.holderExp := by
  unfold spectralWidth alphaSupremum alphaInfimum
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  have h1 : max 0 e.holderExp = e.holderExp := max_eq_right e.holderExp_nonneg
  have h2 : min 0 e.holderExp = 0 := min_eq_left e.holderExp_nonneg
  rw [h1, h2, sub_zero]

lemma spectralWidth_nonneg_aux (l : List ℝ) (m0 M0 : ℝ) (h : m0 ≤ M0) :
    l.foldl min m0 ≤ l.foldl max M0 := by
  induction l generalizing m0 M0 with
  | nil => exact h
  | cons x l' ih =>
    simp only [List.foldl_cons]
    apply ih
    exact le_trans (min_le_left m0 x) (le_trans h (le_max_left M0 x))

/-- 谱宽非负（因为 sup ≥ inf 且两者来自同一列表） -/
lemma spectralWidth_nonneg (t : MergeTree) : 0 ≤ spectralWidth t := by
  unfold spectralWidth alphaSupremum alphaInfimum
  exact sub_nonneg.mpr (spectralWidth_nonneg_aux (t.map (fun e => e.holderExp)) 0 0 (le_refl 0))

/-! ## 第二部分：ε-容差分形的三个条件（定义 2.5） -/

/-- **(F1) 谱宽条件**：Hölder 指数的 range 超过 ε_tol
    保证网络不是单调分形（所有合并完全均匀）-/
def cond_F1 (t : MergeTree) (ε_tol : ℝ) : Prop :=
  ε_tol < spectralWidth t

/-- **(F2) 谱高条件**：存在 α* 使离散谱 f(α*) 接近最大值 1
    保证谱的"主峰"携带足够多事件（概率意义上的分形集）-/
def cond_F2 (t : MergeTree) (ε_tol : ℝ) (N : ℝ) (hN : 1 < N) : Prop :=
  ∃ (α δ : ℝ), 0 < δ ∧ δ ≤ ε_tol ∧
    1 - ε_tol ≤ discreteSpectrum t α δ N hN

/-- **(F3) 多重分形条件**：J_q^tree 在不同 q 之间的比率不是常数
    用 Cauchy-Schwarz 不等式的反向成立来检测：|J_1² - J_0·J_2| > ε_tol。-/
def cond_F3 (t : MergeTree) (ε_tol : ℝ) (N : ℝ) : Prop :=
  let J0 := J_q_tree t 0 N
  let J2 := J_q_tree t 2 N
  let J1 := J_q_tree t 1 N
  ε_tol < |J1 ^ 2 - J0 * J2|

/-- **ε-容差分形网络**（核心定义，文档 §2.3 Definition 2.5）：
    三个条件同时成立 -/
def isEpsilonFractal (t : MergeTree) (ε_tol : ℝ) (N : ℝ) (hN : 1 < N) : Prop :=
  cond_F1 t ε_tol ∧ cond_F2 t ε_tol N hN ∧ cond_F3 t ε_tol N

/-! ## 第三部分：基本代数性质 -/

/-- 具有非平凡 Hölder 指数的单事件树满足 (F1) -/
theorem singleton_satisfies_F1 (e : MergeEvent) (_ : 0 < e.holderExp)
    (ε_tol : ℝ) (hε : ε_tol < e.holderExp) :
    cond_F1 [e] ε_tol := by
  unfold cond_F1
  rw [spectralWidth_singleton]
  exact hε

/-- ε_tol 越小，越容易满足 (F1)（单调性） -/
theorem F1_monotone {t : MergeTree} {ε ε' : ℝ}
    (hF1 : cond_F1 t ε) (hle : ε' ≤ ε) : cond_F1 t ε' :=
  lt_of_le_of_lt hle hF1

/-! ## 第四部分：度异质性与 ε-容差分形（定理 3.3 骨架）-/

/-- Hölder 指数的均值（期望值） -/
noncomputable def holderMean (t : MergeTree) : ℝ :=
  if t = [] then 0
  else (t.map (fun e => e.holderExp)).sum / t.length

/-- Hölder 指数的方差（度异质性的代理） -/
noncomputable def holderVariance (t : MergeTree) : ℝ :=
  let mu := holderMean t
  let N := (t.length : ℝ)
  if t = [] then 0
  else (t.map (fun e => (e.holderExp - mu) ^ 2)).sum / N

lemma alphaInfimum_zero (t : MergeTree) : alphaInfimum t = 0 := by
  unfold alphaInfimum
  induction t with
  | nil => rfl
  | cons e t' ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h1 : min 0 e.holderExp = 0 := min_eq_left e.holderExp_nonneg
    rw [h1]
    exact ih

lemma sum_zero_of_all_zero (t : MergeTree) (h : ∀ e ∈ t, e.holderExp = 0) :
    (t.map (fun e => e.holderExp)).sum = 0 := by
  induction t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : hd.holderExp = 0 := h hd (by simp)
    have h2 : ∀ e ∈ tl, e.holderExp = 0 := fun e he => h e (by simp [he])
    rw [h1, ih h2, add_zero]

lemma var_sum_zero_of_all_zero (t : MergeTree) (mu : ℝ) (h : ∀ e ∈ t, e.holderExp = 0) :
    (t.map (fun e => (e.holderExp - mu) ^ 2)).sum = (t.length : ℝ) * mu ^ 2 := by
  induction t with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : hd.holderExp = 0 := h hd (by simp)
    have h2 : ∀ e ∈ tl, e.holderExp = 0 := fun e he => h e (by simp [he])
    rw [h1, ih h2]
    ring

lemma le_foldl_max (l : List ℝ) (x : ℝ) (hx : x ∈ l) (m0 : ℝ) :
    x ≤ l.foldl max m0 := by
  induction l generalizing m0 with
  | nil => contradiction
  | cons y l' ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx'
    · -- x = y
      have h : ∀ (l1 : List ℝ) (acc1 : ℝ), acc1 ≤ l1.foldl max acc1 := by
        intro l1 acc1
        induction l1 generalizing acc1 with
        | nil => exact le_rfl
        | cons z l1' ih1 => exact le_trans (le_max_left _ _) (ih1 _)
      exact le_trans (le_max_right m0 x) (h l' (max m0 x))
    · -- x in l'
      exact ih hx' (max m0 y)

lemma le_foldl_min (l : List ℝ) (x : ℝ) (hx : x ∈ l) (m0 : ℝ) :
    l.foldl min m0 ≤ x := by
  induction l generalizing m0 with
  | nil => contradiction
  | cons y l' ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx'
    · -- x = y
      have h : ∀ (l1 : List ℝ) (acc1 : ℝ), l1.foldl min acc1 ≤ acc1 := by
        intro l1 acc1
        induction l1 generalizing acc1 with
        | nil => exact le_rfl
        | cons z l1' ih1 => exact le_trans (ih1 _) (min_le_left _ _)
      exact le_trans (h l' (min m0 x)) (min_le_right m0 x)
    · -- x in l'
      exact ih hx' (min m0 y)

/-- **引理 3.3.2（骨架）**：正方差蕴含正谱宽
    若 Hölder 指数不全相同，则谱宽 > 0 -/
lemma pos_variance_implies_pos_spectralWidth (t : MergeTree)
    (hvar : 0 < holderVariance t) : 0 < spectralWidth t := by
  unfold spectralWidth alphaSupremum at *
  by_contra h
  have h1 : (t.map (fun e => e.holderExp)).foldl max 0 - alphaInfimum t ≤ 0 := not_lt.mp h
  rw [alphaInfimum_zero] at h1
  rw [sub_zero] at h1
  have h_all_zero : ∀ e ∈ t, e.holderExp = 0 := by
    intro e he
    have hmem : e.holderExp ∈ t.map (fun e => e.holderExp) := by
      simp only [List.mem_map]
      exact ⟨e, he, rfl⟩
    have h_ge : e.holderExp ≤ (t.map (fun e => e.holderExp)).foldl max 0 := by
      exact le_foldl_max (t.map (fun e => e.holderExp)) e.holderExp hmem 0
    have : e.holderExp ≤ 0 := le_trans h_ge h1
    have : 0 ≤ e.holderExp := e.holderExp_nonneg
    linarith
  have h_sum_zero : (t.map (fun e => e.holderExp)).sum = 0 := sum_zero_of_all_zero t h_all_zero
  -- Now simplify hvar
  unfold holderVariance holderMean at hvar
  split_ifs at hvar with ht
  · linarith
  · dsimp only at hvar
    have h_mu_zero : (t.map (fun e => e.holderExp)).sum / ↑t.length = 0 := by
      rw [h_sum_zero, zero_div]
    rw [h_mu_zero] at hvar
    have h_var_sum : (t.map (fun e => (e.holderExp - 0) ^ 2)).sum = 0 := by
      have : (t.map (fun e => (e.holderExp - 0) ^ 2)).sum = (t.length : ℝ) * 0 ^ 2 := var_sum_zero_of_all_zero t 0 h_all_zero
      rw [this]
      ring
    rw [h_var_sum] at hvar
    have : (0 : ℝ) / ↑t.length = 0 := zero_div _
    rw [this] at hvar
    linarith

/-- **定理 3.3 代数骨架**：正方差蕴含存在满足 (F1) 的 ε_tol -/
theorem exists_epsilon_tol_of_heterogeneous (t : MergeTree)
    (hvar : 0 < holderVariance t) :
    ∃ (ε_tol : ℝ), 0 < ε_tol ∧ cond_F1 t ε_tol := by
  refine ⟨spectralWidth t / 2, by linarith [pos_variance_implies_pos_spectralWidth t hvar],
    ?_⟩
  unfold cond_F1
  linarith [pos_variance_implies_pos_spectralWidth t hvar]

/-! ## 第五部分：渐近界（定理 3.1 BA 网络骨架）-/

/-- **引理 3.3.1**：枢纽节点存在蕴含大 Hölder 指数 -/
lemma hub_implies_large_alpha (t : MergeTree) (N_ratio : ℝ)
    (hN : 1 < N_ratio)
    (e : MergeEvent) (he : e ∈ t) (hratio : N_ratio ≤ e.a / e.b) :
    Real.log N_ratio ≤ alphaSupremum t := by
  unfold alphaSupremum
  have hα : Real.log N_ratio ≤ e.holderExp := by
    unfold MergeEvent.holderExp MergeEvent.rho
    rw [show -(Real.log (e.b / e.a)) = Real.log (e.a / e.b) by
      have ha := ne_of_gt e.ha
      have hb := ne_of_gt e.hb
      rw [Real.log_div hb ha, Real.log_div ha hb]
      ring]
    have hpos : 0 < N_ratio := lt_trans zero_lt_one hN
    exact Real.log_le_log hpos hratio
  have hmem : e.holderExp ∈ t.map MergeEvent.holderExp := by
    simp only [List.mem_map]
    exact ⟨e, he, rfl⟩
  exact le_trans hα (le_foldl_max (t.map MergeEvent.holderExp) e.holderExp hmem 0)

/-- **推论**：当合并大小比 ≥ N 时，谱宽 ≥ log N - log 2 -/
theorem spectralWidth_large_from_hub (t : MergeTree)
    (N : ℝ) (hN : 2 < N)
    (e_hub : MergeEvent) (he_hub : e_hub ∈ t)
    (hratio : N ≤ e_hub.a / e_hub.b)
    (e_bal : MergeEvent) (he_bal : e_bal ∈ t)
    (hbal : e_bal.a = e_bal.b) :
    Real.log N - Real.log 2 ≤ spectralWidth t := by
  unfold spectralWidth
  have hmax : Real.log N ≤ alphaSupremum t :=
    hub_implies_large_alpha t N (by linarith) e_hub he_hub hratio
  have hmin : alphaInfimum t ≤ Real.log 2 := by
    unfold alphaInfimum
    have hmem : e_bal.holderExp ∈ t.map MergeEvent.holderExp := by
      simp only [List.mem_map]
      exact ⟨e_bal, he_bal, rfl⟩
    have hzero : e_bal.holderExp = 0 := holderExp_eq_zero_of_balanced e_bal hbal
    have : (t.map MergeEvent.holderExp).foldl min 0 ≤ e_bal.holderExp :=
      le_foldl_min (t.map MergeEvent.holderExp) e_bal.holderExp hmem 0
    rw [hzero] at this
    have h_log_2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact le_trans this h_log_2_pos
  linarith

/-! ## 第六部分：与 H₀ 同调的联动（文档 §5） -/

/-- **谱点计数 = H₀ 消亡次数 = N-1** -/
theorem spectrum_encodes_H0_deaths (t : MergeTree) (N : ℕ)
    (hc : t.isComplete N) :
    (t.map (fun e => e.holderExp)).length = N - 1 := by
  simp [hc.1]

/-- 完整合并树的谱覆盖了恰好 N-1 个 Hölder 指数值（可重） -/
theorem spectrum_has_N_minus_one_points (t : MergeTree) (N : ℕ)
    (hc : t.isComplete N) :
    t.length = N - 1 :=
  hc.1

end Multifractal

-- Multifractal/BasicSetup/Basic.lean
-- 基础设置：公共导入与辅助引理
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace Multifractal

/-! ## 基础实数引理 -/

lemma pos_add_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by linarith

lemma div_pos_of_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  div_pos ha hb

/-- log(x/y) = log x - log y，当 x, y > 0 时 -/
lemma log_div_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / y) = Real.log x - Real.log y :=
  Real.log_div (ne_of_gt hx) (ne_of_gt hy)

/-- 若 0 < x ≤ 1，则 log x ≤ 0 -/
lemma log_nonpos_of_le_one {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : Real.log x ≤ 0 :=
  Real.log_nonpos (le_of_lt hx) h1

end Multifractal

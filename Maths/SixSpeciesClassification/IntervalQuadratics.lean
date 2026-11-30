import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact interval positivity for the polynomial gaps arising after mixture
weight elimination. Coefficients may have either sign unless constrained.
-/
namespace Maths.SixSpeciesClassification.IntervalQuadratics

/-- A concave quadratic with positive endpoints is positive throughout a
nondegenerate closed interval. The left endpoint is normalized to zero. -/
theorem concave_positive_between
    (a b c L x : ℝ) (ha : a ≤ 0) (hL : 0 < L)
    (hx : 0 ≤ x) (hxL : x ≤ L)
    (hzero : 0 < c) (hend : 0 < a * L ^ 2 + b * L + c) :
    0 < a * x ^ 2 + b * x + c := by
  have hneg : 0 ≤ -a := neg_nonneg.mpr ha
  have hremaining : 0 ≤ L - x := sub_nonneg.mpr hxL
  have hrest : 0 ≤ -a * L * x * (L - x) := by positivity
  have hsum : 0 < (L - x) * c + x * (a * L ^ 2 + b * L + c) := by
    rcases eq_or_lt_of_le hx with h | h
    · subst x
      simpa using mul_pos hL hzero
    · have hfirst : 0 ≤ (L - x) * c := by positivity
      exact add_pos_of_nonneg_of_pos hfirst (mul_pos h hend)
  have hid : L * (a * x ^ 2 + b * x + c) =
      (L - x) * c + x * (a * L ^ 2 + b * L + c) +
        (-a * L * x * (L - x)) := by ring
  have hscaled : 0 < L * (a * x ^ 2 + b * x + c) := by
    rw [hid]
    exact add_pos_of_pos_of_nonneg hsum hrest
  exact (mul_pos_iff_of_pos_left hL).mp hscaled

/-- With strict concavity, nonnegative endpoint values suffice in the open
interval. This includes coefficient domains whose limiting endpoint vanishes. -/
theorem strictly_concave_positive_inside
    (a b c L x : ℝ) (ha : a < 0) (hL : 0 < L)
    (hx : 0 < x) (hxL : x < L)
    (hzero : 0 ≤ c) (hend : 0 ≤ a * L ^ 2 + b * L + c) :
    0 < a * x ^ 2 + b * x + c := by
  have hneg : 0 < -a := neg_pos.mpr ha
  have hremaining : 0 < L - x := sub_pos.mpr hxL
  have hrest : 0 < -a * L * x * (L - x) := by positivity
  have hsum : 0 ≤ (L - x) * c + x * (a * L ^ 2 + b * L + c) := by positivity
  have hid : L * (a * x ^ 2 + b * x + c) =
      (L - x) * c + x * (a * L ^ 2 + b * L + c) +
        (-a * L * x * (L - x)) := by ring
  have hscaled : 0 < L * (a * x ^ 2 + b * x + c) := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos hsum hrest
  exact (mul_pos_iff_of_pos_left hL).mp hscaled

end Maths.SixSpeciesClassification.IntervalQuadratics

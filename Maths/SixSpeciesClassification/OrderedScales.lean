import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-! Exact additive witnesses for multiplicative order and distance comparisons. -/
namespace Maths.SixSpeciesClassification.OrderedScales

/-- A positive interaction magnitude supplies one common additive log gain. -/
theorem log_product (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Real.logb 2 (a*x) = Real.logb 2 a + Real.logb 2 x :=
  Real.logb_mul ha.ne' hx.ne'

/-- Each comparison made in the positive magnitude chart has the same truth
value after taking the base-two logarithm. -/
theorem log_order (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a < b ↔ Real.logb 2 a < Real.logb 2 b :=
  (Real.logb_lt_logb_iff (by norm_num) ha hb).symm

theorem log_double (a : ℝ) (ha : 0 < a) :
    Real.logb 2 (2*a) = Real.logb 2 a + 1 := by
  rw [log_product 2 a (by norm_num) ha, Real.logb_self_eq_one (by norm_num), add_comm]

/-- Strictly positive absolute differences use the identical log gain as the
coordinates, even when their signed differences are both negative. -/
theorem log_distance (a x y : ℝ) (ha : 0 < a) (hxy : x ≠ y) :
    Real.logb 2 |a*x-a*y| = Real.logb 2 a + Real.logb 2 |x-y| := by
  rw [←mul_sub, abs_mul, abs_of_pos ha]
  exact log_product a |x-y| ha (abs_pos.mpr (sub_ne_zero.mpr hxy))

/-- The exact simultaneous comparison encoded for two nonzero scaled differences. -/
theorem compare_distances (a b x y u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxy : x ≠ y) (huv : u ≠ v) :
    |a*x-a*y| < |b*u-b*v| ↔
      Real.logb 2 a + Real.logb 2 |x-y| < Real.logb 2 b + Real.logb 2 |u-v| := by
  rw [←log_distance a x y ha hxy, ←log_distance b u v hb huv]
  apply log_order
  · rw [←mul_sub, abs_mul, abs_of_pos ha]
    exact mul_pos ha (abs_pos.mpr (sub_ne_zero.mpr hxy))
  · rw [←mul_sub, abs_mul, abs_of_pos hb]
    exact mul_pos hb (abs_pos.mpr (sub_ne_zero.mpr huv))

end Maths.SixSpeciesClassification.OrderedScales

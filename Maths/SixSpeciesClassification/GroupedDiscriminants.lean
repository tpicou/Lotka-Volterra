import Maths.SixSpeciesClassification.PrincipalGrowth
import Mathlib.Tactic.Linarith

/-! The real-algebra step in the grouped occupation-polynomial certificate. -/
namespace Maths.SixSpeciesClassification.GroupedDiscriminants

/-- If the squared negative part is bounded by four times the product of two
nonnegative groups, their sum pays for the entire negative part. -/
theorem grouped_nonnegative {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : n ^ 2 ≤ 4 * a * b) : 0 ≤ a + b - n := by
  by_contra! hneg
  have hsum : 0 < n + (a + b) := by linarith
  have hdiff : 0 < n - (a + b) := by linarith
  nlinarith [mul_pos hdiff hsum, sq_nonneg (a - b)]

/-- A remaining monomial that is positive on a mass stratum makes the whole
minor strictly positive there. -/
theorem grouped_positive {a b n r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : n ^ 2 ≤ 4 * a * b) (hr : 0 < r) : 0 < r + (a + b - n) :=
  add_pos_of_pos_of_nonneg hr (grouped_nonnegative ha hb h)

end Maths.SixSpeciesClassification.GroupedDiscriminants

import Maths.SixSpeciesClassification.Covariance

/-! Linear constraints on weighted abundances, interaction inputs and endpoint growth. -/
namespace Maths.SixSpeciesClassification.WeightedReturns

open Maths.SixSpeciesClassification.Covariance

noncomputable section
variable {I K : Type*}

/-- The same weights lift every observation in a normalized growth row.
The equality at a protected species is obtained by substituting its zero mean. -/
theorem lift_growth_row [Fintype I] [Fintype K] (w : K → ℝ) (x : I → K → ℝ) (a : I → ℝ) (r : ℝ)
    (hw : ∑ s, w s = 1) :
    (∀ s, w s * (r + ∑ j, a j * x j s) =
      w s * r + ∑ j, a j * (w s * x j s)) ∧
    (∑ s, (w s * r + ∑ j, a j * (w s * x j s))) =
      r + ∑ j, a j * mean w (x j) := by
  have row (s : K) : w s * (r + ∑ j, a j * x j s) =
      w s * r + ∑ j, a j * (w s * x j s) := by
    simp only [mul_add, Finset.mul_sum, mul_left_comm (w s)]
  refine ⟨row, ?_⟩
  simp_rw [← row]
  exact mean_affine w x a r hw

/-- A shared positive interaction preserves the full order of weighted inputs,
including ties, independently of how the weights vary across nodes. -/
theorem input_order (w x : K → ℝ) (a : ℝ) (ha : 0 < a) (s t : K) :
    (w s * (a * x s) < w t * (a * x t) ↔ w s * x s < w t * x t) ∧
    (w s * (a * x s) = w t * (a * x t) ↔ w s * x s = w t * x t) := by
  simp only [mul_left_comm (w s) a, mul_left_comm (w t) a,
    mul_lt_mul_iff_right₀ ha, mul_right_inj' (ne_of_gt ha), and_self]

end
end Maths.SixSpeciesClassification.WeightedReturns

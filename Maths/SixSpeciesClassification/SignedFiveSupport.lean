import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sign-aware weight elimination for the positive-input five-support proof.
The two missing-species loss coefficients need not be equal or have the
same sign. Case-specific formulas and positivity certificates are separate.
-/
namespace Maths.SixSpeciesClassification.SignedFiveSupport

/-- If both loss coefficients are nonnegative, upper bounds on both
corresponding weights can be substituted into the mean-growth inequality. -/
theorem eliminate_nonnegative_losses
    (G C₁ C₂ α β γ η t v s z : ℝ)
    (hG : 0 ≤ G) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (ht : t ≤ α) (hv : β ≤ v) (hz : z ≤ γ * (1 + t))
    (hs : s ≤ η * z) (hrow : G * v ≤ C₁ * s + C₂ * z) :
    G * β ≤ (C₁ * η + C₂) * γ * (1 + α) := by
  have hv' := mul_le_mul_of_nonneg_left hv hG
  have hs' := mul_le_mul_of_nonneg_left hs hC₁
  have hcoef : 0 ≤ C₁ * η + C₂ := by positivity
  have hz' := mul_le_mul_of_nonneg_left hz hcoef
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (C₁ * η + C₂) * γ by positivity)
  nlinarith only [hv', hs', hrow, hz', ht']

/-- A nonpositive loss coefficient contributes nonpositive mass to the
right side. Dropping it gives a valid necessary bound without substituting
an upper bound through a negative multiplier. -/
theorem drop_nonpositive_loss
    (G C₁ C₂ α β γ t v s z : ℝ)
    (hG : 0 ≤ G) (hC₁ : C₁ ≤ 0) (hC₂ : 0 ≤ C₂) (hγ : 0 ≤ γ)
    (ht : t ≤ α) (hv : β ≤ v) (hz : z ≤ γ * (1 + t))
    (hs : 0 ≤ s) (hrow : G * v ≤ C₁ * s + C₂ * z) :
    G * β ≤ C₂ * γ * (1 + α) := by
  have hloss := mul_nonpos_of_nonpos_of_nonneg hC₁ hs
  have hv' := mul_le_mul_of_nonneg_left hv hG
  have hz' := mul_le_mul_of_nonneg_left hz hC₂
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ C₂ * γ by positivity)
  nlinarith only [hloss, hv', hrow, hz', ht']

end Maths.SixSpeciesClassification.SignedFiveSupport

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weight elimination used by the two four-support exclusions.

This formalizes the generic inequality step. The face formulas and positive
polynomial certificate are checked separately by `four_supports.py`; no claim
is made here to formalize the whole analytic or dynamical argument.
-/
namespace Maths.SixSpeciesClassification.FourSupportReduction

/-- Four coordinate inequalities for a positive mixture imply the
denominator-free necessary inequality used in the 42-support branch. -/
theorem eliminate_weights
    (A B C D E₁ E₂ F G H u v w : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h3 : A ≤ B * u) (h4 : D * w ≤ C)
    (h5 : G * u ≤ H * v) (h1 : E₁ * u + E₂ * v ≤ F * w) :
    D * A * (E₁ * H + E₂ * G) ≤ F * C * B * H := by
  have h5' := mul_le_mul_of_nonneg_left h5 hE₂
  have h1' := mul_le_mul_of_nonneg_right h1 hH
  have hmix : (E₁ * H + E₂ * G) * u ≤ F * w * H := by
    nlinarith only [h5', h1']
  have hL : 0 ≤ E₁ * H + E₂ * G := by positivity
  have h3' := mul_le_mul_of_nonneg_right h3 hL
  have hmix' := mul_le_mul_of_nonneg_left hmix hB
  have hbound : A * (E₁ * H + E₂ * G) ≤ B * F * w * H := by
    nlinarith only [h3', hmix']
  have hbound' := mul_le_mul_of_nonneg_left hbound hD
  have h4' := mul_le_mul_of_nonneg_right h4 (show 0 ≤ B * F * H by positivity)
  nlinarith only [hbound', h4']

/-- Dropping the positive growth contribution at support 44 gives the
weaker bound used when the growth numerator G is nonpositive. -/
theorem drop_positive_term
    (A B C D E₁ E₂ F u v w : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂) (hv : 0 ≤ v) (hF : 0 ≤ F)
    (h3 : A ≤ B * u) (h4 : D * w ≤ C)
    (h1 : E₁ * u + E₂ * v ≤ F * w) :
    D * A * E₁ ≤ F * C * B := by
  have hdrop : E₁ * u ≤ F * w := by nlinarith [mul_nonneg hE₂ hv]
  have h3' := mul_le_mul_of_nonneg_right h3 hE₁
  have hdrop' := mul_le_mul_of_nonneg_left hdrop hB
  have hbound : A * E₁ ≤ B * F * w := by nlinarith only [h3', hdrop']
  have hbound' := mul_le_mul_of_nonneg_left hbound hD
  have h4' := mul_le_mul_of_nonneg_right h4 (show 0 ≤ B * F by positivity)
  nlinarith only [hbound', h4']

end Maths.SixSpeciesClassification.FourSupportReduction

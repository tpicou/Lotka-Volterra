import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Common inequality steps for the five-support extensions.

The exact face equations and pattern-specific applicability conditions are
verified separately. These statements do not formalize the full permanence
argument or its root enumeration.
-/
namespace Maths.SixSpeciesClassification.FiveSupportReduction

/-- Four scalar weight bounds imply the necessary five-support inequality. -/
theorem eliminate_weights
    (G C α β γ η t v s z : ℝ)
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (ht : t ≤ α) (hv : β ≤ v) (hz : z ≤ γ * (1 + t))
    (hs : s ≤ η * z) (hrow : G * v ≤ C * (s + z)) :
    G * β ≤ C * (1 + η) * γ * (1 + α) := by
  have hv' := mul_le_mul_of_nonneg_left hv hG
  have hs' : s + z ≤ (1 + η) * z := by nlinarith only [hs]
  have hrow' := mul_le_mul_of_nonneg_left hs' hC
  have hcoef : 0 ≤ C * (1 + η) := by positivity
  have hz' := mul_le_mul_of_nonneg_left hz hcoef
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ C * (1 + η) * γ by positivity)
  nlinarith only [hv', hrow, hrow', hz', ht']

/-- A physical-face comparison forces a bound incompatible with a second
positive resident. The nonpositive invasion hypothesis may be an equality. -/
theorem incompatible_faces
    (W D Q E r : ℝ)
    (hW : 0 < W) (hD : W < D) (hQ : 0 < Q) (hE : 0 ≤ E)
    (hlower : (Q + E) * D ≤ r * W) (hupper : r ≤ Q) : False := by
  have hDpos : 0 < D := lt_trans hW hD
  have hstrict : Q * W < Q * D := mul_lt_mul_of_pos_left hD hQ
  have hweak : Q * D ≤ (Q + E) * D :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hDpos)
  have hupper' : r * W ≤ Q * W := mul_le_mul_of_nonneg_right hupper (le_of_lt hW)
  linarith

end Maths.SixSpeciesClassification.FiveSupportReduction

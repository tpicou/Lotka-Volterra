import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp compression of the six growth rows of a five-community mixture.
The coefficient signs and the case-specific growth formulas remain separate.
No invocation of a root enumerator or permanence theorem is made here.
-/
namespace Maths.SixSpeciesClassification.FiveRowInterval

/-- With positive loss bounds, retain the sixth growth row rather than
throwing it away. The coefficient q can have either sign. -/
theorem compress_rows
    (G C beta gamma eta p q r loss t v s z : ℝ)
    (hG : 0 ≤ G) (hC : 0 ≤ C) (heta : 0 ≤ eta)
    (hr : 0 ≤ r) (hloss : 0 ≤ loss)
    (hv : beta ≤ v) (hz : z ≤ gamma * (1 + t))
    (hs : s ≤ eta * z)
    (hrow3 : G * v ≤ C * (s + z))
    (hrow2 : p + q * t + r * v ≤ loss * s) :
    G * beta ≤ C * (1 + eta) * gamma * (1 + t) ∧
    p + r * beta + q * t ≤ loss * eta * gamma * (1 + t) := by
  have hgv := mul_le_mul_of_nonneg_left hv hG
  have hsum : s + z ≤ (1 + eta) * z := by nlinarith only [hs]
  have hsumC := mul_le_mul_of_nonneg_left hsum hC
  have hcoef : 0 ≤ C * (1 + eta) := by positivity
  have hboundC := mul_le_mul_of_nonneg_left hz hcoef
  have hrv := mul_le_mul_of_nonneg_left hv hr
  have hsloss := mul_le_mul_of_nonneg_left hs hloss
  have hcoefloss : 0 ≤ loss * eta := mul_nonneg hloss heta
  have hboundloss := mul_le_mul_of_nonneg_left hz hcoefloss
  constructor
  · nlinarith only [hgv, hrow3, hsumC, hboundC]
  · nlinarith only [hrv, hrow2, hsloss, hboundloss]

/-- Compression loses no information for the displayed abstract rows:
choose the lower bound on v and both upper bounds on s and z. -/
theorem reconstruct_rows
    (G C beta gamma eta p q r loss t : ℝ)
    (hbeta : 0 < beta) (hgamma : 0 < gamma) (heta : 0 < eta)
    (ht : 0 < t)
    (hrow3 : G * beta ≤ C * (1 + eta) * gamma * (1 + t))
    (hrow2 : p + r * beta + q * t ≤ loss * eta * gamma * (1 + t)) :
    ∃ v s z : ℝ, 0 < v ∧ 0 < s ∧ 0 < z ∧ beta ≤ v ∧
      z ≤ gamma * (1 + t) ∧ s ≤ eta * z ∧
      G * v ≤ C * (s + z) ∧ p + q * t + r * v ≤ loss * s := by
  refine ⟨beta, eta * (gamma * (1 + t)), gamma * (1 + t), hbeta,
    by positivity, by positivity, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · nlinarith only [hrow3]
  · nlinarith only [hrow2]

/-- All necessary interval tests, including the strict condition when the
second affine expression increases. Setting a=G*beta-L1, b=L1,
c=p+r*beta-L2 and d=q-L2 gives the row-two-aware five-support test. -/
theorem interval_constraints
    (a b c d alpha t : ℝ)
    (hb : 0 ≤ b) (ht : 0 < t) (hupper : t ≤ alpha)
    (hfirst : a ≤ b * t) (hsecond : c + d * t ≤ 0) :
    a ≤ b * alpha ∧
    (d ≤ 0 → c + d * alpha ≤ 0) ∧
    (0 < d → c < 0 ∧ a * d + b * c ≤ 0) := by
  refine ⟨le_trans hfirst (mul_le_mul_of_nonneg_left hupper hb), ?_, ?_⟩
  · intro hd
    have hdt := mul_le_mul_of_nonpos_left hupper hd
    linarith only [hdt, hsecond]
  · intro hd
    have hdt : 0 < d * t := mul_pos hd ht
    have hfirstd := mul_le_mul_of_nonneg_right hfirst (le_of_lt hd)
    have hsecondb := mul_nonpos_of_nonneg_of_nonpos hb hsecond
    constructor
    · linarith only [hdt, hsecond]
    · nlinarith only [hfirstd, hsecondb]

/-- If the affine offset exceeds the slope coefficient, feasibility forces
that slope below the upper-bound coefficient. Thus the upper endpoint is
always the most favorable one, without a sign assumption on q. -/
theorem favorable_upper_endpoint
    (offset q L alpha t : ℝ)
    (ht : 0 ≤ t) (hupper : t ≤ alpha) (hoffset : q < offset)
    (hrow : offset + q * t ≤ L * (1 + t)) :
    q < L ∧ offset + q * alpha ≤ L * (1 + alpha) := by
  have hqL : q < L := by
    by_contra hnot
    have hdiff : 0 ≤ q - L := sub_nonneg.mpr (le_of_not_gt hnot)
    have hprod := mul_nonneg hdiff (show 0 ≤ 1 + t by linarith)
    nlinarith only [hoffset, hrow, hprod]
  have hprod := mul_nonneg (show 0 ≤ L - q by linarith only [hqL])
    (sub_nonneg.mpr hupper)
  exact ⟨hqL, by nlinarith only [hrow, hprod]⟩

end Maths.SixSpeciesClassification.FiveRowInterval

#print axioms Maths.SixSpeciesClassification.FiveRowInterval.compress_rows
#print axioms Maths.SixSpeciesClassification.FiveRowInterval.reconstruct_rows
#print axioms Maths.SixSpeciesClassification.FiveRowInterval.interval_constraints

#print axioms Maths.SixSpeciesClassification.FiveRowInterval.favorable_upper_endpoint



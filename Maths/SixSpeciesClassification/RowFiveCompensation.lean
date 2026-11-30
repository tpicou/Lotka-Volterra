import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic product comparisons using the fifth growth row.
The concrete face identities, sign deductions, support guards, and complete
root coverage are checked separately; no whole-class dynamical claim is made.
-/
namespace Maths.SixSpeciesClassification.RowFiveCompensation

/-- A positive resident numerator makes the growth product strictly exceed
its loss product. The middle coefficient D2 need not have a separate sign. -/
theorem resident_product_gap
    (i G J D j Z D2 q x : ℝ)
    (hi : 0 < i) (hZ : 0 < Z) (hq : 0 < q) (hx : 0 < x)
    (hJ : 0 < J) (hresident : i * G = D2 * Z + q * x)
    (hmargin : i * j * D < D2 * J) :
    D * j * Z < G * J := by
  have hdiff : 0 < D2 * J - i * j * D := sub_pos.mpr hmargin
  have hid : i * (G * J - D * j * Z) =
      Z * (D2 * J - i * j * D) + q * x * J := by
    have hrow := congrArg (fun t : ℝ => t * J) hresident
    nlinarith only [hrow]
  have hpos : 0 < i * (G * J - D * j * Z) := by rw [hid]; positivity
  by_contra hn
  have hnonpos : G * J - D * j * Z ≤ 0 := by linarith only [le_of_not_gt hn]
  have hbad := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hi) hnonpos
  linarith only [hpos, hbad]

/-- Two terminal-coordinate comparisons strengthen the resident product gap. -/
theorem terminal_product_gap
    (D j H M f G J K b Z : ℝ)
    (hD : 0 < D) (hj : 0 < j) (hM : 0 < M) (hb : 0 < b)
    (hG : 0 < G) (hJ : 0 < J)
    (hH : H < b * Z) (hK : b * M < f * K)
    (hresident : D * j * Z < G * J) :
    D * j * H * M < f * G * J * K := by
  calc
    D * j * H * M = (D * j * M) * H := by ring
    _ < (D * j * M) * (b * Z) := mul_lt_mul_of_pos_left hH (by positivity)
    _ = (D * j * Z) * (b * M) := by ring
    _ < (G * J) * (b * M) := mul_lt_mul_of_pos_right hresident (by positivity)
    _ < (G * J) * (f * K) := mul_lt_mul_of_pos_left hK (by positivity)
    _ = f * G * J * K := by ring

/-- Four weighted rows and a source bound imply the common necessary cycle
inequality. The source bound covers both a nested pair and a single source. -/
theorem source_cycle_bound
    (A M K H J D G C S beta gamma omega E h : ℝ)
    (hApos : 0 < A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hE : 0 ≤ E)
    (hrow2 : A ≤ M * omega) (hrow0 : K * omega ≤ H * gamma)
    (hrow5 : J * gamma ≤ D * (S + beta))
    (hrow4 : G * beta ≤ C * S) (hsource : E * S ≤ h * A) :
    E * G * J * K ≤ D * h * H * M * (G + C) := by
  have h2 := mul_le_mul_of_nonneg_left hrow2 (show 0 ≤ G * J * K by positivity)
  have h0 := mul_le_mul_of_nonneg_right hrow0 (show 0 ≤ G * J * M by positivity)
  have h5 := mul_le_mul_of_nonneg_right hrow5 (show 0 ≤ G * H * M by positivity)
  have h4 := mul_le_mul_of_nonneg_right hrow4 (show 0 ≤ D * H * M by positivity)
  have hbound : G * J * K * A ≤ D * H * M * (G + C) * S := by
    nlinarith only [h2, h0, h5, h4]
  have hboundE := mul_le_mul_of_nonneg_left hbound hE
  have hsourceD := mul_le_mul_of_nonneg_left hsource
    (show 0 ≤ D * H * M * (G + C) by positivity)
  have hfinal : (E * G * J * K) * A ≤ (D * h * H * M * (G + C)) * A := by
    nlinarith only [hboundE, hsourceD]
  by_contra hn
  have hbad := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hApos
  linarith only [hfinal, hbad]

/-- A strict source ratio and the strengthened product gap contradict the
necessary cycle bound. T is 1+X or sigma+X in the two source alternatives. -/
theorem weighted_cycle_contradiction
    (D j H M f G J K E h C T : ℝ)
    (hh : 0 < h) (hT : 0 < T) (hG : 0 < G) (hJ : 0 < J) (hK : 0 < K)
    (hgap : D * j * H * M < f * G * J * K)
    (hsource : h * f * T < E) (hsum : G + C = j * T)
    (hnecessary : E * G * J * K ≤ D * h * H * M * (G + C)) : False := by
  have hgap' := mul_lt_mul_of_pos_right hgap (mul_pos hh hT)
  have hsource' := mul_lt_mul_of_pos_right hsource (show 0 < G * J * K by positivity)
  rw [hsum] at hnecessary
  nlinarith only [hgap', hsource', hnecessary]

#print axioms resident_product_gap
#print axioms terminal_product_gap
#print axioms source_cycle_bound
#print axioms weighted_cycle_contradiction
end Maths.SixSpeciesClassification.RowFiveCompensation

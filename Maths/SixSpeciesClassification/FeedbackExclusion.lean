import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Novel steps of the positive source-feedback extension. This module proves
the signs at support 57, removal of its mass, the actual 30/58 mass transfer,
and the lower-branch feedback comparison. The earlier source reduction,
matrix-to-equation identification, and upper-branch theorem are separate.
-/
namespace Maths.SixSpeciesClassification.FeedbackExclusion

theorem feedback_guard (b c m X D0 F : ℝ) (hX : 0 < X) (hD : 0 < D0)
    (hF : 0 < F) (hdef : F = (b * c - m) * X - D0) : m < b * c := by
  have hp : 0 < (b * c - m) * X := by linarith only [hdef, hD, hF]
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hX).mp hp)

/-- Source h>i and the actual support57 equations force both missing rates
positive. No sign of a terminal row-two loss is used. -/
theorem support57_positive
    (a b c d f g h i m D0 b0 X y z x w F F57 rate2 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hD : 0 < D0) (hb0 : 0 < b0)
    (hX : 0 < X) (hy : 0 < y) (hw : 0 < w) (hsource : i < h)
    (hF : 0 < F) (hFdef : F = (b * c - m) * X - D0)
    (hF57 : F57 = (b * c - m) * z - D0)
    (hrow0 : D0 * (x - 1) - b0 * z = a * F57)
    (hrow3 : i - h = g * (x - 1) + z + i * w)
    (hcompare : (1 + g * b) * (X - z) = h * y + i * w)
    (hrate2 : rate2 = y + (d * b + f) * (X - z)) :
    0 < -F57 ∧ 0 < rate2 := by
  have hbc := feedback_guard b c m X D0 F hX hD hF hFdef
  have hFneg : F57 < 0 := by
    by_contra hn
    have hFn : 0 ≤ F57 := le_of_not_gt hn
    have hz : 0 < z := by
      apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
      linarith only [hF57, hD, hFn]
    have hx : 0 < x - 1 := by
      have hp := mul_pos hb0 hz
      have hn0 := mul_nonneg (le_of_lt ha) hFn
      apply (mul_pos_iff_of_pos_left hD).mp
      linarith only [hrow0, hp, hn0]
    have hp : 0 < g * (x - 1) + z + i * w := by positivity
    linarith only [hrow3, hp, hsource]
  have hgap : 0 < X - z := by
    apply (mul_pos_iff_of_pos_left (show 0 < 1 + g * b by positivity)).mp
    rw [hcompare]; positivity
  refine ⟨neg_pos.mpr hFneg, ?_⟩
  rw [hrate2]; positivity

/-- Removing a face with nonnegative growth preserves every weak saturated
row. Resident rows can be supplied as zero, and the two missing rows by the
preceding actual-face theorem. -/
theorem delete_nonnegative_face {ι : Type*} (other face : ι → ℝ) (mass : ℝ)
    (hm : 0 ≤ mass) (hf : ∀ i, 0 ≤ face i)
    (hsat : ∀ i, other i + mass * face i ≤ 0) : ∀ i, other i ≤ 0 := by
  intro i
  have hp := mul_nonneg hm (hf i)
  linarith only [hsat i, hp]

/-- The actual source physical coordinates and retained source identity
force both the middle row-one input and its row-zero transfer coefficient
positive, including nonnegative feedback m and tail t. -/
theorem middle_input_positive
    (a c m theta s Y j w C t D0 IY H : ℝ)
    (hc : 0 < c) (hm : 0 ≤ m) (htheta : 0 < theta) (hj : 0 < j)
    (hw : 0 < w) (hC : 0 < C) (ht : 0 ≤ t) (hD : 0 < D0)
    (hpop0 : 0 < 1 - theta * s)
    (hpop1 : 0 < 1 - m * s + c * theta * s)
    (hsource : j * (Y + s) = w + C + t * (1 - theta * s))
    (hIY : IY = 1 + c + m * Y)
    (htransfer : a * IY - H = D0 * (1 + theta * Y)) :
    0 < IY ∧ 0 < a * IY - H := by
  have hYs : 0 < Y + s := by
    apply (mul_pos_iff_of_pos_left hj).mp
    rw [hsource]; positivity
  have hI : 0 < IY := by
    have hp : 0 < (1 - m * s + c * theta * s) + c * (1 - theta * s) + m * (Y + s) := by positivity
    nlinarith only [hIY, hp]
  have hbracket : 0 < 1 + theta * Y := by
    have hp := mul_pos htheta hYs
    nlinarith only [hp, hpop0]
  exact ⟨hI, by rw [htransfer]; exact mul_pos hD hbracket⟩

/-- The divided formula for the new middle mass is represented by its
equivalent undivided balance. Thus positivity and the exact row changes do
not require any field-division normalization. -/
theorem transfer30_58
    (a IY Iz H K J gamma28 eta30 omega56 omega58 gamma omega : ℝ)
    (ha : 0 < a) (hIY : 0 < IY) (hIz : 0 < Iz) (hH : 0 < H)
    (hK : 0 < K) (hJ : 0 < J) (heta : 0 ≤ eta30) (h58 : 0 ≤ omega58)
    (homega : 0 < omega) (hcoef : 0 < a * IY - H)
    (hcombine : omega = omega56 + omega58)
    (hgamma : H * gamma = H * gamma28 - (a * IY - H) * eta30 - a * Iz * omega58)
    (hrow0 : (a * IY - H) * eta30 + K * (omega56 + omega58) +
      a * Iz * omega58 ≤ H * gamma28) :
    0 < gamma ∧ K * omega ≤ H * gamma ∧
    (-H * gamma + K * omega = -H * gamma28 + (a * IY - H) * eta30 +
      K * omega56 + (K + a * Iz) * omega58) ∧
    IY * gamma + Iz * omega ≤ IY * gamma28 + Iz * omega56 ∧
    J * gamma ≤ J * (gamma28 + eta30) := by
  have hbound : K * omega ≤ H * gamma := by
    rw [hgamma, hcombine]
    linarith only [hrow0]
  have hgammapos : 0 < gamma :=
    (mul_pos_iff_of_pos_left hH).mp (lt_of_lt_of_le (mul_pos hK homega) hbound)
  have heq0 : -H * gamma + K * omega = -H * gamma28 + (a * IY - H) * eta30 +
      K * omega56 + (K + a * Iz) * omega58 := by
    rw [hcombine]
    nlinarith only [hgamma]
  have hchange1 : H * ((IY * gamma + Iz * omega) -
      (IY * gamma28 + Iz * omega56)) = -(a * IY - H) * (IY * eta30 + Iz * omega58) := by
    have hs := congrArg (fun z => IY * z) hgamma
    rw [hcombine]
    nlinarith only [hs]
  have hrow1 : IY * gamma + Iz * omega ≤ IY * gamma28 + Iz * omega56 := by
    have hp : 0 ≤ (a * IY - H) * (IY * eta30 + Iz * omega58) := by positivity
    by_contra hn
    have hd := mul_pos hH (sub_pos.mpr (lt_of_not_ge hn))
    linarith only [hchange1, hp, hd]
  have hchange5 : H * (J * gamma - J * (gamma28 + eta30)) =
      -J * a * IY * eta30 - J * a * Iz * omega58 := by
    have hs := congrArg (fun z => J * z) hgamma
    nlinarith only [hs]
  have hrow5 : J * gamma ≤ J * (gamma28 + eta30) := by
    have h1 : 0 ≤ J * a * IY * eta30 := by positivity
    have h2 : 0 ≤ J * a * Iz * omega58 := by positivity
    by_contra hn
    have hd := mul_pos hH (sub_pos.mpr (lt_of_not_ge hn))
    linarith only [hchange5, h1, h2, hd]
  exact ⟨hgammapos, hbound, heq0, hrow1, hrow5⟩

/-- The feedback lower-branch comparison is proved from the actual row-zero
relation and definitions, not supplied as a sign hypothesis. -/
theorem lower_branch_gamma
    (a b c m X delta F Gamma : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hm : 0 ≤ m) (hX : 0 < X) (hF : 0 < F)
    (hdelta : delta ≤ 1) (hrow0 : delta = b * X - a)
    (hFdef : F = c * delta - m * X - 1)
    (hGamma : b * Gamma = b * (1 + c) + m * (a - 1)) :
    F < Gamma ∧ 0 < Gamma := by
  have hD : 0 < 1 + a * c := by positivity
  have hfactor : F = (b * c - m) * X - (1 + a * c) := by
    rw [hrow0] at hFdef
    nlinarith only [hFdef]
  have hbc := feedback_guard b c m X (1 + a * c) F hX hD hF hfactor
  have hidentity : b * (Gamma - F) = 2 * b + 2 * a * m + (1 - delta) * (b * c - m) := by
    have hs := congrArg (fun z => m * z) hrow0
    have hf := congrArg (fun z => b * z) hFdef
    nlinarith only [hs, hf, hGamma]
  have hp : 0 < b * (Gamma - F) := by
    rw [hidentity]
    have hnon : 0 ≤ 1 - delta := sub_nonneg.mpr hdelta
    have hbc0 := sub_pos.mpr hbc
    positivity
  have hgap := sub_pos.mp ((mul_pos_iff_of_pos_left hb).mp hp)
  exact ⟨hgap, lt_trans hF hgap⟩

/-- The lower-branch cone gap follows from the previously reduced source
and terminal comparisons. These earlier comparisons are explicit inputs;
the new feedback coefficient may replace the old constant. -/
theorem lower_gap
    (alpha f W G Gamma K H F C M b Z V : ℝ)
    (hf : 0 < f) (hW : 0 < W) (hG : 0 < G) (hGamma : F < Gamma)
    (hF : 0 < F) (hC : 0 < C) (hH : 0 < H) (hb : 0 < b)
    (hZ : 0 < Z) (hV : 0 < V)
    (hsource : f * W < alpha) (hcomp : C * H < b * W * G)
    (hterminal : M < f * V) (hgeometry : K + H = b * (Z + V)) :
    F * C * H * M < alpha * G * Gamma * (K + H) := by
  have hGammapos := lt_trans hF hGamma
  have hKH : 0 < K + H := by rw [hgeometry]; positivity
  have h1 := sub_pos.mpr hsource; have h2 := sub_pos.mpr hGamma
  have h3 := sub_pos.mpr hcomp; have h4 := sub_pos.mpr hterminal
  have hp : 0 < (alpha - f * W) * G * Gamma * (K + H) +
      f * (Gamma - F) * W * G * (K + H) +
      f * F * (b * W * G * Z + V * (b * W * G - C * H)) +
      F * C * H * (f * V - M) := by positivity
  rw [hgeometry] at hp ⊢
  nlinarith only [hp]

/-- The unchanged source/terminal weighted rows imply the necessary first
cone inequality, even with distinct positive feedback inputs IY and Iz. -/
theorem first_cone_necessary
    (alpha G IY Iz K H F C M beta gamma omega : ℝ)
    (hG : 0 < G) (hIY : 0 < IY) (hIz : 0 < Iz) (hK : 0 < K)
    (hH : 0 < H) (hF : 0 < F) (hM : 0 < M)
    (row2 : alpha ≤ M * omega) (row0 : K * omega ≤ H * gamma)
    (row1 : IY * gamma + Iz * omega ≤ F * beta) (row4 : G * beta ≤ C) :
    alpha * G * (IY * K + Iz * H) ≤ F * C * H * M := by
  have h0 := mul_le_mul_of_nonneg_left row0 (show 0 ≤ G * IY by positivity)
  have h1 := mul_le_mul_of_nonneg_left row1 (show 0 ≤ G * H by positivity)
  have h4 := mul_le_mul_of_nonneg_left row4 (show 0 ≤ F * H by positivity)
  have hbound : G * (IY * K + Iz * H) * omega ≤ F * C * H := by
    nlinarith only [h0, h1, h4]
  have hm := mul_le_mul_of_nonneg_left hbound (le_of_lt hM)
  have h2 := mul_le_mul_of_nonneg_right row2 (show 0 ≤ G * (IY * K + Iz * H) by positivity)
  nlinarith only [hm, h2]

/-- Complete lower-branch scalar contradiction after the earlier source
and terminal reductions. The feedback-specific Gamma comparison is derived
from its definitions inside this theorem. -/
theorem lower_branch_exclusion
    (a b c m X delta F Gamma alpha f W G K H C M Z V IY Iz beta gamma omega : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 ≤ m) (hX : 0 < X)
    (hF : 0 < F) (hdelta : delta ≤ 1) (hrow0 : delta = b * X - a)
    (hFdef : F = c * delta - m * X - 1)
    (hGamma : b * Gamma = b * (1 + c) + m * (a - 1))
    (hf : 0 < f) (hW : 0 < W) (hG : 0 < G) (hC : 0 < C) (hH : 0 < H)
    (hZ : 0 < Z) (hV : 0 < V) (hK : 0 < K) (hM : 0 < M)
    (hIY : 0 < IY) (hIz : 0 < Iz)
    (hsource : f * W < alpha) (hcomp : C * H < b * W * G)
    (hterminal : M < f * V) (hgeometry : K + H = b * (Z + V))
    (hweighted : IY * K + Iz * H = Gamma * (K + H))
    (row2 : alpha ≤ M * omega) (row0 : K * omega ≤ H * gamma)
    (row1 : IY * gamma + Iz * omega ≤ F * beta) (row4 : G * beta ≤ C) : False := by
  have hfeedback := (lower_branch_gamma a b c m X delta F Gamma
    ha hb hc hm hX hF hdelta hrow0 hFdef hGamma).1
  have hgap := lower_gap alpha f W G Gamma K H F C M b Z V
    hf hW hG hfeedback hF hC hH hb hZ hV hsource hcomp hterminal hgeometry
  have hnecessary := first_cone_necessary alpha G IY Iz K H F C M beta gamma omega
    hG hIY hIz hK hH hF hM row2 row0 row1 row4
  rw [hweighted] at hnecessary
  nlinarith only [hgap, hnecessary]

#print axioms support57_positive
#print axioms delete_nonnegative_face
#print axioms middle_input_positive
#print axioms transfer30_58
#print axioms lower_branch_gamma
#print axioms lower_gap
#print axioms first_cone_necessary
#print axioms lower_branch_exclusion
end Maths.SixSpeciesClassification.FeedbackExclusion

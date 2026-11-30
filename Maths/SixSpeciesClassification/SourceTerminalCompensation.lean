import Maths.SixSpeciesClassification.TwoGap
import Maths.SixSpeciesClassification.RowFiveCompensation

/-! Scalar resident and saturation arguments for the combined source/terminal
extension. Concrete face reconstruction, physical support guards and the finite
root enumeration remain separately exact-verified. In particular, a positive
terminal rate is never assumed before its physical resident proof. -/
namespace Maths.SixSpeciesClassification.SourceTerminalCompensation

/-- The original, uncompressed fifth row forces a positive source loss.
The terminal invasion rate J is deliberately not assumed positive. -/
theorem original_loss_positive (l w D J beta source : ℝ)
    (hl : 0 < l) (hw : 0 < w) (hbeta : 0 < beta) (hsource : 0 < source)
    (hresident : J = l * w - D) (hrow : J * beta ≤ D * source) : 0 < D := by
  by_contra hn
  have hD : D ≤ 0 := le_of_not_gt hn
  have hJ : 0 < J := by
    have hprod := mul_pos hl hw
    linarith only [hresident, hD, hprod]
  have hleft := mul_pos hJ hbeta
  have hright := mul_nonpos_of_nonpos_of_nonneg hD (le_of_lt hsource)
  linarith only [hrow, hleft, hright]

/-- The actual positive terminal population gives L, then R0, then J.
This order permits the subsequent terminal-mass transformation. -/
theorem physical_terminal_signs (reff v L l R0 D ri J B w : ℝ)
    (heff : 0 < reff) (hv : 0 < v) (hl : 0 < l) (hD : 0 < D)
    (hri : 0 < ri) (hB : 0 < B) (hw : 0 < w)
    (hresident : L = reff * v) (hbalance : L = l * R0 - D * ri)
    (hrow : R0 * J - D * B = w * L) :
    0 < L ∧ 0 < R0 ∧ 0 < J := by
  have hL : 0 < L := hresident ▸ mul_pos heff hv
  have hlR : 0 < l * R0 := by
    have hprod := mul_pos hD hri
    linarith only [hbalance, hL, hprod]
  have hR0 : 0 < R0 := (mul_pos_iff_of_pos_left hl).mp hlR
  have hRJ : 0 < R0 * J := by
    have hprod := mul_pos hw hL
    have hDB := mul_pos hD hB
    linarith only [hrow, hprod, hDB]
  exact ⟨hL, hR0, (mul_pos_iff_of_pos_left hR0).mp hRJ⟩

/-- All four signs follow in order from the original mixture and physical
terminal population. No compressed-row inequality is used to establish them. -/
theorem upper_sign_order (l w D J beta source reff v L R0 ri B : ℝ)
    (hl : 0 < l) (hw : 0 < w) (hbeta : 0 < beta) (hsource : 0 < source)
    (heff : 0 < reff) (hv : 0 < v) (hri : 0 < ri) (hB : 0 < B)
    (hJ : J = l * w - D) (hrow5 : J * beta ≤ D * source)
    (hresident : L = reff * v) (hbalance : L = l * R0 - D * ri)
    (hidentity : R0 * J - D * B = w * L) :
    0 < D ∧ 0 < L ∧ 0 < R0 ∧ 0 < J := by
  have hD := original_loss_positive l w D J beta source hl hw hbeta hsource hJ hrow5
  exact ⟨hD, physical_terminal_signs reff v L l R0 D ri J B w
    heff hv hl hD hri hB hw hresident hbalance hidentity⟩

/-- Replace terminal 58 by terminal 56 while reducing the middle mass.
The original rows prove that the new middle mass is positive. The extra
positive source input lowers row 2, including when either terminal mass is zero. -/
theorem terminal_mass_reduction
    (K H a I F M m q gamma omega56 omega58 alpha S beta : ℝ)
    (hK : 0 < K) (hH : 0 < H) (hI : 0 < I) (hm : 0 ≤ m)
    (_h56 : 0 ≤ omega56) (h58 : 0 ≤ omega58) (htotal : 0 < omega56 + omega58)
    (hcomp : H < a * I) (hq : H * q = a * I)
    (hrow0 : K * omega56 + (K + a * I) * omega58 ≤ H * gamma)
    (hrow1 : I * (gamma + omega56) ≤ F * beta)
    (hrow2 : alpha * S ≤ M * omega56 + (M - m * I) * omega58) :
    0 < gamma - q * omega58 ∧
    K * (omega56 + omega58) ≤ H * (gamma - q * omega58) ∧
    I * (gamma - q * omega58 + (omega56 + omega58)) ≤ F * beta ∧
    alpha * S ≤ M * (omega56 + omega58) := by
  have hq1 : 1 < q := by nlinarith only [hq, hcomp, hH]
  have heq := congrArg (fun x : ℝ => x * omega58) hq
  have hzero : K * (omega56 + omega58) ≤ H * (gamma - q * omega58) := by
    nlinarith only [hrow0, heq]
  have hnew : 0 < gamma - q * omega58 := by
    have hpos := mul_pos hK htotal
    have hprod : 0 < H * (gamma - q * omega58) := lt_of_lt_of_le hpos hzero
    exact (mul_pos_iff_of_pos_left hH).mp hprod
  have hone : I * (gamma - q * omega58 + (omega56 + omega58)) ≤ F * beta := by
    have hgain : 0 ≤ I * (q - 1) * omega58 := by positivity
    nlinarith only [hrow1, hgain]
  have htwo : alpha * S ≤ M * (omega56 + omega58) := by
    have hgain : 0 ≤ m * I * omega58 := by positivity
    nlinarith only [hrow2, hgain]
  exact ⟨hnew, hzero, hone, htwo⟩

/-- Only after the physical proof of J's sign does the same transformation
preserve the upper branch's fifth-row inequality. -/
theorem reduced_fifth_row (J q omega58 gamma D source : ℝ)
    (hJ : 0 ≤ J) (hq : 0 ≤ q) (h58 : 0 ≤ omega58)
    (hrow : J * gamma ≤ D * source) :
    J * (gamma - q * omega58) ≤ D * source := by
  have hgain : 0 ≤ J * q * omega58 := by positivity
  nlinarith only [hrow, hgain]

/-- The changed source and middle resident equations supply the strict
normalized bounds, including the zero source-invasion boundary. -/
theorem normalized_source_bounds
    (p d e f m c delta u X W tail s z x y N r alpha A R0 : ℝ)
    (hp : 0 < p) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hdelta : 1 ≤ delta)
    (hu : 0 < u) (_hu1 : u < 1) (hX : 0 < X) (hW : 0 < W)
    (htail : 0 ≤ tail) (hs : 0 < s) (hz : 0 < z) (hx : 0 < x)
    (hy1 : y < 1)
    (hresident : y = p * (delta + u) + e * (W + tail))
    (hN : N = y + d * x)
    (hr : r = m + (p + d) * delta + (e + f) * X)
    (hrsource : r = 1 - p * u - e * (s + tail))
    (halpha : alpha = f * W + (p + d) * (delta + u) + e * W + m * (1 + c * u))
    (hA : A = 1 - p + e * z) (hR0 : R0 = r - A) :
    p * delta < r ∧ p * (delta + u) < N ∧ f * W < alpha ∧
    p * (delta + u) < alpha ∧ p < 1 ∧ 0 < A ∧ R0 < p * (1 - u) := by
  have hdeltapos : 0 < delta := lt_of_lt_of_le (by norm_num) hdelta
  have hR : 0 < delta + u := add_pos hdeltapos hu
  have hy : p * (delta + u) < y := by
    have hprod : 0 < e * (W + tail) := by positivity
    linarith only [hresident, hprod]
  have hrbound : p * delta < r := by
    have hprod : 0 < d * delta + (e + f) * X := by positivity
    nlinarith only [hr, hm, hprod]
  have hNbound : p * (delta + u) < N := by
    have hprod := mul_pos hd hx
    linarith only [hy, hN, hprod]
  have hgain : 0 < (p + d) * (delta + u) + e * W + m * (1 + c * u) := by
    positivity
  have half : f * W < alpha := by linarith only [halpha, hgain]
  have hgain2 : 0 < f * W + d * (delta + u) + e * W + m * (1 + c * u) := by
    positivity
  have halp : p * (delta + u) < alpha := by nlinarith only [halpha, hgain2]
  have hRone : 1 < delta + u := by linarith only [hdelta, hu]
  have hpR : p < p * (delta + u) := by nlinarith only [mul_pos hp (sub_pos.mpr hRone)]
  have hp1 : p < 1 := lt_trans hpR (lt_trans hy hy1)
  have hApos : 0 < A := by rw [hA]; positivity
  have hmargin : 0 < e * (s + z + tail) := by positivity
  have hR0bound : R0 < p * (1 - u) := by
    rw [hR0, hrsource, hA]
    nlinarith only [hmargin]
  exact ⟨hrbound, hNbound, half, halp, hp1, hApos, hR0bound⟩

/-- The physically useful definition of L includes the extra terminal input.
This is the restored identity used in the combined extension. -/
theorem restored_terminal_gap_from_residents (reff r D mu N R0 A L : ℝ)
    (hD : 0 < D) (hmu : 0 ≤ mu) (hA : 0 < A) (hR0 : 0 < R0)
    (hN : R0 < N) (hsquare : R0 ^ 2 < r * N)
    (heff : reff = r + D * mu) (hR : R0 = r - A)
    (hL : L = reff - (D + 1) * A) :
    R0 * L < reff * N := by
  have hs := sub_pos.mpr hsquare
  have hn := sub_pos.mpr hN
  have hsum : 0 < (r * N - R0 ^ 2) + D * (mu * (N - R0) + A * R0) := by
    positivity
  have hid : reff * N - R0 * L =
      (r * N - R0 ^ 2) + D * (mu * (N - R0) + A * R0) := by
    rw [heff, hR, hL, heff]
    ring
  exact sub_pos.mp (hid ▸ hsum)

/-- The strengthened terminal balance yields the full upper row comparison.
Both the optional zero-input boundary and a nonnegative input t are allowed. -/
theorem upper_comparison
    (alpha f W reff N Delta L R0 j k B mu J t delta R X G C : ℝ)
    (hf : 0 < f) (hW : 0 < W) (heff : 0 < reff) (hDelta : 0 < Delta)
    (hL : 0 < L) (hj : 0 < j) (hB : 0 < B) (hmu : 0 ≤ mu)
    (hJ : 0 < J) (ht : 0 ≤ t) (hX : 0 ≤ X)
    (halpha : f * W < alpha) (hterminal : N < f * Delta)
    (hrestored : R0 * L < reff * N)
    (hbalance : k * L = reff * j * Delta + B + mu * J)
    (hdelta : R0 * R < alpha * delta)
    (hG : G = 1 + k + j * X + t * delta)
    (hsum : G + C = j * W + t * R) : R0 * (G + C) < alpha * G := by
  have halphapos : 0 < alpha := lt_trans (mul_pos hf hW) halpha
  have h1 := sub_pos.mpr halpha
  have h2 := sub_pos.mpr hterminal
  have h3 := sub_pos.mpr hrestored
  have hid : L * (alpha * k - j * W * R0) =
      alpha * (B + mu * J) + j * ((alpha - f * W) * reff * Delta +
      W * reff * (f * Delta - N) + W * (reff * N - R0 * L)) := by
    calc
      L * (alpha * k - j * W * R0) =
          alpha * (k * L) - j * W * R0 * L := by ring
      _ = alpha * (reff * j * Delta + B + mu * J) - j * W * R0 * L := by
        rw [hbalance]
      _ = _ := by ring
  have hscaled : 0 < L * (alpha * k - j * W * R0) := by
    rw [hid]
    positivity
  have hcore := (mul_pos_iff_of_pos_left hL).mp hscaled
  have hdelta' := sub_pos.mpr hdelta
  have hstrict : 0 < alpha + (alpha * k - j * W * R0) +
      alpha * j * X + t * (alpha * delta - R0 * R) := by positivity
  rw [hsum, hG]
  nlinarith only [hstrict]

/-- The actual middle/source equalities provide the geometric comparison
needed by the lower branch. No sign of the fifth-row rate J occurs. -/
theorem lower_source_comparison
    (jp k1 X s C G w t theta Y tau F b Z x H : ℝ)
    (hjp : 0 < jp) (hk1 : 0 < k1) (hX : 0 < X) (hs : 0 < s)
    (hC : 0 < C) (hw : 0 < w) (ht : 0 ≤ t)
    (htheta : 0 < 1 + theta * Y) (htau : 0 ≤ tau) (hF : 0 < F)
    (hb : 0 < b) (hx : 0 < x)
    (hsource : C = s * jp - k1) (hgrowth : G = k1 + jp * X + tau * F)
    (hmiddle : jp * (Y + s) = w + C + t * (1 + theta * Y))
    (hZ : Z = X - Y) (hH : H = b * Z - x) :
    C * H < b * (X + s) * G := by
  have hG : 0 < G := by rw [hgrowth]; positivity
  have hid : jp * (s * G - C * Z) = k1 ^ 2 + jp * k1 * X + C * w +
      C * t * (1 + theta * Y) + s * jp * tau * F := by
    have hc := congrArg (fun q : ℝ => C * q) hmiddle
    rw [hsource] at hc
    rw [hgrowth, hZ, hsource]
    nlinarith only [hc]
  have hscaled : 0 < jp * (s * G - C * Z) := by rw [hid]; positivity
  have hcore := (mul_pos_iff_of_pos_left hjp).mp hscaled
  have hpositive : 0 < b * X * G + b * (s * G - C * Z) + C * x := by
    positivity
  rw [hH]
  nlinarith only [hpositive]

/-- Strict lower-branch separation follows from resident comparisons and
the actual geometric sum, without using the fifth growth row. -/
theorem lower_gap (alpha f W G I F C H M K b Z V : ℝ)
    (hf : 0 < f) (hW : 0 < W) (hG : 0 < G) (hI : 0 < I)
    (hF : 0 < F) (hC : 0 < C) (hH : 0 < H) (hK : 0 < K)
    (hb : 0 < b) (hZ : 0 < Z) (hV : 0 < V)
    (halpha : f * W < alpha) (hFI : F < I)
    (hsource : C * H < b * W * G) (hterminal : M < f * V)
    (hgeometry : K + H = b * (Z + V)) :
    F * C * H * M < alpha * G * I * (K + H) := by
  have h1 := sub_pos.mpr halpha
  have h2 := sub_pos.mpr hFI
  have h3 := sub_pos.mpr hsource
  have h4 := sub_pos.mpr hterminal
  have hsum : 0 < (alpha - f * W) * G * I * (K + H) +
      f * (I - F) * W * G * (K + H) +
      f * F * (b * W * G * Z + V * (b * W * G - C * H)) +
      F * C * H * (f * V - M) := by positivity
  have hid : alpha * G * I * (K + H) - F * C * H * M =
      (alpha - f * W) * G * I * (K + H) +
      f * (I - F) * W * G * (K + H) +
      f * F * (b * W * G * Z + V * (b * W * G - C * H)) +
      F * C * H * (f * V - M) := by rw [hgeometry]; ring
  exact sub_pos.mp (hid ▸ hsum)

/-- Eliminate all four positive masses directly from the lower cone rows. -/
theorem lower_cone_bound (alpha G I F C H M K S beta gamma omega : ℝ)
    (hG : 0 ≤ G) (hI : 0 ≤ I) (hF : 0 ≤ F) (_hC : 0 ≤ C)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 0 ≤ K) (hS : 0 < S)
    (hrow2 : alpha * S ≤ M * omega) (hrow0 : K * omega ≤ H * gamma)
    (hrow1 : I * (gamma + omega) ≤ F * beta) (hrow4 : G * beta ≤ C * S) :
    alpha * G * I * (K + H) ≤ F * C * H * M := by
  have hr0 := mul_le_mul_of_nonneg_left hrow0 (show 0 ≤ G * I * M by positivity)
  have hr1 := mul_le_mul_of_nonneg_left hrow1 (show 0 ≤ G * H * M by positivity)
  have hr4 := mul_le_mul_of_nonneg_left hrow4 (show 0 ≤ F * H * M by positivity)
  have hr2 := mul_le_mul_of_nonneg_right hrow2 (show 0 ≤ G * I * (K + H) by positivity)
  have hbound : (alpha * G * I * (K + H)) * S ≤ (F * C * H * M) * S := by
    nlinarith only [hr0, hr1, hr4, hr2]
  by_contra hn
  have hbad := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hS
  linarith only [hbound, hbad]

/-- The lower branch is incompatible with the four reduced saturation rows. -/
theorem lower_branch_exclusion (alpha f W G I F C H M K b Z V S beta gamma omega : ℝ)
    (hf : 0 < f) (hW : 0 < W) (hG : 0 < G) (hI : 0 < I)
    (hF : 0 < F) (hC : 0 < C) (hH : 0 < H) (hK : 0 < K)
    (hM : 0 ≤ M) (hb : 0 < b) (hZ : 0 < Z) (hV : 0 < V) (hS : 0 < S)
    (halpha : f * W < alpha) (hFI : F < I)
    (hsource : C * H < b * W * G) (hterminal : M < f * V)
    (hgeometry : K + H = b * (Z + V))
    (hrow2 : alpha * S ≤ M * omega) (hrow0 : K * omega ≤ H * gamma)
    (hrow1 : I * (gamma + omega) ≤ F * beta) (hrow4 : G * beta ≤ C * S) : False := by
  have hgap := lower_gap alpha f W G I F C H M K b Z V hf hW hG hI hF hC hH hK
    hb hZ hV halpha hFI hsource hterminal hgeometry
  have hbound := lower_cone_bound alpha G I F C H M K S beta gamma omega
    (le_of_lt hG) (le_of_lt hI) (le_of_lt hF) (le_of_lt hC) (le_of_lt hH)
    hM (le_of_lt hK) hS hrow2 hrow0 hrow1 hrow4
  exact (not_lt_of_ge hbound) hgap

/-- Compose the upper resident comparisons with the reduced saturation rows.
The strict square gap and the replacement terminal gap are proved here from
the normalized source bounds; neither is assumed as a final certificate. -/
theorem upper_branch_exclusion
    (p delta u r N R0 alpha f W reff Delta L j k B mu J t X G C D H K Z V M
      A S beta gamma omega w : ℝ)
    (hp : 0 < p) (hdelta : 1 ≤ delta) (hu : 0 < u) (hu1 : u < 1)
    (hR0 : 0 < R0) (hf : 0 < f) (hW : 0 < W) (heff : 0 < reff)
    (hDelta : 0 < Delta) (hL : 0 < L) (hj : 0 < j) (hB : 0 < B)
    (hmu : 0 ≤ mu) (hJ : 0 < J) (ht : 0 ≤ t) (hX : 0 ≤ X)
    (hG : 0 < G) (hC : 0 < C) (hD : 0 < D) (hH : 0 < H)
    (hK : 0 < K) (hM : 0 ≤ M) (hA : 0 < A) (hS : 0 < S) (hw : 0 < w)
    (hr : p * delta < r) (hN : p * (delta + u) < N)
    (hupper : R0 < p * (1 - u)) (halpha : f * W < alpha)
    (halphaR : p * (delta + u) < alpha) (hterminal : N < f * Delta)
    (heffeq : reff = r + D * mu) (hR0eq : R0 = r - A)
    (hLeq : L = reff - (D + 1) * A)
    (hbalance : k * L = reff * j * Delta + B + mu * J)
    (hGeq : G = 1 + k + j * X + t * delta)
    (hsum : G + C = j * W + t * (delta + u))
    (hrowidentity : R0 * J - D * B = w * L)
    (hBmargin : f * Z < B) (hgeometry : H * V < Z * K) (hMmargin : M < f * V)
    (hrow2 : alpha * S ≤ M * omega) (hrow0 : K * omega ≤ H * gamma)
    (hrow5 : J * gamma ≤ D * (S + beta)) (hrow4 : G * beta ≤ C * S) : False := by
  have hsquare := TwoGap.normalized_square_gap p delta u r N R0 hp hdelta hu hu1 hr hN hR0 hupper
  have hNlarge : R0 < N := by
    have hstep : p * (1 - u) < p * (delta + u) := by
      apply mul_lt_mul_of_pos_left _ hp
      linarith only [hdelta, hu]
    exact lt_trans hupper (lt_trans hstep hN)
  have hrestored := restored_terminal_gap_from_residents reff r D mu N R0 A L
    hD hmu hA hR0 hNlarge hsquare heffeq hR0eq hLeq
  have hdcomp := TwoGap.source_delta_gap alpha p delta u R0 hp hdelta hu halphaR hupper
  have hcomp := upper_comparison alpha f W reff N Delta L R0 j k B mu J t delta
    (delta + u) X G C hf hW heff hDelta hL hj hB hmu hJ ht hX halpha hterminal
    hrestored hbalance hdcomp hGeq hsum
  have hrowmargin : D * B < R0 * J := by
    have hpositive := mul_pos hw hL
    linarith only [hrowidentity, hpositive]
  have hgap := TwoGap.terminal_gap (alpha * G) (G + C) R0 J K D B f Z H V M
    (add_pos hG hC) hJ hK hD hf hH hcomp hrowmargin hBmargin hgeometry hMmargin
  have halphapos : 0 < alpha := lt_trans (mul_pos hf hW) halpha
  have hbound := RowFiveCompensation.source_cycle_bound (alpha * S) M K H J D G C S
    beta gamma omega alpha 1 (mul_pos halphapos hS) hM (le_of_lt hK) (le_of_lt hH)
    (le_of_lt hJ) (le_of_lt hD) (le_of_lt hG) (le_of_lt hC) (le_of_lt halphapos)
    hrow2 hrow0 hrow5 hrow4 (by ring_nf; exact le_refl _)
  nlinarith only [hgap, hbound]

end Maths.SixSpeciesClassification.SourceTerminalCompensation

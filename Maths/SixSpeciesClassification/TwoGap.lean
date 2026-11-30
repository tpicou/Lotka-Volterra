import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar inequalities for the two-gap cone proof. Concrete face formulas,
physical-source compression, and complete finite coverage are checked separately. -/
namespace Maths.SixSpeciesClassification.TwoGap

/-- A physical product inequality forces both factors positive, even though
their separate signs were initially unknown. -/
theorem physical_product_positive (P T u : ℝ)
    (hP : 0 < P) (hT : -P < T) (hu : -1 < u) (hprod : P < T * u) :
    0 < T ∧ 0 < u := by
  have hTpos : 0 < T := by
    by_contra hn
    have hTnonpos : T ≤ 0 := le_of_not_gt hn
    have hbound : 0 ≤ (-T) * (u + 1) :=
      mul_nonneg (neg_nonneg.mpr hTnonpos) (by linarith only [hu])
    nlinarith only [hT, hprod, hbound]
  have hproduct : 0 < T * u := lt_trans hP hprod
  exact ⟨hTpos, (mul_pos_iff_of_pos_left hTpos).mp hproduct⟩

/-- The source and middle resident comparisons give a strict square gap on
the entire upper branch, including delta = 1. -/
theorem normalized_square_gap (p delta u r N R0 : ℝ)
    (hp : 0 < p) (hdelta : 1 ≤ delta) (hu : 0 < u) (hu1 : u < 1)
    (hr : p * delta < r) (hN : p * (delta + u) < N)
    (hR0 : 0 < R0) (hupper : R0 < p * (1 - u)) :
    R0 ^ 2 < r * N := by
  have hdpos : 0 < delta := lt_of_lt_of_le (by norm_num) hdelta
  have hRpos : 0 < delta + u := add_pos hdpos hu
  have hNpos : 0 < N := lt_trans (mul_pos hp hRpos) hN
  have hus : 0 < 1 - u := sub_pos.mpr hu1
  have hsquare : 0 < delta * (delta + u) - (1 - u) ^ 2 := by
    have hleft : 0 ≤ (delta - 1) * (delta + 1) := by positivity
    have hright : 0 < u * (delta + 2 - u) := by
      apply mul_pos hu
      linarith only [hdelta, hu1]
    nlinarith only [hleft, hright]
  have hsum : 0 < (r - p * delta) * N +
      p * delta * (N - p * (delta + u)) +
      p ^ 2 * (delta * (delta + u) - (1 - u) ^ 2) +
      (p * (1 - u) - R0) * (p * (1 - u) + R0) := by
    have h1 : 0 < r - p * delta := sub_pos.mpr hr
    have h2 : 0 < N - p * (delta + u) := sub_pos.mpr hN
    have h3 : 0 < p * (1 - u) - R0 := sub_pos.mpr hupper
    positivity
  have hid : r * N - R0 ^ 2 = (r - p * delta) * N +
      p * delta * (N - p * (delta + u)) +
      p ^ 2 * (delta * (delta + u) - (1 - u) ^ 2) +
      (p * (1 - u) - R0) * (p * (1 - u) + R0) := by ring
  exact sub_pos.mp (hid ▸ hsum)

/-- The same source bounds compare the coefficient of the positive input.
No strictly positive lower bound on delta - 1 is required. -/
theorem source_delta_gap (alpha p delta u R0 : ℝ)
    (hp : 0 < p) (hdelta : 1 ≤ delta) (hu : 0 < u)
    (halpha : p * (delta + u) < alpha)
    (hupper : R0 < p * (1 - u)) :
    R0 * (delta + u) < alpha * delta := by
  have hdpos : 0 < delta := lt_of_lt_of_le (by norm_num) hdelta
  have hRpos : 0 < delta + u := add_pos hdpos hu
  have hdeltaus : 0 < delta - (1 - u) := by linarith only [hdelta, hu]
  have hsum : 0 < delta * (alpha - p * (delta + u)) +
      p * (delta + u) * (delta - (1 - u)) +
      (delta + u) * (p * (1 - u) - R0) := by
    have h1 := sub_pos.mpr halpha
    have h2 := sub_pos.mpr hupper
    positivity
  nlinarith only [hsum]

/-- A positive terminal balance, rather than an extrapolated infinite
coefficient endpoint, supplies the compensating row comparison. -/
theorem terminal_compensation
    (alpha f W r N Delta L R0 j k B t delta R X G S : ℝ)
    (hf : 0 < f) (hW : 0 < W) (hr : 0 < r) (hDelta : 0 < Delta)
    (hL : 0 < L) (hLR : L < R0) (hj : 0 < j) (hB : 0 < B)
    (ht : 0 ≤ t) (hX : 0 ≤ X)
    (halpha : f * W < alpha) (hterminal : N < f * Delta)
    (hsquare : R0 ^ 2 < r * N)
    (hbalance : k * L = r * j * Delta + B)
    (hdelta : R0 * R < alpha * delta)
    (hG : G = 1 + k + j * X + t * delta)
    (hS : S = j * W + t * R) : R0 * S < alpha * G := by
  have halphapos : 0 < alpha := lt_trans (mul_pos hf hW) halpha
  have hR0 : 0 < R0 := lt_trans hL hLR
  have hgain : 0 < alpha - f * W := sub_pos.mpr halpha
  have hterm : 0 < f * Delta - N := sub_pos.mpr hterminal
  have hsquared : 0 < r * N - R0 ^ 2 := sub_pos.mpr hsquare
  have hremaining : 0 < R0 - L := sub_pos.mpr hLR
  have hid : L * (alpha * k - j * W * R0) =
      alpha * B + j * ((alpha - f * W) * r * Delta +
      W * r * (f * Delta - N) + W * (r * N - R0 ^ 2) +
      W * R0 * (R0 - L)) := by
    calc
      L * (alpha * k - j * W * R0) =
          alpha * (k * L) - L * j * W * R0 := by ring
      _ = alpha * (r * j * Delta + B) - L * j * W * R0 := by rw [hbalance]
      _ = _ := by ring
  have hscaled : 0 < L * (alpha * k - j * W * R0) := by
    rw [hid]
    positivity
  have hcore : 0 < alpha * k - j * W * R0 :=
    (mul_pos_iff_of_pos_left hL).mp hscaled
  have hinput : 0 < alpha * delta - R0 * R := sub_pos.mpr hdelta
  have hsum : 0 < alpha + (alpha * k - j * W * R0) +
      alpha * j * X + t * (alpha * delta - R0 * R) := by positivity
  rw [hG, hS]
  nlinarith only [hsum]

/-- Five independently proved physical comparisons yield a strict terminal
cone gap. The expression is undivided throughout. -/
theorem terminal_gap
    (U S R0 J K D B f Z H V M : ℝ)
    (hS : 0 < S) (hJ : 0 < J) (hK : 0 < K) (hD : 0 < D)
    (hf : 0 < f) (hH : 0 < H)
    (hU : R0 * S < U) (hrow : D * B < R0 * J)
    (hB : f * Z < B) (hgeometry : H * V < Z * K)
    (hterminal : M < f * V) :
    0 < U * J * K - D * H * M * S := by
  have h1 := sub_pos.mpr hU
  have h2 := sub_pos.mpr hrow
  have h3 := sub_pos.mpr hB
  have h4 := sub_pos.mpr hgeometry
  have h5 := sub_pos.mpr hterminal
  have hsum : 0 < (U - R0 * S) * J * K + (R0 * J - D * B) * S * K +
      D * (B - f * Z) * S * K + D * f * (Z * K - H * V) * S +
      D * H * (f * V - M) * S := by positivity
  nlinarith only [hsum]

#print axioms physical_product_positive
#print axioms normalized_square_gap
#print axioms source_delta_gap
#print axioms terminal_compensation
#print axioms terminal_gap
end Maths.SixSpeciesClassification.TwoGap

import Maths.SixSpeciesClassification.RowFiveCompensation

/-! Actual-population sign comparisons and reduced-cone elimination for the
two optional row-one inputs. The literal matrix, support guards, and exhaustive
root coverage are verified separately. Optional coefficients are nonnegative. -/
namespace Maths.SixSpeciesClassification.RowOneExtension

/-- The physical source-11 population identity controls sigma + Y even when
Y has no known sign. This is the essential new comparison at face 28. -/
theorem source_eleven_population_sum (D2 sigma Y h A Q u i C : ℝ)
    (hD2 : 0 < D2) (hh : 0 < h) (hA : 0 < A) (hQ : 0 ≤ Q)
    (hu : 0 < u) (hi : 0 ≤ i) (hC : 0 ≤ C)
    (hresident : D2 * (sigma + Y) = h * A + Q * u + i * C) :
    0 < sigma + Y := by
  have hright : 0 < h * A + Q * u + i * C := by positivity
  have hprod : 0 < D2 * (sigma + Y) := hresident ▸ hright
  exact (mul_pos_iff_of_pos_left hD2).mp hprod

/-- Positive resident populations make the changed middle invasion positive
for every zero/positive choice of both new inputs. -/
theorem middle_input_positive (I r c u p rho Y q x4 : ℝ)
    (hr : 0 < r) (hc : 0 ≤ c) (hu : 0 < u) (hp : 0 ≤ p)
    (hsum : 0 < rho + Y) (hq : 0 ≤ q) (hx4 : 0 < x4)
    (hresident : I = r + c * u + p * (rho + Y) + q * x4) : 0 < I := by
  rw [hresident]
  positivity

/-- Establish F before comparing the two source populations. This avoids
assuming a missing-species invasion sign in the exact support guard. -/
theorem invasion_and_displacement (I IT gamma omega F beta c x u r p rho X : ℝ)
    (hI : 0 < I) (hIT : 0 ≤ IT) (hgamma : 0 < gamma) (homega : 0 ≤ omega)
    (hbeta : 0 < beta) (hc : 0 < c) (hr : 0 < r) (hp : 0 ≤ p)
    (hsum : 0 < rho + X)
    (hrow1 : I * gamma + IT * omega ≤ F * beta)
    (hresident : c * (x - u) - F = r + p * (rho + X)) :
    0 < F ∧ u < x := by
  have hpositive : 0 < I * gamma + IT * omega := by positivity
  have hprod : 0 < F * beta := lt_of_lt_of_le hpositive hrow1
  have hF : 0 < F := (mul_pos_iff_of_pos_right hbeta).mp hprod
  have hmargin : 0 < r + p * (rho + X) := by positivity
  have hdiff : 0 < c * (x - u) := by linarith only [hresident, hF, hmargin]
  have hx := (mul_pos_iff_of_pos_left hc).mp hdiff
  exact ⟨hF, sub_pos.mp hx⟩

/-- The source-11 population identity, middle growth, and saturated first row
give the needed source displacement in a single noncircular implication. -/
theorem source_eleven_sign_order
    (D2 sigma Y h A Q u i C I r c p q x4 IT gamma omega F beta x X : ℝ)
    (hD2 : 0 < D2) (hh : 0 < h) (hA : 0 < A) (hQ : 0 ≤ Q)
    (hu : 0 < u) (hi : 0 ≤ i) (hC : 0 ≤ C)
    (hr : 0 < r) (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx4 : 0 < x4)
    (hIT : 0 ≤ IT) (hgamma : 0 < gamma) (homega : 0 ≤ omega) (hbeta : 0 < beta)
    (hsum : 0 < sigma + X)
    (hpopulation : D2 * (sigma + Y) = h * A + Q * u + i * C)
    (hmiddle : I = r + c * u + p * (sigma + Y) + q * x4)
    (hrow1 : I * gamma + IT * omega ≤ F * beta)
    (hdisplacement : c * (x - u) - F = r + p * (sigma + X)) :
    0 < sigma + Y ∧ 0 < I ∧ 0 < F ∧ u < x := by
  have hy := source_eleven_population_sum D2 sigma Y h A Q u i C
    hD2 hh hA hQ hu hi hC hpopulation
  have hI := middle_input_positive I r c u p sigma Y q x4
    hr (le_of_lt hc) hu hp hy hq hx4 hmiddle
  exact ⟨hy, hI, invasion_and_displacement I IT gamma omega F beta c x u r p sigma X
    hI hIT hgamma homega hbeta hc hr hp hsum hrow1 hdisplacement⟩

/-- Row three compresses the optional source-7 contribution without losing
the exact source coefficient used in the weighted elimination. -/
theorem source_three_compression (E eta Bv h A : ℝ)
    (hrow3 : E * eta ≤ Bv) (hresident : E + Bv = h * A) :
    E * (1 + eta) ≤ h * A := by nlinarith only [hrow3, hresident]

/-- Positive displacement supplies the strict source gain. This form covers
the source-3 identity with residual 1+X and the source-11 identity with y. -/
theorem source_gain (E h f T Q x u residual : ℝ)
    (hQ : 0 ≤ Q) (hdisplacement : u < x) (hresidual : 0 < residual)
    (hresident : E - h * f * T = Q * (x - u) + residual) : h * f * T < E := by
  have hdiff := sub_pos.mpr hdisplacement
  have hright : 0 < Q * (x - u) + residual := by positivity
  linarith only [hresident, hright]

/-- The positive physical comparisons and the four actual weighted rows
exclude the reduced row-one family. The strict source gain is derived from
the population displacement identity, not assumed as a final cone gap. -/
theorem reduced_cone_exclusion
    (i G J D j Z D2 Q x H M f K b E h C T A S beta gamma omega
      sourceQ u residual : ℝ)
    (hi : 0 < i) (hG : 0 < G) (hJ : 0 < J) (hD : 0 < D)
    (hj : 0 < j) (hZ : 0 < Z) (hQ : 0 < Q) (hx : 0 < x)
    (hH : 0 ≤ H) (hM : 0 < M) (hf : 0 < f) (hK : 0 < K) (hb : 0 < b)
    (hh : 0 < h) (hC : 0 ≤ C) (hT : 0 < T) (hA : 0 < A)
    (hsourceQ : 0 ≤ sourceQ) (hdisplacement : u < x) (hresidual : 0 < residual)
    (hresident : i * G = D2 * Z + Q * x)
    (hmargin : i * j * D < D2 * J) (hHbound : H < b * Z) (hKbound : b * M < f * K)
    (hsourcegain : E - h * f * T = sourceQ * (x - u) + residual)
    (hsum : G + C = j * T)
    (hrow2 : A ≤ M * omega) (hrow0 : K * omega ≤ H * gamma)
    (hrow5 : J * gamma ≤ D * (S + beta)) (hrow4 : G * beta ≤ C * S)
    (hsource : E * S ≤ h * A) : False := by
  have hproduct := RowFiveCompensation.resident_product_gap i G J D j Z D2 Q x
    hi hZ hQ hx hJ hresident hmargin
  have hterminal := RowFiveCompensation.terminal_product_gap D j H M f G J K b Z
    hD hj hM hb hG hJ hHbound hKbound hproduct
  have hgain := source_gain E h f T sourceQ x u residual
    hsourceQ hdisplacement hresidual hsourcegain
  have hE : 0 < E := lt_trans (by positivity) hgain
  have hnecessary := RowFiveCompensation.source_cycle_bound A M K H J D G C S beta gamma
    omega E h hA (le_of_lt hM) (le_of_lt hK) hH (le_of_lt hJ) (le_of_lt hD)
    (le_of_lt hG) hC (le_of_lt hE) hrow2 hrow0 hrow5 hrow4 hsource
  exact RowFiveCompensation.weighted_cycle_contradiction D j H M f G J K E h C T
    hh hT hG hJ hK hterminal hgain hsum hnecessary

end Maths.SixSpeciesClassification.RowOneExtension

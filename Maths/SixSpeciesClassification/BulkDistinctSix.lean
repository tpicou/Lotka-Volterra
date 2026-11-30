import Maths.SixSpeciesClassification.BulkDistinctActual

/-! The selected six-face case; physical E forces the needed F0 sign. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters
namespace Internal

theorem numerator_FE_exclusion (z : Parameters) (hz : Positives z)
    (hscalar : ScalarGap z) (hC2 : 0<z.C2n) (hD2 : 0<z.D2n)
    (hA0 : 0<z.A0n) (hA5 : 0<z.A5n) (hB0 : 0<z.B0n)
    (hC3 : 0<z.C3n) (hD4 : 0<z.D4n) (hF2 : 0<z.F2n) (hF0 : 0<z.F0n)
    (wa wb wc wd wf we : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf) (hwe : 0<we)
    (hrow0 : z.A0n*wa+z.B0n*wb+z.F0n*wf≤z.D0n*wd)
    (hrow2 : z.F2n*wf+z.E2n*we≤z.A2n*wa)
    (hrow3 : z.C3n*wc≤z.F3n*wf+z.E3n*we)
    (hrow4 : z.D4n*wd≤z.C4n*wc)
    (hrow5 : z.A5n*wa≤z.B5n*wb) : False := by
  have hP := P_pos hz; have he := hz.e; have hg := hz.g; have hk := hz.k
  have hE2 : 0<z.E2n := by rw [insertion_two_n]; positivity
  have h0 : z.A0n*wa+z.B0n*wb≤z.D0n*wd := by
    have := mul_pos hF0 hwf
    linarith only [hrow0,this]
  by_cases hF3 : 0<z.F3n
  · have hE3 : 0<z.E3n := by rw [insertion_three_n]; positivity
    have hq := F3n_forces_q hz hF3
    have hQ := Q_pos hz; have hf := hz.f; have hY := resident_dcm_pos hz
    have hr := source_ratio_F_n z
    have hrest : 0<z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q := by positivity
    have hratio0 : 0<z.g*z.F2n-z.e*z.F3n := by linarith only [hr,hrest]
    have hratio : z.F3n*z.E2n<z.F2n*z.E3n := by
      have hid := insertion_ratio_n z
      have hpos : 0<z.k*z.F0n*(z.g*z.F2n-z.e*z.F3n) := by positivity
      nlinarith only [hid,hpos]
    let merged := we+wf*z.F3n/z.E3n
    have hmerged : 0<merged := by dsimp [merged]; positivity
    have hthree : z.E3n*merged=z.E3n*we+z.F3n*wf := by
      dsimp [merged]
      field_simp [ne_of_gt hE3] <;> ring
    have htwoid : z.E3n*(z.E2n*merged-(z.E2n*we+z.F2n*wf))=
        wf*(z.E2n*z.F3n-z.F2n*z.E3n) := by
      dsimp [merged]
      field_simp [ne_of_gt hE3] <;> ring
    have htwo : z.E2n*merged≤z.E2n*we+z.F2n*wf := by
      have hnegative : z.E2n*z.F3n-z.F2n*z.E3n<0 := by nlinarith only [hratio]
      have hright := mul_neg_of_pos_of_neg hwf hnegative
      by_contra hn
      have hpositive : 0<z.E2n*merged-(z.E2n*we+z.F2n*wf) := by
        linarith only [lt_of_not_ge hn]
      have hbad := mul_pos hE3 hpositive
      linarith only [htwoid,hright,hbad]
    apply numerator_E_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4 hE2
      wa wb wc wd merged hwa hwb hwc hwd hmerged h0
    · linarith only [hrow2,htwo]
    · rw [hthree]
      linarith only [hrow3]
    · exact hrow4
    · exact hrow5
  · have hF3le := le_of_not_gt hF3
    have hF3wf := mul_nonpos_of_nonpos_of_nonneg hF3le (le_of_lt hwf)
    have hF2wf := mul_pos hF2 hwf
    apply numerator_E_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4 hE2
      wa wb wc wd we hwa hwb hwc hwd hwe h0
    · linarith only [hrow2,hF2wf]
    · linarith only [hrow3,hF3wf]
    · exact hrow4
    · exact hrow5

theorem matrix_FE_exclusion (z : Parameters) (hz : Positives z) (hscalar : ScalarGap z)
    (v : ActualCore z) (F E : State)
    (hF : FacePhysical z 50 F) (hE : FacePhysical z 51 E)
    (hgain : 0<growth z F 2) (wa wb wc wd wf we : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf) (hwe : 0<we)
    (hsat : ∀ i : Fin 6, wa*growth z v.A i+wb*growth z v.B i+wc*growth z v.C i+
      wd*growth z v.D i+wf*growth z F i+we*growth z E i≤0) : False := by
  rcases v.numerators hz with ⟨hA0,hA5,hB0,hC3,hD4,hC2,hD2⟩
  have hF2 : 0<z.F2n := by
    rw [←growth50_2 hF]
    exact mul_pos (Q_pos hz) hgain
  have hF0 : 0<z.F0n := by
    rw [←insertion_zero_n z,←coordinate51_0 hE]
    exact mul_pos (mul_pos (P_pos hz) (Q_pos hz)) (hE.positive 0 (by decide))
  apply numerator_FE_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4 hF2 hF0
    (scaleA z wa) (scaleB z wb) (scaleC z wc) (scaleD z wd) (scaleF z wf) (scaleE z we)
    (scaleA_pos hz hwa) (scaleB_pos hz hwb) (scaleC_pos hz hwc)
    (scaleD_pos hz hwd) (scaleF_pos hz hwf) (scaleE_pos hz hwe)
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 0)
    rw [actual_row_FE_0 v F hF E hE wa wb wc wd wf we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 2)
    rw [actual_row_FE_2 v F hF E hE wa wb wc wd wf we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 3)
    rw [actual_row_FE_3 v F hF E hE wa wb wc wd wf we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 4)
    rw [actual_row_FE_4 v F hF E hE wa wb wc wd wf we] at hh
    linarith only [hh]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (commonDen_pos hz)) (hsat 5)
    rw [actual_row_FE_5 v F hF E hE wa wb wc wd wf we] at hh
    linarith only [hh]

end Internal
end Maths.SixSpeciesClassification.BulkDistinct

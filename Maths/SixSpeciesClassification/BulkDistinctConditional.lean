import Maths.SixSpeciesClassification.BulkDistinctSigns
import Maths.SixSpeciesClassification.BulkDistinctWeights

/-! Internal composition lemmas. The scalar argument is explicit here so that
the final matrix endpoints can consume its separately proved theorem. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters
namespace Internal

def ScalarGap (z : Parameters) : Prop :=
  1<z.e → 0<z.q → 0<z.C2n → 0<z.D2n → 0<z.D0oldn →
  0<z.C4n → 0< -z.v0+z.d0*z.Zcone → 0<z.H50formal

theorem numerator_cycle_exclusion_of_loss (z : Parameters) (hz : Positives z)
    (hscalar : ScalarGap z) (hC2 : 0<z.C2n) (hD2 : 0<z.D2n)
    (hA0 : 0<z.A0n) (hB5 : 0<z.B5n) {B0 : ℝ} (hB0 : 0<B0)
    (hC3 : 0<z.C3n) (hD4 : 0<z.D4n)
    (G0 G2 G3 wa wb wc wd wf : ℝ) (hG2 : 0<G2)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf)
    (hsource : 0<z.A2n → 0<G3 →
      (z.e+z.b)*G3*z.Q < z.g*(z.A0n*G2+z.A2n*G0))
    (hq : 0<G3 → 0<z.q)
    (hrow0 : z.A0n*wa+B0*wb+G0*wf≤z.D0n*wd)
    (hrow2 : G2*wf≤z.A2n*wa)
    (hrow3 : z.C3n*wc≤G3*wf)
    (hrow4 : z.D4n*wd≤z.C4n*wc) : False := by
  have hA2 := weighted_loss_pos G2 z.A2n wf wa hG2 hwf hwa hrow2
  have hG3 := weighted_loss_pos z.C3n G3 wc wf hC3 hwc hwf hrow3
  have hC4 := weighted_loss_pos z.D4n z.C4n wd wc hD4 hwd hwc hrow4
  have hs := hsource hA2 hG3
  have he := hz.e; have hb := hz.b; have hg := hz.g; have hQ := Q_pos hz
  have hspos : 0<z.A0n*G2+z.A2n*G0 := by
    have hleft : 0<(z.e+z.b)*G3*z.Q := by positivity
    by_contra hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) (le_of_not_gt hn)
    linarith only [hs,hleft,hbad]
  have hD0 := source_forces_D0 z.A0n B0 z.A2n G0 G2 z.D0n wa wb wd wf
    hA0 hB0 hA2 hwb hwd hwf hspos hrow0 hrow2
  have he1 := A2n_forces_e hz hA2
  have hformal := hscalar he1 (hq hG3) hC2 hD2 (D0oldn_pos hz hD0) hC4
    (formal_cone_pos hz he1 hD2 hB5)
  have hactual := H50_actual_pos hz he1 hC4 hformal
  have hcomparison : z.g*(z.e-1)*z.C4n*z.D0n<(z.e+z.b)*z.C3n*z.D4n := by
    dsimp [H50actual] at hactual
    linarith only [hactual]
  have hscaled := mul_lt_mul_of_pos_right hcomparison hQ
  have hscalarQ : z.g*((z.e-1)*z.Q)*z.C4n*z.D0n<((z.e+z.b)*z.Q)*z.C3n*z.D4n := by
    nlinarith only [hscaled]
  have hsourceQ : ((z.e+z.b)*z.Q)*G3<z.g*(z.A0n*G2+z.A2n*G0) := by
    nlinarith only [hs]
  have hgap := gap_from_scalar ((z.e-1)*z.Q) ((z.e+z.b)*z.Q) z.g
    z.A2n G3 z.C3n z.C4n z.D0n z.D4n (z.A0n*G2+z.A2n*G0)
    hg hG3 hC3 hC4 hD0 hD4 (A2n_upper hz) hsourceQ hscalarQ
  exact weighted_cycle_contradiction z.A0n B0 z.A2n G0 G2 G3 z.C3n z.C4n
    z.D0n z.D4n wa wb wc wd wf hA0 hB0 hA2 hC3 hC4 hD0 hD4 hwb hwf
    hrow0 hrow2 hrow3 hrow4 hgap

theorem numerator_cycle_exclusion (z : Parameters) (hz : Positives z)
    (hscalar : ScalarGap z) (hC2 : 0<z.C2n) (hD2 : 0<z.D2n)
    (hA0 : 0<z.A0n) (hA5 : 0<z.A5n) (hB0 : 0<z.B0n)
    (hC3 : 0<z.C3n) (hD4 : 0<z.D4n)
    (G0 G2 G3 wa wb wc wd wf : ℝ) (hG2 : 0<G2)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf)
    (hsource : 0<z.A2n → 0<G3 →
      (z.e+z.b)*G3*z.Q < z.g*(z.A0n*G2+z.A2n*G0))
    (hq : 0<G3 → 0<z.q)
    (hrow0 : z.A0n*wa+z.B0n*wb+G0*wf≤z.D0n*wd)
    (hrow2 : G2*wf≤z.A2n*wa)
    (hrow3 : z.C3n*wc≤G3*wf)
    (hrow4 : z.D4n*wd≤z.C4n*wc)
    (hrow5 : z.A5n*wa≤z.B5n*wb) : False := by
  exact numerator_cycle_exclusion_of_loss z hz hscalar hC2 hD2 hA0
    (weighted_loss_pos z.A5n z.B5n wa wb hA5 hwa hwb hrow5) hB0 hC3 hD4
    G0 G2 G3 wa wb wc wd wf hG2 hwa hwb hwc hwd hwf hsource hq hrow0 hrow2 hrow3 hrow4

theorem numerator_F_exclusion (z : Parameters) (hz : Positives z)
    (hscalar : ScalarGap z) (hC2 : 0<z.C2n) (hD2 : 0<z.D2n)
    (hA0 : 0<z.A0n) (hA5 : 0<z.A5n) (hB0 : 0<z.B0n)
    (hC3 : 0<z.C3n) (hD4 : 0<z.D4n) (hF2 : 0<z.F2n)
    (wa wb wc wd wf : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf)
    (hrow0 : z.A0n*wa+z.B0n*wb+z.F0n*wf≤z.D0n*wd)
    (hrow2 : z.F2n*wf≤z.A2n*wa)
    (hrow3 : z.C3n*wc≤z.F3n*wf)
    (hrow4 : z.D4n*wd≤z.C4n*wc)
    (hrow5 : z.A5n*wa≤z.B5n*wb) : False := by
  exact numerator_cycle_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4
    z.F0n z.F2n z.F3n wa wb wc wd wf hF2 hwa hwb hwc hwd hwf
    (fun hA hF => compensated_source_F hz hA hF2 hF) (F3n_forces_q hz)
    hrow0 hrow2 hrow3 hrow4 hrow5

theorem numerator_E_exclusion (z : Parameters) (hz : Positives z)
    (hscalar : ScalarGap z) (hC2 : 0<z.C2n) (hD2 : 0<z.D2n)
    (hA0 : 0<z.A0n) (hA5 : 0<z.A5n) (hB0 : 0<z.B0n)
    (hC3 : 0<z.C3n) (hD4 : 0<z.D4n) (hE2 : 0<z.E2n)
    (wa wb wc wd we : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwe : 0<we)
    (hrow0 : z.A0n*wa+z.B0n*wb≤z.D0n*wd)
    (hrow2 : z.E2n*we≤z.A2n*wa)
    (hrow3 : z.C3n*wc≤z.E3n*we)
    (hrow4 : z.D4n*wd≤z.C4n*wc)
    (hrow5 : z.A5n*wa≤z.B5n*wb) : False := by
  apply numerator_cycle_exclusion z hz hscalar hC2 hD2 hA0 hA5 hB0 hC3 hD4
    0 z.E2n z.E3n wa wb wc wd we hE2 hwa hwb hwc hwd hwe
  · intro hA hE
    simpa only [mul_zero,add_zero] using compensated_source_E hz hA hE2 hE
  · exact E3n_forces_q hz
  · simpa only [zero_mul,add_zero] using hrow0
  · exact hrow2
  · exact hrow3
  · exact hrow4
  · exact hrow5

end Internal
end Maths.SixSpeciesClassification.BulkDistinct

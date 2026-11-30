import Maths.SixSpeciesClassification.BulkDistinctScalarChartHighTransport

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

def HighCoefficientStatement : Prop :=
  ∀ (a E f g l u budget s w : ℝ),
    0<a → 0<E → 0<f → 0<g → 0<l → 0<u → 0<budget → 0≤s → 0≤w →
    0<HighSplitCoefficient.n81 a E f g l u budget s w

theorem hR_high_of_coefficients (certificate : HighCoefficientStatement)
    (z : Parameters) (hz : Positives z) (he : 1<z.e)
    (hC2 : 0<z.C2n) (hw : 0≤z.omega) : 0<z.HR := by
  have hd := d0_pos hz
  have hP := P_pos hz
  have hT := T_pos hz
  have he0 := hz.e
  have hbudget : z.C2n=(1-z.d0)*z.P-z.e*z.T := by
    dsimp only [C2n,S0]; ring
  have hdelta : 0<1-z.d0 := by
    have hp : 0<(1-z.d0)*z.P := by rw [hbudget] at hC2; nlinarith [mul_pos he0 hT]
    exact (mul_pos_iff_of_pos_right hP).mp hp
  let u := (1-z.d0)/z.d0
  let s := z.p/z.k
  let w := z.omega/(1+z.f)
  have hu : 0<u := div_pos hdelta hd
  have hs : 0≤s := div_nonneg hz.p (le_of_lt hz.k)
  have hF : 0<1+z.f := by have := hz.f; positivity
  have hww : 0≤w := div_nonneg hw (le_of_lt hF)
  have hD : (1+u)*z.d0=1 := by
    dsimp only [u]
    field_simp [ne_of_gt hd]
    ring
  have hsk : s*z.k=z.p := by
    dsimp only [s]
    field_simp [ne_of_gt hz.k]
  have hNk : 1+z.f+z.l*z.g+(1+z.f)*w=(1+z.f)*(1+s)*z.k := by
    dsimp only [w,s,omega,K]
    field_simp [ne_of_gt hF,ne_of_gt hz.k]
    ring
  have hc := certificate z.a0 (z.e-1) z.f z.g z.l u z.C2n s w
    (a0_pos hz) (sub_pos.mpr he) hz.f hz.g hz.l hu hC2 hs hww
  rw [←HighChart.target_eq_n81] at hc
  rw [HighChart.transport z u z.C2n s w hD hsk hNk hbudget] at hc
  have hscale : 0<u^2*(1+z.f+z.l*z.g+(1+z.f)*w)*(1+u)*(1+z.f)^2*(1+s) := by
    have := hz.f; have := hz.l; have := hz.g
    positivity
  exact (mul_pos_iff_of_pos_left hscale).mp hc

end Maths.SixSpeciesClassification.BulkDistinct

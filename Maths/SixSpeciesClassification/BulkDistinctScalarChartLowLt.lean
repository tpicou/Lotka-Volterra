import Maths.SixSpeciesClassification.BulkDistinctLowLtBridge
import Maths.SixSpeciesClassification.BulkDistinctLowLtSplitCoefficient

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem hR_low_lt (a : Parameters) (ha : Positives a) (he : 1<a.e)
    (tau : ℝ) (htau : 0<tau) (hwt : a.omega= -a.l*a.f*tau)
    (hbudget : 0<(1-a.d0-tau)*a.P-a.e*a.T) (hK : a.K<1) :
    0<a.HR+a.HU*tau := by
  let delta := 1-a.d0-tau
  let x := a.d0/delta
  let y := tau/delta
  let budget := delta*a.P-a.e*a.T
  let s := a.p/a.k
  let v := a.f*tau/a.g-1
  let w := 1/a.K-1
  have hdelta : 0<delta := by
    have hprod : 0<delta*a.P := by
      dsimp only [delta]
      nlinarith only [hbudget,mul_pos ha.e (T_pos ha)]
    exact (mul_pos_iff_of_pos_right (P_pos ha)).mp hprod
  have hx : 0<x := div_pos (d0_pos ha) hdelta
  have hy : 0<y := div_pos htau hdelta
  have hb : 0<budget := hbudget
  have hs : 0≤s := div_nonneg ha.p ha.k.le
  have hKpos : 0<a.K := by dsimp only [K]; exact add_pos_of_pos_of_nonneg ha.k ha.p
  have hF : 0<1+a.f := by have hf:=ha.f; positivity
  have hvg : (1+v)*a.g=a.f*tau := by
    dsimp only [v]
    field_simp [ha.g.ne']
    <;> ring
  have hvid : a.l*a.g*v=(1+a.f)*(1-a.K) := by
    dsimp only [omega] at hwt
    linear_combination a.l*hvg+hwt
  have hv : 0<v := by
    have hp : 0<a.l*a.g*v := by rw [hvid]; exact mul_pos hF (sub_pos.mpr hK)
    exact (mul_pos_iff_of_pos_left (mul_pos ha.l ha.g)).mp hp
  have hw : 0<w := by
    dsimp only [w]
    apply sub_pos.mpr
    exact (lt_div_iff₀ hKpos).2 (by simpa using hK)
  have hc := LowLtSplitCoefficient.lowlt_positive a.a0 (a.e-1) a.f x y budget s v w
    (a0_pos ha) (sub_pos.mpr he) ha.f hx hy hb hs hv hw
  rw [← LowLtChart.target_eq_n97] at hc
  have hid := LowLtChart.inverse_transport a ha tau hwt hbudget
  change LowLtChart.target a.a0 (a.e-1) a.f x y budget s v w=
    (1+x+y)^2*(1+v)^2*(a.f*y*v)^2*v*(1+w)^2*(1+s)*(a.HR+a.HU*tau) at hid
  rw [hid] at hc
  have hscale : 0<(1+x+y)^2*(1+v)^2*(a.f*y*v)^2*v*(1+w)^2*(1+s) := by
    have hf:=ha.f
    positivity
  exact (mul_pos_iff_of_pos_left hscale).mp hc

end Maths.SixSpeciesClassification.BulkDistinct

import Maths.SixSpeciesClassification.BulkDistinctLowGeParameters
import Maths.SixSpeciesClassification.BulkDistinctLowGeSplitCoefficient

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem hR_low_ge (a : Parameters) (ha : Positives a) (he : 1<a.e)
    (tau : ℝ) (htau : 0<tau) (hwt : a.omega= -a.l*a.f*tau)
    (hbudget : 0<(1-a.d0-tau)*a.P-a.e*a.T) (hK : 1≤a.K) :
    0<a.HR+a.HU*tau := by
  let delta := 1-a.d0-tau
  let x := a.d0/delta
  let y := tau/delta
  let z := delta*a.P-a.e*a.T
  let s := a.p/a.k
  let v := a.g-a.f*tau
  obtain ⟨hx,hy,hs,hv⟩ := LowGeChart.parameters a ha tau htau hwt hbudget hK
  change 0<x at hx
  change 0<y at hy
  change 0≤s at hs
  change 0≤v at hv
  have hz : 0<z := hbudget
  have hF : 0<1+a.f := by have hf:=ha.f; positivity
  have hc := LowGeSplitCoefficient.lowge_positive a.a0 (a.e-1) a.f a.l x y z s v
    (a0_pos ha) (sub_pos.mpr he) ha.f ha.l hx hy hz hs hv
  rw [← LowGeChart.target_eq_n88] at hc
  have hid := LowGeChart.transport a ha tau htau hwt hbudget
  change LowGeChart.target a.a0 (a.e-1) a.f a.l x y z s v=
    (1+x+y)^3*((1+a.f)+a.l*v)*(1+a.f)^2*(1+s)*(a.HR+a.HU*tau) at hid
  rw [hid] at hc
  have hscale : 0<(1+x+y)^3*((1+a.f)+a.l*v)*(1+a.f)^2*(1+s) := by
    have hl:=ha.l
    positivity
  exact (mul_pos_iff_of_pos_left hscale).mp hc

end Maths.SixSpeciesClassification.BulkDistinct

import Maths.SixSpeciesClassification.BulkDistinctLowGeBridge

namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeChart
open Parameters

theorem parameters (a : Parameters) (ha : Positives a)
    (tau : ℝ) (htau : 0<tau) (hwt : a.omega= -a.l*a.f*tau)
    (hbudget : 0<(1-a.d0-tau)*a.P-a.e*a.T) (hK : 1≤a.K) :
    0<a.d0/(1-a.d0-tau) ∧ 0<tau/(1-a.d0-tau) ∧
    0≤a.p/a.k ∧ 0≤a.g-a.f*tau := by
  have hdelta : 0<1-a.d0-tau := by
    have hT := T_pos ha
    have hprod : 0<(1-a.d0-tau)*a.P := by nlinarith only [hbudget,mul_pos ha.e hT]
    exact (mul_pos_iff_of_pos_right (P_pos ha)).mp hprod
  have hF : 0<1+a.f := by have hf:=ha.f; positivity
  have hvid : a.l*(a.g-a.f*tau)=(1+a.f)*(a.K-1) := by
    dsimp [omega] at hwt
    nlinarith only [hwt]
  have hv : 0≤a.g-a.f*tau := by
    have hp : 0≤a.l*(a.g-a.f*tau) := by rw [hvid]; exact mul_nonneg hF.le (sub_nonneg.mpr hK)
    exact (mul_nonneg_iff_of_pos_left ha.l).mp hp
  exact ⟨div_pos (d0_pos ha) hdelta,div_pos htau hdelta,div_nonneg ha.p ha.k.le,hv⟩

end Maths.SixSpeciesClassification.BulkDistinct.LowGeChart

import Maths.SixSpeciesClassification.BulkDistinctScalarGeometry
import Maths.SixSpeciesClassification.BulkDistinctScalarCharts

/-! Exhaustive coefficient-region assembly for the strengthened scalar gap. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem h50_pos (z : Parameters) (hz : Positives z)
    (he : 1<z.e) (hq : 0<z.q) (hC2 : 0<z.C2n) (hD2 : 0<z.D2n)
    (hD0old : 0<z.D0oldn) (hC4 : 0<z.C4n)
    (hcone : 0< -z.v0+z.d0*z.Zcone) : 0<z.H50formal := by
  by_cases hw : 0≤z.omega
  · exact H50formal_of_high hz he hq hD0old (hR_high z hz he hC2 hw)
  · have hwneg : z.omega<0 := lt_of_not_ge hw
    let tau := -z.omega/(z.l*z.f)
    have hden : 0<z.l*z.f := mul_pos hz.l hz.f
    have htau : 0<tau := by
      dsimp [tau]
      exact div_pos (neg_pos.mpr hwneg) hden
    have hwt : z.omega= -z.l*z.f*tau := by
      dsimp [tau]
      field_simp [hz.l.ne',hz.f.ne'] <;> ring
    obtain ⟨hh,hbudget⟩ := low_cone_budget hz he hq hD2 hC4 hcone tau htau hwt
    have hR : 0<z.HR+z.HU*tau := by
      by_cases hK : 1≤z.K
      · exact hR_low_ge z hz he tau htau hwt hbudget hK
      · exact hR_low_lt z hz he tau htau hwt hbudget (lt_of_not_ge hK)
    exact H50formal_of_low hz he hq hD0old tau hh hR

end Maths.SixSpeciesClassification.BulkDistinct

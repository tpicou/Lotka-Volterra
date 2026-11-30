import Maths.SixSpeciesClassification.BulkDistinctDefinitions

/-! Ordered-field elimination of the original positive mixture weights. -/
namespace Maths.SixSpeciesClassification.BulkDistinct

theorem weighted_loss_pos (gain loss u v : ℝ)
    (hg : 0<gain) (hu : 0<u) (hv : 0<v) (hrow : gain*u≤loss*v) :
    0<loss := by
  by_contra hn
  have hbad := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt hv)
  have hgood := mul_pos hg hu
  linarith only [hrow,hbad,hgood]

theorem source_weight_bound (A0 B0 A2 F0 F2 D0 wa wb wd wf : ℝ)
    (hA0 : 0<A0) (hB0 : 0<B0) (hA2 : 0<A2) (hwb : 0<wb)
    (hrow0 : A0*wa+B0*wb+F0*wf≤D0*wd)
    (hrow2 : F2*wf≤A2*wa) :
    (A0*F2+A2*F0)*wf < A2*D0*wd := by
  have hr0 := mul_le_mul_of_nonneg_left hrow0 (le_of_lt hA2)
  have hr2 := mul_le_mul_of_nonneg_left hrow2 (le_of_lt hA0)
  have hstrict : 0<A2*B0*wb := by positivity
  nlinarith only [hr0,hr2,hstrict]

theorem source_forces_D0 (A0 B0 A2 F0 F2 D0 wa wb wd wf : ℝ)
    (hA0 : 0<A0) (hB0 : 0<B0) (hA2 : 0<A2)
    (hwb : 0<wb) (hwd : 0<wd) (hwf : 0<wf)
    (hsource : 0<A0*F2+A2*F0)
    (hrow0 : A0*wa+B0*wb+F0*wf≤D0*wd)
    (hrow2 : F2*wf≤A2*wa) : 0<D0 := by
  have hbound := source_weight_bound A0 B0 A2 F0 F2 D0 wa wb wd wf
    hA0 hB0 hA2 hwb hrow0 hrow2
  have hpositive := mul_pos hsource hwf
  by_contra hn
  have hbad : A2*D0*wd≤0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA2) (le_of_not_gt hn)) (le_of_lt hwd)
  linarith only [hbound,hpositive,hbad]

theorem gap_from_scalar (upper coef g A2 F3 C3 C4 D0 D4 S : ℝ)
    (hg : 0<g) (hF3 : 0<F3) (hC3 : 0<C3) (hC4 : 0<C4)
    (hD0 : 0<D0) (hD4 : 0<D4) (hA2 : A2<upper)
    (hsource : coef*F3<g*S)
    (hscalar : g*upper*C4*D0<coef*C3*D4) :
    A2*F3*C4*D0<S*C3*D4 := by
  have hs := mul_lt_mul_of_pos_right hsource (show 0<C3*D4 by positivity)
  have ht := mul_lt_mul_of_pos_right hscalar hF3
  have ha := mul_lt_mul_of_pos_left hA2 (show 0<g*F3*C4*D0 by positivity)
  have hp : g*(A2*F3*C4*D0)<g*(S*C3*D4) := by nlinarith only [hs,ht,ha]
  by_contra hn
  have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (le_of_lt hg)
  linarith only [hp,hbad]

theorem weighted_cycle_contradiction (A0 B0 A2 F0 F2 F3 C3 C4 D0 D4 wa wb wc wd wf : ℝ)
    (hA0 : 0<A0) (hB0 : 0<B0) (hA2 : 0<A2)
    (hC3 : 0<C3) (hC4 : 0<C4) (hD0 : 0<D0) (hD4 : 0<D4)
    (hwb : 0<wb) (hwf : 0<wf)
    (hrow0 : A0*wa+B0*wb+F0*wf≤D0*wd)
    (hrow2 : F2*wf≤A2*wa)
    (hrow3 : C3*wc≤F3*wf)
    (hrow4 : D4*wd≤C4*wc)
    (hgap : A2*F3*C4*D0<(A0*F2+A2*F0)*C3*D4) : False := by
  have hs := source_weight_bound A0 B0 A2 F0 F2 D0 wa wb wd wf
    hA0 hB0 hA2 hwb hrow0 hrow2
  have ht3 := mul_le_mul_of_nonneg_left hrow3 (le_of_lt hC4)
  have ht4 := mul_le_mul_of_nonneg_left hrow4 (le_of_lt hC3)
  have ht : C3*D4*wd≤C4*F3*wf := by nlinarith only [ht3,ht4]
  have hs' := mul_lt_mul_of_pos_right hs (show 0<C3*D4 by positivity)
  have ht' := mul_le_mul_of_nonneg_left ht (show 0≤A2*D0 by positivity)
  have hg' := mul_lt_mul_of_pos_right hgap hwf
  nlinarith only [hs',ht',hg']

end Maths.SixSpeciesClassification.BulkDistinct

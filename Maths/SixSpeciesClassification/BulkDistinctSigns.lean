import Maths.SixSpeciesClassification.BulkDistinctAlgebra

/-! Sign deductions and the compensated source, with no F0 sign assumption. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem resident_S_pos {z : Parameters} (hz : Positives z) : 0<z.S := by
  dsimp [S]; have := hz.i; have := hz.j; have := hz.f; have := hz.g; positivity
theorem resident_dcm_pos {z : Parameters} (hz : Positives z) : 0<z.d+z.c*z.m := by
  have := hz.d; have := hz.c; have := hz.m; positivity
theorem resident_acn_pos {z : Parameters} (hz : Positives z) : 0<z.a*z.c+z.n := by
  have := hz.a; have := hz.c; have := hz.n; positivity
theorem resident_D3n_pos {z : Parameters} (hz : Positives z) : 0<z.D3n := by
  have := VD_pos hz; have := d0_pos hz
  have := hz.f; have := hz.e; have := hz.g; have := hz.k; have := hz.p
  dsimp [D3n,K]; positivity

theorem A2n_upper {z : Parameters} (hz : Positives z) : z.A2n<(z.e-1)*z.Q := by
  have hid := A2_upper_identity z
  have hpos := mul_pos (resident_dcm_pos hz) (resident_S_pos hz)
  linarith only [hid,hpos]

theorem A2n_forces_e {z : Parameters} (hz : Positives z) (ha : 0<z.A2n) : 1<z.e := by
  have hu := A2n_upper hz
  by_contra hn
  have hnon : z.e-1≤0 := by linarith only [le_of_not_gt hn]
  have hp := mul_nonpos_of_nonpos_of_nonneg hnon (le_of_lt (Q_pos hz))
  linarith only [hu,hp,ha]

theorem A0n_lower {z : Parameters} (hz : Positives z) : (1+z.b)*z.Q<z.A0n := by
  have hid := A0_lower_identity z
  have hfirst := mul_pos (resident_acn_pos hz) (resident_S_pos hz)
  have hQ := Q_pos hz; have hf := hz.f; have hg := hz.g; have ht := hz.t
  have hlast : 0≤z.t*(z.f+z.g)*z.Q := by positivity
  linarith only [hid,hfirst,hlast]

theorem F3n_forces_q {z : Parameters} (hz : Positives z) (hf3 : 0<z.F3n) : 0<z.q := by
  have hQ := Q_pos hz
  have hf := hz.f; have hg := hz.g; have hk := hz.k; have hl := hz.l
  have hp := hz.p; have hc := hz.c
  have hconstant : 0<z.Q*(1+z.f+z.g*(z.k+z.l)) := by positivity
  by_contra hn
  have hbad := mul_nonpos_of_nonneg_of_nonpos
    (show 0≤z.g*z.p*z.c by positivity) (le_of_not_gt hn)
  have hid : z.F3n=z.g*z.p*z.c*z.q-z.Q*(1+z.f+z.g*(z.k+z.l)) := rfl
  linarith only [hid,hbad,hconstant,hf3]

theorem E3n_forces_q {z : Parameters} (hz : Positives z) (he3 : 0<z.E3n) : 0<z.q := by
  have hQ := Q_pos hz; have hP := P_pos hz
  have hf := hz.f; have hg := hz.g; have hk := hz.k; have hl := hz.l
  have hp := hz.p; have hc := hz.c; have ht := hz.t
  have hX := resident_acn_pos hz
  have hZ : 0<z.Zsource := by dsimp [Zsource]; positivity
  have hconstant : 0<z.Q*(z.P*(1+z.f)+z.g*(z.l+z.k*z.t)) := by positivity
  by_contra hn
  have hbad := mul_nonpos_of_nonneg_of_nonpos
    (le_of_lt (mul_pos hg hZ)) (le_of_not_gt hn)
  have hid : z.E3n=z.g*z.Zsource*z.q-z.Q*(z.P*(1+z.f)+z.g*(z.l+z.k*z.t)) := rfl
  linarith only [hid,hbad,hconstant,he3]

theorem compensated_source_F {z : Parameters} (hz : Positives z)
    (hA : 0<z.A2n) (hF2 : 0<z.F2n) (hF3 : 0<z.F3n) :
    (z.e+z.b)*z.F3n*z.Q < z.g*(z.A0n*z.F2n+z.A2n*z.F0n) := by
  have hq := F3n_forces_q hz hF3
  have hQ := Q_pos hz; have hS := resident_S_pos hz
  have he := hz.e; have hb := hz.b; have hg := hz.g; have hf := hz.f; have ht := hz.t
  have hX := resident_acn_pos hz; have hY := resident_dcm_pos hz
  have hr := source_ratio_F_n z
  have hrest : 0<z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q := by positivity
  have hratio : z.e*z.F3n<z.g*z.F2n := by linarith only [hr,hrest]
  have hmargin : 0<z.Q*(z.g+z.e*z.f)+z.g*(z.d+z.c*z.m)*z.q := by positivity
  have hprod := mul_pos he hF3
  have hgF : z.e*z.Q<z.g*z.F2n := by nlinarith only [hr,hmargin,hprod]
  have hfF := mul_pos hf hF2
  have hu := A2n_upper hz
  have hF : z.A2n<(z.f+z.g)*z.F2n := by nlinarith only [hgF,hfF,hu,hQ]
  have hs := source_compensation_n z
  have hc : 0<(z.e+z.b)*z.A2n*z.Q := by positivity
  have hbig : 0<(z.e*(z.a*z.c+z.n)+z.b*(z.d+z.c*z.m))*(z.F2n*z.S+z.A2n*z.q) := by positivity
  have hopen : 0≤z.e*z.t*((z.f+z.g)*z.F2n-z.A2n)*z.Q := by
    have := sub_pos.mpr hF; positivity
  have hsource : (z.e+z.b)*z.F2n*z.Q<z.e*(z.A0n*z.F2n+z.A2n*z.F0n) := by
    nlinarith only [hs,hc,hbig,hopen]
  have hs' := mul_lt_mul_of_pos_left hsource hg
  have hr' := mul_lt_mul_of_pos_right hratio (show 0<(z.e+z.b)*z.Q by positivity)
  have hclear : z.e*((z.e+z.b)*z.F3n*z.Q)<z.e*(z.g*(z.A0n*z.F2n+z.A2n*z.F0n)) := by
    nlinarith only [hs',hr']
  by_contra hn
  have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (le_of_lt he)
  linarith only [hclear,hbad]

theorem compensated_source_E {z : Parameters} (hz : Positives z)
    (hA : 0<z.A2n) (_hE2 : 0<z.E2n) (hE3 : 0<z.E3n) :
    (z.e+z.b)*z.E3n*z.Q < z.g*(z.A0n*z.E2n) := by
  have hq := E3n_forces_q hz hE3
  have hQ := Q_pos hz; have hP := P_pos hz
  have he := hz.e; have hb := hz.b; have hg := hz.g; have hf := hz.f
  have hY := resident_dcm_pos hz
  have he1 := A2n_forces_e hz hA
  have hA0 := A0n_lower hz
  have hA0pos : 0<z.A0n := lt_trans (by positivity) hA0
  have hr := source_ratio_E_n z
  have hrest : 0<z.P*(z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q) := by positivity
  have hratio : z.e*z.E3n<z.g*z.E2n := by linarith only [hr,hrest]
  have hr' := mul_lt_mul_of_pos_left hratio hA0pos
  have ha' := mul_lt_mul_of_pos_right hA0 (show 0<z.e*z.E3n by positivity)
  have hb' := mul_pos hb (sub_pos.mpr he1)
  have hcoef : z.e+z.b<z.e*(1+z.b) := by nlinarith only [hb']
  have hc' := mul_lt_mul_of_pos_right hcoef (show 0<z.Q*z.E3n by positivity)
  nlinarith only [hr',ha',hc']

theorem formal_cone_pos {z : Parameters} (hz : Positives z)
    (he1 : 1<z.e) (hD2 : 0<z.D2n) (hB5 : 0<z.B5n) :
    0< -z.v0+z.d0*z.Zcone := by
  have he := hz.e; have hl := hz.l; have hf := hz.f; have hg := hz.g; have hm := hz.m
  have hd0 := d0_pos hz; have hd := hz.d
  have hbudget := D2_source_identity z
  have hrest : 0<(z.e-1+z.d0)*(1+z.l*z.g) := by
    have := sub_pos.mpr he1; positivity
  have hp : 0<1-z.K+z.l*(z.f+z.g) := by
    by_contra hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos (le_of_lt he) (le_of_not_gt hn)
    linarith only [hbudget,hrest,hD2,hbad]
  have hv := v0_source_identity z
  have hplus : 0<z.l*z.f*(z.e-1) := by have := sub_pos.mpr he1; positivity
  have hvpos : 0<z.v0 := by linarith only [hv,hp,hplus]
  have hcone := B5_cone_identity z
  have hoptional : 0≤z.l*z.f*z.m := by positivity
  have hZ : 0<z.Zcone := by
    by_contra hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) (le_of_not_gt hn)
    linarith only [hcone,hB5,hvpos,hoptional,hbad]
  have hformal := formal_cone_identity z
  have hmZ : 0≤z.m*z.Zcone := by positivity
  linarith only [hformal,hB5,hoptional,hmZ]

theorem D0oldn_pos {z : Parameters} (hz : Positives z) (hD0 : 0<z.D0n) : 0<z.D0oldn := by
  have hid := D0_formal_identity z
  have ht := hz.t; have hD3 := resident_D3n_pos hz
  have hproduct : 0≤z.t*z.D3n := by positivity
  linarith only [hid,hD0,hproduct]

theorem H50_actual_pos {z : Parameters} (hz : Positives z) (he1 : 1<z.e)
    (hC4 : 0<z.C4n) (hformal : 0<z.H50formal) : 0<z.H50actual := by
  have hid := H50_actual_identity z
  have hg := hz.g; have ht := hz.t; have hD3 := resident_D3n_pos hz
  have he : 0<z.e-1 := sub_pos.mpr he1
  have hproduct : 0≤z.g*(z.e-1)*z.C4n*z.t*z.D3n := by positivity
  linarith only [hid,hformal,hproduct]

end Maths.SixSpeciesClassification.BulkDistinct

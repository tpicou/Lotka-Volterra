import Maths.SixSpeciesClassification.B01PooledDefinitions
import Maths.SixSpeciesClassification.BulkDistinctSigns
import Maths.SixSpeciesClassification.BulkDistinctScalar
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real

/-! Numerator facts for the pooled-source exclusion, with `a` allowed to vanish.

The sign lemmas of the bulk distinct family assume `0 < a`. Each one below repeats the
argument under `Base`, where only `0 ≤ a` is known. The scalar gap is the exception: it
is obtained from `h50_pos` by merging `a,n,t` into `a = a0+ε` and letting `ε → 0+`. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

section shift
variable (z : Parameters) (δ : ℝ)
@[simp] theorem shiftP_a : (shiftP z δ).a = z.a := rfl
@[simp] theorem shiftP_b : (shiftP z δ).b = z.b := rfl
@[simp] theorem shiftP_c : (shiftP z δ).c = z.c := rfl
@[simp] theorem shiftP_d : (shiftP z δ).d = z.d := rfl
@[simp] theorem shiftP_e : (shiftP z δ).e = z.e := rfl
@[simp] theorem shiftP_f : (shiftP z δ).f = z.f := rfl
@[simp] theorem shiftP_g : (shiftP z δ).g = z.g := rfl
@[simp] theorem shiftP_h : (shiftP z δ).h = z.h := rfl
@[simp] theorem shiftP_i : (shiftP z δ).i = z.i := rfl
@[simp] theorem shiftP_j : (shiftP z δ).j = z.j := rfl
@[simp] theorem shiftP_k : (shiftP z δ).k = z.k := rfl
@[simp] theorem shiftP_l : (shiftP z δ).l = z.l := rfl
@[simp] theorem shiftP_m : (shiftP z δ).m = z.m := rfl
@[simp] theorem shiftP_n : (shiftP z δ).n = z.n := rfl
@[simp] theorem shiftP_t : (shiftP z δ).t = z.t := rfl
@[simp] theorem shiftP_p : (shiftP z δ).p = z.p+δ := rfl
@[simp] theorem shiftP_P : (shiftP z δ).P = z.P := rfl
@[simp] theorem shiftP_Q : (shiftP z δ).Q = z.Q := rfl
@[simp] theorem shiftP_R : (shiftP z δ).R = z.R := rfl
@[simp] theorem shiftP_VD : (shiftP z δ).VD = z.VD := rfl
@[simp] theorem shiftP_S : (shiftP z δ).S = z.S := rfl
@[simp] theorem shiftP_q : (shiftP z δ).q = z.q := rfl
@[simp] theorem shiftP_A0n : (shiftP z δ).A0n = z.A0n := rfl
@[simp] theorem shiftP_A2n : (shiftP z δ).A2n = z.A2n := rfl
end shift

namespace Base
variable {z : Parameters} (hz : Base z)
include hz

theorem P_pos : 0<z.P := by dsimp [P]; have := hz.b; have := hz.k; positivity
theorem Q_pos : 0<z.Q := by dsimp [Q]; have := hz.c; have := hz.h; positivity
theorem R_pos : 0<z.R := by
  dsimp [R,L]; have := hz.d; have := hz.i; have := hz.f; have := hz.j; positivity
theorem VD_pos : 0<z.VD := by
  dsimp [VD]; have := hz.l; have := hz.e; have := hz.f; have := hz.g; positivity
theorem S_pos : 0<z.S := by
  dsimp [S]; have := hz.i; have := hz.j; have := hz.f; have := hz.g; positivity
theorem dcm_pos : 0<z.d+z.c*z.m := by
  have := hz.d; have := hz.c; have := hz.m; positivity
theorem acn_nonneg : 0≤z.a*z.c+z.n := by
  have := hz.a; have := hz.c; have := hz.n; positivity
theorem a0_nonneg : 0≤z.a0 := by
  dsimp [a0]; have := hz.a; have := hz.n; have := hz.t; positivity
theorem d0_pos : 0<z.d0 := by dsimp [d0]; have := hz.d; have := hz.m; positivity
theorem D3n_pos : 0<z.D3n := by
  have := hz.VD_pos; have := hz.d0_pos
  have := hz.f; have := hz.e; have := hz.g; have := hz.k; have := hz.p
  dsimp [D3n,K]; positivity
theorem B4n_gt_R : z.R<z.B4n := by
  have := hz.h; have := hz.e; have := hz.m; have := hz.g; have := hz.j
  have := hz.i; have := hz.f
  have : 0<z.h+(z.e+z.m)*z.L+z.g*z.j := by dsimp [L]; positivity
  dsimp [B4n]; linarith

theorem A2n_upper : z.A2n<(z.e-1)*z.Q := by
  have hid := A2_upper_identity z
  have hpos := mul_pos hz.dcm_pos hz.S_pos
  linarith only [hid,hpos]

theorem A0n_lower : (1+z.b)*z.Q≤z.A0n := by
  have hid := A0_lower_identity z
  have hfirst := mul_nonneg hz.acn_nonneg (le_of_lt hz.S_pos)
  have hQ := hz.Q_pos; have hf := hz.f; have hg := hz.g; have ht := hz.t
  have hlast : 0≤z.t*(z.f+z.g)*z.Q := by positivity
  linarith only [hid,hfirst,hlast]

theorem F3n_forces_q (hf3 : 0<z.F3n) : 0<z.q := by
  have hQ := hz.Q_pos
  have hf := hz.f; have hg := hz.g; have hk := hz.k; have hl := hz.l
  have hp := hz.p; have hc := hz.c
  have hconstant : 0<z.Q*(1+z.f+z.g*(z.k+z.l)) := by positivity
  by_contra hn
  have hbad := mul_nonpos_of_nonneg_of_nonpos
    (show 0≤z.g*z.p*z.c by positivity) (le_of_not_gt hn)
  have hid : z.F3n=z.g*z.p*z.c*z.q-z.Q*(1+z.f+z.g*(z.k+z.l)) := rfl
  linarith only [hid,hbad,hconstant,hf3]

theorem E3n_forces_q (he3 : 0<z.E3n) : 0<z.q := by
  have hQ := hz.Q_pos; have hP := hz.P_pos
  have hf := hz.f; have hg := hz.g; have hk := hz.k; have hl := hz.l
  have hp := hz.p; have hc := hz.c; have ht := hz.t
  have hX := hz.acn_nonneg
  have hZ : 0≤z.Zsource := by dsimp [Zsource]; positivity
  have hconstant : 0<z.Q*(z.P*(1+z.f)+z.g*(z.l+z.k*z.t)) := by positivity
  by_contra hn
  have hbad := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hg) hZ) (le_of_not_gt hn)
  have hid : z.E3n=z.g*z.Zsource*z.q-z.Q*(z.P*(1+z.f)+z.g*(z.l+z.k*z.t)) := rfl
  linarith only [hid,hbad,hconstant,he3]

/-- The terminal ratio `Γ·Q`, positive once `q > 0`. -/
theorem gamma_pos (hq : 0<z.q) : 0<z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q := by
  have hQ := hz.Q_pos; have := hz.g; have := hz.e; have := hz.f; have := hz.dcm_pos
  positivity

theorem compensated_source_F (hA : 0<z.A2n) (hF3 : 0<z.F3n) :
    (z.e+z.b)*z.F3n*z.Q < z.g*(z.A0n*z.F2n+z.A2n*z.F0n) := by
  have hq := hz.F3n_forces_q hF3
  have hQ := hz.Q_pos; have hS := hz.S_pos
  have he := hz.e; have hb := hz.b; have hg := hz.g; have hf := hz.f; have ht := hz.t
  have ha := hz.a; have hc := hz.c; have hn := hz.n
  have hX := hz.acn_nonneg; have hY := hz.dcm_pos
  have hr := source_ratio_F_n z
  have hrest := hz.gamma_pos hq
  have hratio : z.e*z.F3n<z.g*z.F2n := by linarith only [hr,hrest]
  have hF2 : 0<z.F2n := by
    have := mul_pos he hF3
    by_contra hn2
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) (le_of_not_gt hn2)
    linarith
  have hmargin : 0<z.Q*(z.g+z.e*z.f)+z.g*(z.d+z.c*z.m)*z.q := by positivity
  have hprod := mul_pos he hF3
  have hgF : z.e*z.Q<z.g*z.F2n := by nlinarith only [hr,hmargin,hprod]
  have hfF := mul_pos hf hF2
  have hu := hz.A2n_upper
  have hF : z.A2n<(z.f+z.g)*z.F2n := by nlinarith only [hgF,hfF,hu,hQ]
  have hs := source_compensation_n z
  have hc' : 0<(z.e+z.b)*z.A2n*z.Q := by positivity
  have hcoef : 0<z.e*(z.a*z.c+z.n)+z.b*(z.d+z.c*z.m) := by positivity
  have hbig : 0<(z.e*(z.a*z.c+z.n)+z.b*(z.d+z.c*z.m))*(z.F2n*z.S+z.A2n*z.q) := by
    have : 0<z.F2n*z.S+z.A2n*z.q := by positivity
    positivity
  have hopen : 0≤z.e*z.t*((z.f+z.g)*z.F2n-z.A2n)*z.Q := by
    have := sub_pos.mpr hF; positivity
  have hsource : (z.e+z.b)*z.F2n*z.Q<z.e*(z.A0n*z.F2n+z.A2n*z.F0n) := by
    nlinarith only [hs,hc',hbig,hopen]
  have hs' := mul_lt_mul_of_pos_left hsource hg
  have hr' := mul_lt_mul_of_pos_right hratio (show 0<(z.e+z.b)*z.Q by positivity)
  have hclear : z.e*((z.e+z.b)*z.F3n*z.Q)<z.e*(z.g*(z.A0n*z.F2n+z.A2n*z.F0n)) := by
    nlinarith only [hs',hr']
  by_contra hn'
  have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt hn') (le_of_lt he)
  linarith only [hclear,hbad]

theorem formal_cone_pos (he1 : 1<z.e) (hD2 : 0<z.D2n) (hB5 : 0<z.B5n) :
    0< -z.v0+z.d0*z.Zcone := by
  have he := hz.e; have hl := hz.l; have hf := hz.f; have hg := hz.g; have hm := hz.m
  have hd0 := hz.d0_pos; have hd := hz.d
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

theorem D0oldn_pos (hD0 : 0<z.D0n) : 0<z.D0oldn := by
  have hid := D0_formal_identity z
  have ht := hz.t; have hD3 := hz.D3n_pos
  have hproduct : 0≤z.t*z.D3n := by positivity
  linarith only [hid,hD0,hproduct]

theorem H50_actual_ge (he1 : 1<z.e) (hC4 : 0<z.C4n) : z.H50formal≤z.H50actual := by
  have hid := H50_actual_identity z
  have hg := hz.g; have ht := hz.t; have hD3 := hz.D3n_pos
  have he : 0<z.e-1 := sub_pos.mpr he1
  have hproduct : 0≤z.g*(z.e-1)*z.C4n*z.t*z.D3n := by positivity
  linarith only [hid,hproduct]

end Base

/-! ## The scalar gap at `a0 ≥ 0` -/

/-- Merge `a,n,t` into `a = a0+ε`. The scalar gap depends on `a,n,t` only through `a0`. -/
def lift (z : Parameters) (ε : ℝ) : Parameters := { z with a := z.a0+ε, n := 0, t := 0 }

theorem lift_positives {z : Parameters} (hz : Base z) {ε : ℝ} (hε : 0<ε) :
    Positives (lift z ε) := by
  have ha0 := hz.a0_nonneg
  refine ⟨?_,hz.b,hz.c,hz.d,hz.e,hz.f,hz.g,hz.h,hz.i,hz.j,hz.k,hz.l,hz.m,?_,?_,hz.p⟩
  · show 0<z.a0+ε; linarith
  · show (0:ℝ)≤0; exact le_rfl
  · show (0:ℝ)≤0; exact le_rfl

section lift
variable (z : Parameters)

theorem lift_C2n_cont : Continuous fun ε => (lift z ε).C2n := by
  dsimp [lift,a0,d0,K,P,T,S0,C2n]; fun_prop
theorem lift_C4n_cont : Continuous fun ε => (lift z ε).C4n := by
  dsimp [lift,a0,d0,K,P,T,S0,C4n]; fun_prop
theorem lift_D0oldn_cont : Continuous fun ε => (lift z ε).D0oldn := by
  dsimp [lift,a0,d0,K,VD,D0oldn]; fun_prop
theorem lift_H50_cont : Continuous fun ε => (lift z ε).H50formal := by
  dsimp [lift,a0,d0,K,P,L,VD,T,S0,C3n,C4n,D4n,D0oldn,Li,Lj,H50formal]; fun_prop

theorem lift_C2n_zero : (lift z 0).C2n = z.C2n := by
  dsimp [lift,a0,d0,K,P,T,S0,C2n]; ring
theorem lift_C4n_zero : (lift z 0).C4n = z.C4n := by
  dsimp [lift,a0,d0,K,P,T,S0,C4n]; ring
theorem lift_D0oldn_zero : (lift z 0).D0oldn = z.D0oldn := by
  dsimp [lift,a0,d0,K,VD,D0oldn]; ring
theorem lift_H50_zero : (lift z 0).H50formal = z.H50formal := by
  dsimp [lift,a0,d0,K,P,L,VD,T,S0,C3n,C4n,D4n,D0oldn,Li,Lj,H50formal]; ring

end lift

/-- The scalar gap with `a` allowed to vanish: `H50formal ≥ 0`. For `a0 > 0` this is
`h50_pos` at `lift z 0`; at `a0 = 0` it is the limit of `h50_pos` along `a0 = ε → 0+`. -/
theorem h50formal_nonneg {z : Parameters} (hz : Base z) (he : 1<z.e) (hq : 0<z.q)
    (hC2 : 0<z.C2n) (hD2 : 0<z.D2n) (hD0old : 0<z.D0oldn) (hC4 : 0<z.C4n)
    (hcone : 0< -z.v0+z.d0*z.Zcone) : 0≤z.H50formal := by
  by_contra hneg
  push Not at hneg
  have t1 := (lift_C2n_cont z).tendsto 0
  have t2 := (lift_C4n_cont z).tendsto 0
  have t3 := (lift_D0oldn_cont z).tendsto 0
  have t4 := (lift_H50_cont z).tendsto 0
  rw [lift_C2n_zero] at t1
  rw [lift_C4n_zero] at t2
  rw [lift_D0oldn_zero] at t3
  rw [lift_H50_zero] at t4
  have e1 := t1.eventually_const_lt hC2
  have e2 := t2.eventually_const_lt hC4
  have e3 := t3.eventually_const_lt hD0old
  have e4 := t4.eventually_lt_const hneg
  have hall := (Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (e1.and (e2.and (e3.and e4)))).and
    (eventually_mem_nhdsWithin : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε ∈ Set.Ioi 0)
  obtain ⟨ε, ⟨h1,h2,h3,h4⟩, hε⟩ := hall.exists
  have hpos := h50_pos (lift z ε) (lift_positives hz hε) he hq h1 hD2 h3 h2 hcone
  linarith

end Maths.SixSpeciesClassification.B01Pooled

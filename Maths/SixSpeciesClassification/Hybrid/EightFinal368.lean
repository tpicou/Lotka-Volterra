import Maths.SixSpeciesClassification.Hybrid.EightLaw368

/-! The positive-T branch with nonnegative contribution from face 44.
A mean over N excludes368 A. Strict positivity of X_N forces V_N < 0
and then the A bound forces l(p-s) > 1. If V_D ≤ 0, row 4 forces
t x_C > 1 and hence v_52 > 0. These imply a positive mean in row 0.
No resident feasibility assumption is used. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false

namespace Law368
variable {d : Data} {δ : ℝ} (r : Law368 d δ)
include r

theorem mean2N : d.XN - d.a * (d.J-d.wA) + d.b*d.wN +
    d.i * (d.T-d.wA) + d.k*d.VN ≤ 0 := by
  have h := r.z2
  have a := congrArg (fun z => (d.w6+d.w22)*z) r.a6
  have b := congrArg (fun z => d.w38*z) r.a38
  unfold Data.X Data.Y Data.V at h
  unfold Data.XA Data.VA at h
  unfold Data.wA
  linarith only [a,b,h]

theorem negativeVN (hv : 0 < d.V) (hx : 0 < d.X) (ha : d.XA < 0)
    (vc : 0 ≤ d.wC*d.vC) : d.VN < 0 ∧ 0 < d.k := by
  have j : d.J ≤ 0 := by
    linarith only [r.z0 vc,mul_nonneg r.u0 hx.le,mul_nonneg r.e0 hv.le]
  have t : d.wA ≤ d.T := by
    unfold Data.T
    linarith only [r.wB0,r.D0,mul_nonneg r.l0 vc]
  have xn : 0 < d.XN := by
    unfold Data.X at hx
    linarith only [hx,ha]
  have kv : d.k*d.VN < 0 := by
    linarith only [r.mean2N,xn,mul_nonneg r.b0 r.N0,
      mul_nonneg r.i0 (sub_nonneg.mpr t),mul_nonneg r.a0 (sub_nonneg.mpr (j.trans r.A0))]
  exact ⟨lt_of_not_ge (fun h => kv.not_ge (mul_nonneg r.k0 h)),
    r.k0.lt_of_ne (by intro z; rw [← z,zero_mul] at kv; exact lt_irrefl _ kv)⟩

theorem largeGap (ht : 0 < d.T) (hv : 0 < d.V) (hx : 0 < d.X) (ha : d.XA < 0)
    (av : d.VA ≤ (d.p-d.s)*d.wA) (vc : 0 ≤ d.wC*d.vC) :
    1 < d.l*(d.p-d.s) := by
  have t : d.wA ≤ d.T := by
    unfold Data.T
    linarith only [r.wB0,r.D0,mul_nonneg r.l0 vc]
  have l : 0 < d.l := by
    apply lt_of_mul_lt_mul_right _ hv.le
    rw [zero_mul]
    linarith only [ht,r.z3]
  have v : d.V < d.VA := by
    have h := (r.negativeVN hv hx ha vc).1
    unfold Data.V
    linarith only [h]
  by_contra! bad
  linarith only [mul_le_mul_of_nonneg_right bad r.A0,mul_le_mul_of_nonneg_left av r.l0,
    mul_lt_mul_of_pos_left v l,t,r.z3]

theorem nonposB (gap : 1 < d.l*(d.p-d.s)) : d.xB ≤ 0 := by
  by_contra! x
  have pos : 0 < d.p-d.s := by
    apply lt_of_mul_lt_mul_left _ r.l0
    rw [mul_zero]
    linarith only [gap]
  have v : 0 ≤ d.vB := by linarith only [pos,r.b5,r.h0,mul_nonneg r.n0 x.le]
  have l := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.a0 r.u0)) x
  linarith only [l,r.b2,r.b0,r.i0,
    mul_nonneg (add_nonneg r.k0 (mul_nonneg r.a0 r.e0)) v]

theorem negativeD (xd : d.XD < 0) :
    0 < d.w52 ∧ d.x52 < 0 ∧ d.v52 ≤ d.vP := by
  have z : d.w52*d.x52 < 0 := by
    unfold Data.XD at xd
    linarith only [xd,r.P0]
  have w : 0 < d.w52 := r.w520.lt_of_ne (by
    intro e
    rw [← e,zero_mul] at z
    exact lt_irrefl _ z)
  have x : d.x52 < 0 := lt_of_not_ge (fun h => z.not_ge (mul_nonneg r.w520 h))
  refine ⟨w,x,?_⟩
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.p0 r.m0))
  linarith only [r.pair,r.d5,x,mul_nonneg r.p0 r.t0,r.n0,
    mul_nonpos_of_nonneg_of_nonpos (add_nonneg r.n0 (mul_nonneg r.p0 r.t0)) x.le]

theorem j_nonneg (kv : 0 < d.k) (vd : 0 < d.VD) : 0 ≤ d.JD := by
  by_contra! neg
  have xd : d.XD < 0 := by
    linarith only [r.sum2,mul_pos kv vd,mul_nonpos_of_nonneg_of_nonpos r.a0 neg.le,
      mul_nonneg (add_nonneg r.b0 r.i0) r.D0]
  obtain ⟨_,_,order⟩ := r.negativeD xd
  have vp : 0 ≤ d.vP := by
    by_contra! bad
    unfold Data.VD at vd
    linarith only [vd,mul_nonpos_of_nonneg_of_nonpos r.P0 bad.le,
      mul_nonpos_of_nonneg_of_nonpos r.w520 (order.trans bad.le)]
  have wp : 0 < d.wP := by
    by_contra! bad
    unfold Data.wP at bad
    have w : d.w49 = 0 := by linarith only [r.w490,r.w480,bad]
    unfold Data.JD at neg
    rw [w,zero_mul] at neg
    linarith only [neg,r.w480,r.w520]
  have y : d.w48+d.w49*(-d.u-d.e*d.vP) < 0 := by
    unfold Data.JD at neg
    linarith only [neg,r.w520]
  have factor : 0 < d.b+d.i+1+d.k*d.vP := by
    linarith only [r.b0,r.i0,mul_nonneg r.k0 vp]
  linarith only [r.pair2,mul_pos factor wp,mul_nonpos_of_nonneg_of_nonpos r.a0 y.le]

theorem posC (gap : 1 < d.l*(d.p-d.s)) (cx : 0 < d.xC) : d.b+d.i < d.a := by
  have lv : 1 < d.l*d.vC := by
    by_contra! bad
    have v : d.p-d.s ≤ d.vC := by
      linarith only [r.c5,r.h0,mul_nonneg r.n0 cx.le,mul_le_mul_of_nonneg_left bad r.s0]
    exact gap.not_ge ((mul_le_mul_of_nonneg_left v r.l0).trans bad)
  have v : 0 ≤ d.vC := by
    by_contra! bad
    linarith only [lv,mul_nonpos_of_nonneg_of_nonpos r.l0 bad.le]
  linarith only [r.c2,cx,mul_nonneg r.k0 v,mul_le_mul_of_nonneg_left lv.le r.i0]

theorem pair_masses (v : 0 < d.v52) (vd : d.VD ≤ 0) :
    d.w49*d.vP ≤ 0 ∧ 0 ≤ d.w52*d.x52 := by
  unfold Data.VD at vd
  constructor
  · rcases le_total d.vP 0 with z | z
    · exact mul_nonpos_of_nonneg_of_nonpos r.w490 z
    unfold Data.wP at vd
    linarith only [vd,mul_nonneg r.w520 v.le,mul_nonneg r.w480 z]
  rcases le_total 0 d.x52 with x | x
  · exact mul_nonneg r.w520 x
  have vp : 0 < d.vP := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg zero_le_one (mul_nonneg r.p0 r.m0))
    rw [mul_zero]
    have scale := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.p0 r.m0)) v
    linarith only [r.pair,r.d5,scale,r.n0,mul_nonneg r.p0 r.t0,
      mul_nonpos_of_nonneg_of_nonpos (add_nonneg r.n0 (mul_nonneg r.p0 r.t0)) x]
  have z : d.w52 = 0 := by
    rcases r.w520.eq_or_lt with z | b
    · exact z.symm
    linarith only [vd,mul_nonneg r.P0 vp.le,mul_pos b v]
  rw [z,zero_mul]

theorem outside4 (ah : 0 < d.HA) (hv : 0 < d.V) (vd : d.VD ≤ 0) :
    d.wC < d.t * (d.XA + d.wB*d.xB + d.wC*d.xC) := by
  have h := r.z4
  unfold Data.H Data.HD Data.X Data.XN at h
  linarith only [h,ah,r.wB0,mul_nonneg r.m0 (sub_nonneg.mpr (vd.trans hv.le))]

theorem jc_bound (xb : d.xB ≤ 0) (cx : 0 < d.xC) (ca : d.xC ≤ d.a)
    (pos : 0 < d.wB*d.xB + d.wC*d.xC) :
    0 < d.wC + d.wB*(-d.u*d.xB-d.e*d.vB) := by
  apply lt_of_mul_lt_mul_left _ (cx.le.trans ca)
  have y : d.xB ≤ d.a*(-d.u*d.xB-d.e*d.vB) := by
    rcases le_total 0 d.vB with v | v
    · linarith only [r.b2,r.i0,r.b0,mul_nonneg r.k0 v]
    have z : 0 ≤ -d.u*d.xB-d.e*d.vB := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos r.u0 xb,
        mul_nonpos_of_nonneg_of_nonpos r.e0 v]
    exact xb.trans (mul_nonneg r.a0 z)
  linarith only [pos,mul_le_mul_of_nonneg_left y r.wB0,mul_le_mul_of_nonneg_left ca r.wC0]

theorem d52_pos (gap : 1 < d.l*(d.p-d.s)) (cx : 0 < d.xC) (tx : 1 < d.t*d.xC) :
    0 < d.v52 ∧ d.xC ≤ d.a := by
  have lv : 1 < d.l*d.vC := by
    by_contra! bad
    have h : d.p-d.s ≤ d.vC := by
      linarith only [r.c5,r.h0,mul_nonneg r.n0 cx.le,mul_le_mul_of_nonneg_left bad r.s0]
    exact gap.not_ge ((mul_le_mul_of_nonneg_left h r.l0).trans bad)
  have v : 0 ≤ d.vC := by
    by_contra! bad
    linarith only [lv,mul_nonpos_of_nonneg_of_nonpos r.l0 bad.le]
  have order : d.xC ≤ d.a-d.b-d.i := by
    linarith only [r.c2,mul_nonneg r.k0 v,mul_le_mul_of_nonneg_left lv.le r.i0]
  have ps : 0 < d.p-d.s := by
    apply lt_of_mul_lt_mul_left _ r.l0
    rw [mul_zero]
    linarith only [gap]
  refine ⟨?_,by linarith only [order,r.i0,r.b0]⟩
  by_contra! bad
  have x : d.xC ≤ d.x52 := by
    linarith only [r.d2,order,mul_nonpos_of_nonneg_of_nonpos r.k0 bad]
  have t : 1 < d.t*d.x52 := tx.trans_le (mul_le_mul_of_nonneg_left x r.t0)
  have p := mul_le_mul_of_nonneg_left t.le r.p0
  linarith only [r.d5,ps,p,r.h0,mul_nonneg r.n0 (cx.le.trans x),
    mul_nonpos_of_nonneg_of_nonpos (add_nonneg zero_le_one (mul_nonneg r.p0 r.m0)) bad]

end Law368

theorem final_cases368 {d : Data} {δ : ℝ} (r : Law368 d δ) (ht : 0 < d.T) (hv : 0 < d.V)
    (hx : 0 < d.X) (ha : d.XA < 0) (av : d.VA ≤ (d.p-d.s)*d.wA)
    (ah : 0 < d.HA) (vc : 0 ≤ d.wC*d.vC) : False := by
  have gap := r.largeGap ht hv hx ha av vc
  have xb := r.nonposB gap
  obtain ⟨vn,k⟩ := r.negativeVN hv hx ha vc
  have wa : 0 < d.wA := by
    by_contra! bad
    have z : d.w6+d.w22 = 0 := by
      unfold Data.wA at bad
      linarith only [bad,r.w60,r.w220,r.w380]
    have q : d.w38 = 0 := by
      unfold Data.wA at bad
      linarith only [bad,r.w380,z]
    unfold Data.HA at ah
    have y : d.w22 = 0 := by linarith only [z,r.w60,r.w220]
    rw [q,y,zero_mul] at ah
    linarith only [ah,z,y]
  have vd : d.VD ≤ 0 := by
    by_contra! bad
    have b : d.wB*d.vB ≤ 0 := by
      unfold Data.VN at vn
      linarith only [vn,vc,bad]
    have j : 0 < d.J := by
      unfold Data.J
      linarith only [wa,r.wC0,r.j_nonneg k bad,
        mul_nonpos_of_nonneg_of_nonpos r.e0 b,
        mul_nonpos_of_nonneg_of_nonpos r.u0 (mul_nonpos_of_nonneg_of_nonpos r.wB0 xb)]
    linarith only [r.z0 vc,j,mul_nonneg r.u0 hx.le,mul_nonneg r.e0 hv.le]
  have h4 := r.outside4 ah hv vd
  have pos : 0 < d.XA + d.wB*d.xB + d.wC*d.xC := by
    apply lt_of_mul_lt_mul_left _ r.t0
    rw [mul_zero]
    exact r.wC0.trans_lt h4
  have tx : 1 < d.t*d.xC := by
    apply lt_of_mul_lt_mul_left _ r.wC0
    linarith only [h4,mul_nonpos_of_nonneg_of_nonpos r.t0 ha.le,
      mul_nonpos_of_nonneg_of_nonpos r.t0 (mul_nonpos_of_nonneg_of_nonpos r.wB0 xb)]
  have cx : 0 < d.xC := by
    apply lt_of_mul_lt_mul_left _ r.t0
    rw [mul_zero]
    exact zero_lt_one.trans tx
  obtain ⟨v,ca⟩ := r.d52_pos gap cx tx
  obtain ⟨vp,xd⟩ := r.pair_masses v vd
  have j := r.jc_bound xb cx ca (by linarith only [pos,ha])
  have uw : d.w49 ≤ d.X := by
    unfold Data.X Data.XN Data.XD Data.wP
    linarith only [pos,r.w480,xd]
  have h := r.z0 vc
  unfold Data.J Data.JD at h
  linarith only [j,h,r.A0,r.w480,r.w520,mul_le_mul_of_nonneg_left uw r.u0,
    mul_nonpos_of_nonneg_of_nonpos r.e0 vp,mul_nonneg r.e0 hv.le]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Law368.mean2N, ``Law368.negativeVN, ``Law368.largeGap, ``Law368.nonposB, ``Law368.negativeD, ``Law368.j_nonneg, ``Law368.posC, ``Law368.pair_masses, ``Law368.outside4, ``Law368.jc_bound, ``Law368.d52_pos, ``final_cases368] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight

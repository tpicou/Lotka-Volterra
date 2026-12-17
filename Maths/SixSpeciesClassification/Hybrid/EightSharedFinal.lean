import Maths.SixSpeciesClassification.Hybrid.EightSharedSign

/-! The positive mean deficit of species 5 comes from the three masks
containing species 1. The species-4 inequality then forces mass on mask
44, where feasibility bounds the deficit of species 3. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightShared
noncomputable section
set_option maxHeartbeats 6000000

namespace Law
variable {d : Data} (r : Law d)
include r

theorem mean2N : d.XN - d.a * (d.J-d.wA) + d.b*d.wN + d.i*(d.T-d.wA) + d.k*d.VN ≤ 0 := by
  have h := r.z2
  have a := congrArg (fun z => (d.w6+d.w22)*z) r.a6
  have b := congrArg (fun z => d.w38*z) r.a38
  unfold Data.X Data.Y Data.V at h
  unfold Data.XA Data.VA at h
  unfold Data.wA at h ⊢
  linarith only [a,b,h]

theorem negativeVN (hx : 0 < d.X) (ha : d.XA < 0) (j : d.J ≤ 0) :
    d.VN < 0 ∧ 0 < d.k := by
  have xn : 0 < d.XN := by
    unfold Data.X at hx
    linarith only [hx,ha]
  have kv : d.k*d.VN < 0 := by
    linarith only [r.mean2N,xn,mul_nonneg r.i0 (sub_nonneg.mpr r.deficit.2),
      mul_nonneg r.b0 r.N0,mul_nonneg r.a0 (sub_nonneg.mpr (j.trans r.A0))]
  exact ⟨lt_of_not_ge (fun h => kv.not_ge (mul_nonneg r.k0 h)),
    r.k0.lt_of_ne (by intro z; rw [← z,zero_mul] at kv; exact lt_irrefl _ kv)⟩

theorem a_bounds (hv : 0 < d.V) (ha : d.XA < 0) (vn : d.VN < 0) :
    0 < d.HA ∧ d.VA ≤ (d.p-d.s)*d.wA ∧ d.s < d.p ∧ 0 < d.wA := by
  have va : 0 < d.VA := by unfold Data.V at hv; linarith only [hv,vn]
  have h : d.VA + d.s*d.wA ≤ d.p*d.HA := by
    linarith only [r.sum5,mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg r.n0 (mul_nonneg r.h0 r.f0)) ha.le]
  have hh := pos_of_mul_pos_right
    ((add_pos_of_pos_of_nonneg va (mul_nonneg r.s0 r.A0)).trans_le h) r.p0
  have bound : d.HA ≤ d.wA := by
    unfold Data.HA Data.wA
    linarith only [r.h22]
  have av : d.VA ≤ (d.p-d.s)*d.wA := by
    linarith only [h, mul_le_mul_of_nonneg_left bound r.p0]
  exact ⟨hh, av, sub_pos.mp (pos_of_mul_pos_left (va.trans_le av) r.A0), hh.trans_le bound⟩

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
  have y : d.w48+d.w49*(-d.u-d.e*d.vP-d.d) < 0 := by
    unfold Data.JD at neg
    linarith only [neg,r.w520]
  have factor : 0 < d.b+d.i+1+d.k*d.vP := by
    linarith only [r.b0,r.i0,mul_nonneg r.k0 vp]
  linarith only [r.pair2,mul_pos factor wp,mul_nonpos_of_nonneg_of_nonpos r.a0 y.le]

theorem boundD (hv : 0 < d.V) (hx : 0 < d.X) (vn : d.VN < 0)
    (k : 0 < d.k) (wa : 0 < d.wA) (xb : d.xB ≤ 0) : d.VD ≤ 0 := by
  by_contra! bad
  have tc : 0 ≤ d.wC*d.TC := le_of_not_gt (fun h => bad.not_ge (r.c_negative h).2.2)
  have eb : d.e*(d.wB*d.vB) ≤ 0 := by
    rcases r.ge with g | ⟨_,e⟩
    · have l := pos_of_mul_pos_left (r.deficit.1.trans_le (r.third r.deficit.1)) hv.le
      have vc : 0 ≤ d.wC*d.vC := by
        apply nonneg_of_mul_nonneg_right _ l
        unfold Data.TC at tc
        rw [g,zero_add] at tc
        linarith only [tc]
      have b : d.wB*d.vB ≤ 0 := by
        unfold Data.VN at vn
        linarith only [vn,vc,bad]
      exact mul_nonpos_of_nonneg_of_nonpos r.e0 b
    · simp only [e,zero_mul,le_refl]
  have tw : d.wB ≤ d.T := by
    unfold Data.T
    linarith only [wa,r.D0,tc]
  have j : 0 < d.J + d.d*d.T := by
    unfold Data.J
    linarith only [wa,r.wC0,r.j_nonneg k bad,mul_le_mul_of_nonneg_left tw r.d0,
      eb,
      mul_nonpos_of_nonneg_of_nonpos r.u0 (mul_nonpos_of_nonneg_of_nonpos r.wB0 xb)]
  linarith only [r.z0,j,mul_nonneg r.u0 hx.le,mul_nonneg r.e0 hv.le]

theorem forceC (hv : 0 < d.V) (hy : d.Y < 0) (ha : d.XA < 0) (ah : 0 < d.HA)
    (vd : d.VD ≤ 0) (xb : d.xB ≤ 0) : 0 < d.wC*d.xC := by
  by_contra! bad
  have h := r.z4
  unfold Data.H Data.HD Data.X Data.XN at h
  linarith only [h,ah,r.wB0,r.wC0,mul_nonneg r.m0 (sub_nonneg.mpr (vd.trans hv.le)),
    mul_nonneg r.q0 (sub_nonneg.mpr (hy.le.trans r.D0)),
    mul_nonpos_of_nonneg_of_nonpos r.t0 ha.le,
    mul_nonpos_of_nonneg_of_nonpos r.t0 (mul_nonpos_of_nonneg_of_nonpos r.wB0 xb),
    mul_nonpos_of_nonneg_of_nonpos r.t0 bad]

theorem upper (cx : 0 < d.wC*d.xC) :
    d.wA ≤ d.T ∧ d.l*(d.p-d.s) ≤ 1 := by
  have x := pos_of_mul_pos_right cx r.wC0
  have c := pos_of_mul_pos_left cx x.le
  have tc : d.TC ≤ 1 := le_of_mul_le_mul_left (r.h44.trans_eq (mul_one d.wC).symm) c
  have v : d.p-d.s ≤ d.vC := by
    linarith only [r.c5,r.h0,mul_nonneg r.n0 x.le,mul_le_mul_of_nonneg_left tc r.s0]
  refine ⟨r.deficit.2, ?_⟩
  unfold Data.TC at tc
  linarith only [tc, r.g0, mul_le_mul_of_nonneg_left v r.l0]

end Law

theorem excludes {d : Data} (r : Law d) : False := by
  obtain ⟨ht,hv,hx,hj,hy,ha⟩ := r.means
  obtain ⟨vn,k⟩ := r.negativeVN hx ha hj
  obtain ⟨ah,av,ps,wa⟩ := r.a_bounds hv ha vn
  have xb : d.xB ≤ 0 := le_of_not_gt (fun x => ps.not_ge (r.b_imp x).2.le)
  have vd := r.boundD hv hx vn k wa xb
  have cx := r.forceC hv hy ha ah vd xb
  obtain ⟨wt,cap⟩ := r.upper cx
  have growth := r.third ht
  have l := pos_of_mul_pos_left (ht.trans_le growth) hv.le
  have v : d.V < d.VA := by unfold Data.V; linarith only [vn]
  linarith only [mul_le_mul_of_nonneg_right cap r.A0,mul_le_mul_of_nonneg_left av r.l0,
    mul_lt_mul_of_pos_left v l,wt,growth]

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.mean2N, ``Law.negativeVN, ``Law.a_bounds, ``Law.negativeD,
      ``Law.j_nonneg, ``Law.boundD, ``Law.forceC, ``Law.upper, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.EightShared

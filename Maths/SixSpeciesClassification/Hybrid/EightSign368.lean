import Maths.SixSpeciesClassification.Hybrid.EightLaw368

/-! A negative contribution from mask 44 forces a positive third mean
deviation. Outside A, the row 1 inequality has to be compensated. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight
noncomputable section
set_option maxHeartbeats 6000000
namespace Law368
variable {d : Data} {δ : ℝ} (r : Law368 d δ)
include r

theorem b_imp (h : 0 < d.xB) : d.vB < 0 ∧ d.p < d.s := by
  have H : d.vB < 0 := by
    by_contra! h'
    have h1 := mul_nonneg (add_nonneg r.k0 (mul_nonneg r.a0 r.e0)) h'
    have h2 := mul_pos (show 0 < 1 + d.a*d.u by linarith [mul_nonneg r.a0 r.u0]) h
    linarith [r.b2,r.b0,r.i0]
  exact ⟨H,by linarith [r.b5,r.h0,mul_nonneg r.n0 h.le]⟩

theorem c_neg (hc : d.wC*d.vC < 0) :
    d.xC < 0 ∧ d.a < d.b ∧ d.v52 < 0 ∧ d.wP*d.vP ≤ 0 := by
  have vc : d.vC < 0 := by
    by_contra! h
    exact (not_le.mpr hc) (mul_nonneg r.wC0 h)
  have c : d.n*d.xC + d.h + d.p < 0 := by
    rw [← r.c5]
    exact mul_neg_of_pos_of_neg (by linarith [mul_nonneg r.s0 r.l0]) vc
  have xc : d.xC < 0 := by
    by_contra! h
    linarith [mul_nonneg r.n0 h,r.h0,r.p0]
  have ab : d.a < d.b := by
    linarith [r.c2,mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg r.k0 (mul_nonneg r.i0 r.l0)) vc.le]
  have v : d.v52 < 0 := by
    by_contra! h
    have le : d.x52 ≤ d.xC := by
      linarith [r.c2,r.d2,r.i0,mul_nonneg r.k0 h,mul_nonpos_of_nonneg_of_nonpos
        (add_nonneg r.k0 (mul_nonneg r.i0 r.l0)) vc.le]
    have d5 := r.d5
    linarith [mul_le_mul_of_nonneg_left le r.n0, r.p0, r.s0,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.p0 r.t0) (le.trans xc.le),
      mul_nonneg (mul_nonneg r.p0 r.m0) h]
  refine ⟨xc,ab,v,?_⟩
  by_contra! hp
  have wp : 0 < d.wP := by
    by_contra! h
    rw [le_antisymm h r.P0, zero_mul] at hp
    exact lt_irrefl 0 hp
  have vp : 0 < d.vP := by
    by_contra! h
    exact (not_le.mpr hp) (mul_nonpos_of_nonneg_of_nonpos wp.le h)
  have hh : d.w48+d.w49*(-d.u-d.e*d.vP) ≤ d.wP := by
    unfold Data.wP
    linarith [mul_nonpos_of_nonneg_of_nonpos r.w490
      (show -d.u-d.e*d.vP ≤ 0 by linarith [r.u0,mul_nonneg r.e0 vp.le]), r.w490]
  linarith [r.pair2,mul_le_mul_of_nonneg_left hh r.a0,
    mul_lt_mul_of_pos_right (show d.a < d.b+d.i+1+d.k*d.vP by
      linarith [r.i0,mul_nonneg r.k0 vp.le]) wp]

theorem c_forces (hc : d.wC*d.vC < 0) : 0 < d.T ∧ d.VD ≤ 0 ∧ d.wC*d.xC ≤ 0 := by
  obtain ⟨xc,_,v52,vp⟩ := r.c_neg hc
  have vd : d.VD ≤ 0 := add_nonpos vp (mul_nonpos_of_nonneg_of_nonpos r.w520 v52.le)
  have nx : 0 ≤ d.XN := by
    by_contra! h
    have w : 0 < d.wC := by
      by_contra! h'
      rw [le_antisymm h' r.wC0, zero_mul] at hc
      exact lt_irrefl 0 hc
    have wn : 0 < d.wN := by unfold Data.wN; linarith [r.wB0,r.D0]
    linarith [r.outside,mul_nonpos_of_nonneg_of_nonpos r.f0 h.le]
  have xb : d.n*d.xB ≤ d.s := by
    rcases le_or_gt d.xB 0 with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos r.n0 h) r.s0
    · linarith [(r.b_imp h).1,r.b5,r.h0,r.p0]
  have xd : d.n*d.XD ≤ d.s*d.wD := by
    rcases le_or_gt d.XD 0 with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos r.n0 h) (mul_nonneg r.s0 r.D0)
    · have ident : (1+d.p*d.m)*d.VD =
          (d.n+d.p*d.t)*d.XD+(d.h-d.s)*d.wD := by
        unfold Data.VD Data.XD Data.wD
        linarith [congrArg (fun z => d.wP*z) r.pair,congrArg (fun z => d.w52*z) r.d5]
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.p0 r.m0) vd,
        mul_nonneg (mul_nonneg r.p0 r.t0) h.le, mul_nonneg r.h0 r.D0]
  refine ⟨?_,vd,mul_nonpos_of_nonneg_of_nonpos r.wC0 xc.le⟩
  by_contra! ht
  have st := mul_nonpos_of_nonneg_of_nonpos r.s0 ht
  have mn := mul_nonneg r.n0 nx
  unfold Data.T at st
  unfold Data.XN at mn
  linarith [mul_le_mul_of_nonneg_left xb r.wB0,congrArg (fun z => d.wC*z) r.c5,
    mul_nonneg r.wC0 r.h0,mul_nonneg r.wC0 r.p0,mul_nonneg r.s0 r.A0]

theorem nonnegC_T (hc : 0 ≤ d.wC*d.vC) : 0 < d.T := by
  by_contra! h
  unfold Data.T at h
  have H := mul_nonneg r.l0 hc
  have aw : d.wA = 0 := by linarith [r.A0,r.D0,r.wB0]
  have bw : d.wB = 0 := by linarith [r.A0,r.D0,r.wB0]
  have dw : d.wD = 0 := by linarith [r.A0,r.D0,r.wB0]
  have mass := r.mass
  unfold Data.wN at mass
  have cw : d.wC = 1 := by linarith
  unfold Data.wA at aw
  unfold Data.wD Data.wP at dw
  have w6 : d.w6 = 0 := by linarith [r.w60,r.w220,r.w380]
  have w22 : d.w22 = 0 := by linarith [r.w60,r.w220,r.w380]
  have w38 : d.w38 = 0 := by linarith [r.w60,r.w220,r.w380]
  have w48 : d.w48 = 0 := by linarith [r.w480,r.w490,r.w520]
  have w49 : d.w49 = 0 := by linarith [r.w480,r.w490,r.w520]
  have w52 : d.w52 = 0 := by linarith [r.w480,r.w490,r.w520]
  have z0 := r.z0 hc
  have z1 := r.z1
  simp [Data.J,Data.JD,Data.wA,Data.X,Data.XA,Data.XN,Data.XD,Data.wP,Data.V,Data.VA,
    Data.VN,Data.VD,Data.wD,Data.Y,Data.wN,bw,cw,w6,w22,w38,w48,w49,w52] at z0 z1 hc
  have xc : 0 ≤ d.xC := by
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos r.f0 h'.le]
  linarith [mul_nonneg r.u0 xc,mul_nonneg r.e0 hc]

theorem means (ht : 0 < d.T) : 0 < d.V ∧ 0 < d.X ∧ d.XA < 0 := by
  have hv : 0 < d.V := by
    by_contra! h
    linarith [r.z3, mul_nonpos_of_nonneg_of_nonpos r.l0 h]
  have hx : 0 < d.X := by
    by_contra! h
    have hY : d.Y ≤ 0 := by linarith [r.z1,mul_nonpos_of_nonneg_of_nonpos r.f0 h]
    have hH : d.H ≤ 0 := by linarith [r.z4,mul_nonpos_of_nonneg_of_nonpos r.t0 h,mul_nonneg r.m0 hv.le]
    linarith [r.z5,mul_nonpos_of_nonneg_of_nonpos r.h0 hY,mul_nonpos_of_nonneg_of_nonpos r.n0 h,
      mul_nonneg r.s0 ht.le,mul_nonpos_of_nonneg_of_nonpos r.p0 hH]
  refine ⟨hv,hx,?_⟩
  by_contra! h
  have hy : 0 ≤ d.Y := add_nonneg (mul_nonneg r.f0 h) r.N0
  linarith only [r.combined ht,hx,mul_nonneg r.a0
      (add_nonneg (mul_nonneg r.u0 hx.le) (mul_nonneg r.e0 hv.le)),mul_nonneg r.b0 hy,
    mul_nonneg r.i0 ht.le,mul_nonneg r.k0 hv.le]

theorem rule_out_negC (hc : d.wC*d.vC < 0) (ha : d.XA < 0) (hv : 0 < d.V)
    (ah : 0 < d.HA) (av : d.VA ≤ (d.p-d.s)*d.wA) : False := by
  obtain ⟨_,vd,xc⟩ := r.c_forces hc
  have z := r.z4
  unfold Data.H Data.HD Data.X Data.XN at z
  have xb : 0 < d.xB := by
    by_contra! h
    linarith [r.wB0,r.wC0,mul_nonpos_of_nonneg_of_nonpos r.t0 ha.le,
      mul_nonpos_of_nonneg_of_nonpos r.t0 xc,mul_nonneg r.m0 hv.le,
      mul_nonpos_of_nonneg_of_nonpos r.m0 vd,
      mul_nonpos_of_nonneg_of_nonpos r.t0 (mul_nonpos_of_nonneg_of_nonpos r.wB0 h)]
  obtain ⟨vb,ps⟩ := r.b_imp xb
  unfold Data.V Data.VN at hv
  linarith [mul_nonpos_of_nonneg_of_nonpos r.wB0 vb.le,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ps.le) r.A0]
end Law368

open Lean Elab Command in
run_cmd do
  for decl in #[``Law368.b_imp, ``Law368.c_neg, ``Law368.c_forces, ``Law368.nonnegC_T, ``Law368.means, ``Law368.rule_out_negC] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight

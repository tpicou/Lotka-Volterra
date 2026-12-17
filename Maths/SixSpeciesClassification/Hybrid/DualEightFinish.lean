import Maths.SixSpeciesClassification.Hybrid.DualEightSigns

/-! The two rows with nonzero input from species 4.
Splitting A into L and 38 gives a contradiction from HA ≤ 0
without solving the individual resident systems on L.
The final bound JD ≥ 0 uses only the aggregates D and P. -/
namespace Maths.SixSpeciesClassification.Hybrid.DualEight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {q : Data p}

theorem Law.wa_pos (r : Law q) : 0 < q.wA := by
  rcases r.wAn.eq_or_lt with z|pos
  · exact False.elim (r.xa_neg.ne (r.emptyA z.symm).1)
  · exact pos

theorem Law.ha_pos (r : Law q) : 0 < q.HA := by
  by_contra hn
  have ha : q.HA ≤ 0 := le_of_not_gt hn
  have va : q.VA ≤ 0 := by
    linarith only [r.a5,mul_nonpos_of_nonneg_of_nonpos p.nA_nonneg r.xa_neg.le,
      mul_nonneg p.s0 r.wAn,mul_nonpos_of_nonneg_of_nonpos p.p0 ha]
  unfold Data.VA at va
  unfold Data.HA at ha
  have hl : q.HL ≤ 0 := by linarith only [ha,r.w38n]
  have wl : 0 < q.wL := by
    rcases r.wLn.eq_or_lt with z | pos
    · have u := r.wa_pos
      unfold Data.wA at u
      unfold Data.wL at z
      have e : q.w22 = 0 := by linarith only [r.w6n,r.w22n,z]
      unfold Data.HL at ha
      rw [e,mul_zero] at ha
      unfold Data.wL at u
      linarith only [z,e,u,ha]
    · exact pos
  have xl : 0 < q.XL := by
    have good : 0 < p.nA*q.XL := by
      linarith only [r.l5,mul_nonpos_of_nonneg_of_nonpos p.p0 hl,wl,mul_nonneg p.s0 wl.le]
    exact pos_of_mul_pos_right good p.nA_nonneg
  have coeff : 0 < p.a-p.b*p.r-p.i-p.k := by
    have good : 0 < (p.a-p.b*p.r-p.i-p.k)*q.wL := by
      linarith only [r.l2,mul_pos p.c_pos xl,mul_nonpos_of_nonneg_of_nonpos p.L0 hl]
    exact pos_of_mul_pos_left good wl.le
  have vm : q.VM ≤ 0 := by linarith only [va,wl]
  have e : 0 ≤ p.a-p.b*p.r-p.i+p.L := by linarith only [coeff,p.k0,p.L0]
  have xm : 0 ≤ q.XM := by
    apply nonneg_of_mul_nonneg_right _ p.c_pos
    rw [r.m2]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos p.k0 vm).trans
      (mul_nonneg e r.w38n))
  exact r.xa_neg.not_ge (add_nonneg xl.le xm)

theorem Law.vd_pos (r : Law q) : 0 < q.VD := by
  have h := r.h_nonpos
  unfold Data.H Data.HN at h
  have m : 0 < p.m*q.VD := by linarith only [h,r.ha_pos,r.wBn,r.wCn]
  exact pos_of_mul_pos_right m p.m0

theorem Law.vc_nonneg (r : Law q) : 0 ≤ q.VC :=
  le_of_not_gt (fun h => r.vd_pos.not_ge (r.c_negative h).2)

theorem Law.vn_neg (r : Law q) : q.VN < 0 := by
  have xn : 0 < q.XN := by
    have x := r.x_pos
    unfold Data.X at x
    linarith only [x,r.xa_neg]
  have j : q.J-q.wA ≤ 0 := sub_nonpos.mpr (r.j_nonpos.trans r.wAn)
  have hn : q.HN ≤ 0 := by
    have h := r.h_nonpos
    unfold Data.H at h
    linarith only [r.ha_pos,h]
  by_contra nv
  have vn : 0 ≤ q.VN := le_of_not_gt nv
  linarith only [r.n2,xn,mul_nonpos_of_nonneg_of_nonpos p.a0 j,
    mul_nonneg p.b0 r.wNn,mul_nonneg p.i0 r.tn_nonneg,
    mul_nonpos_of_nonneg_of_nonpos p.L0 hn,mul_nonneg p.k0 vn]

theorem Law.vb_neg (r : Law q) : q.VB < 0 := by
  have vn := r.vn_neg
  unfold Data.VN at vn
  linarith only [vn,r.vc_nonneg,r.vd_pos]

theorem Law.p_gt_s (r : Law q) : p.s < p.p := by
  have v := r.v_pos
  unfold Data.V at v
  have va : 0 < q.VA := by linarith only [v,r.vn_neg]
  have good : 0 < (p.p-p.s)*q.wA := by
    linarith only [va,r.a5,mul_nonpos_of_nonneg_of_nonpos p.nA_nonneg r.xa_neg.le,
      mul_le_mul_of_nonneg_left r.mask4_A p.p0]
  exact sub_pos.mp (pos_of_mul_pos_left good r.wAn)

theorem Law.xb_neg (r : Law q) : q.XB < 0 := by
  have e : 0 ≤ p.h+p.p-p.s := by linarith only [p.h0,r.p_gt_s]
  by_contra hn
  have x : 0 ≤ q.XB := le_of_not_gt hn
  linarith only [r.vb_neg,r.b5,mul_nonneg p.n0 x,mul_nonneg e r.wBn]

theorem Law.jd_nonneg (r : Law q) : 0 ≤ q.JD := by
  by_contra hn
  have jd : q.JD < 0 := lt_of_not_ge hn
  have jp : q.JP < 0 := by
    unfold Data.JD at jd
    linarith only [jd,r.w52n]
  have wp : 0 < q.wP := by
    rcases r.wPn.eq_or_lt with z|pos
    · exact False.elim (jp.ne (r.emptyP z.symm))
    · exact pos
  have xd : q.XD ≤ 0 := by
    linarith only [r.d2,mul_nonpos_of_nonneg_of_nonpos p.a0 jd.le,
      mul_nonneg (add_nonneg p.b0 p.i0) r.wDn,
      mul_nonneg (add_nonneg p.k0 (mul_nonneg p.L0 p.m0)) r.vd_pos.le]
  have hs : 0 < p.h-p.s := by
    apply pos_of_mul_pos_left _ r.wDn
    linarith only [r.d5,r.vd_pos,mul_nonneg (mul_nonneg p.p0 p.m0) r.vd_pos.le,
      mul_nonpos_of_nonneg_of_nonpos p.n0 xd]
  have vp : 0 ≤ q.VP := by
    apply nonneg_of_mul_nonneg_right _
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.p0 p.m0))
    rw [r.p5]
    exact mul_nonneg (by linarith only [p.n0,hs]) wp.le
  linarith only [r.p2,mul_nonpos_of_nonneg_of_nonpos p.a0 jp.le,
    mul_nonneg (add_nonneg p.b0 p.i0) wp.le,wp,
    mul_nonneg (add_nonneg p.k0 (mul_nonneg p.L0 p.m0)) vp]

/-- Exclusion of a saturated mixture satisfying the aggregate law. -/
theorem excludes {p : Params} {q : Data p} (r : Law q) : False := by
  have t : 0 ≤ q.T-q.wB := by
    unfold Data.T Data.TN
    linarith only [r.wAn,r.wDn,mul_nonneg p.l0 r.vc_nonneg]
  have j : 0 < q.J+p.d*q.T := by
    unfold Data.J
    linarith only [r.wa_pos,r.b0,r.wCn,r.jd_nonneg,mul_nonneg p.R0 r.wBn,
      mul_nonpos_of_nonneg_of_nonpos p.u0 r.xb_neg.le,
      mul_nonpos_of_nonneg_of_nonpos p.e0 r.vb_neg.le,mul_nonneg p.d0 t]
  linarith only [j,r.g0,mul_nonneg p.u0 r.x_pos.le,
    mul_nonpos_of_nonneg_of_nonpos p.R0 r.h_nonpos,mul_nonneg p.e0 r.v_pos.le]

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.wa_pos, ``Law.ha_pos, ``Law.vd_pos, ``Law.vc_nonneg, ``Law.vn_neg, ``Law.vb_neg, ``Law.p_gt_s, ``Law.xb_neg, ``Law.jd_nonneg, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.DualEight

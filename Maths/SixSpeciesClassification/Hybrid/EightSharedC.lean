import Maths.SixSpeciesClassification.Hybrid.EightSharedLaw

/-! The only potential
negative contribution to the mean deficit of species 3 is from mask 44. In that case
feasibility on masks 37 and 52 bounds both terminal contributions. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightShared
noncomputable section
set_option maxHeartbeats 6000000
namespace Law
variable {d : Data} (r : Law d)
include r

theorem b_imp (h : 0 < d.xB) : d.vB < 0 ∧ d.p < d.s := by
  have v : d.vB < 0 := by
    by_contra! hv
    have h1 := mul_nonneg (add_nonneg r.k0 (mul_nonneg r.a0 r.e0)) hv
    have h2 := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.a0 r.u0)) h
    linarith only [r.b2, r.b0, r.i0, mul_nonneg r.a0 r.d0, h1, h2]
  exact ⟨v, by linarith only [v, r.b5, r.h0, mul_nonneg r.n0 h.le]⟩

theorem c_negative (hc : d.wC*d.TC < 0) :
    d.wC*d.vC < 0 ∧ d.wB*d.vB ≤ 0 ∧ d.VD ≤ 0 := by
  have tc : d.TC < 0 := lt_of_not_ge (fun h => hc.not_ge (mul_nonneg r.wC0 h))
  have vc : d.vC < 0 := by
    by_contra! h
    exact tc.not_ge (add_nonneg r.g0 (mul_nonneg r.l0 h))
  have wc : 0 < d.wC := by
    refine r.wC0.lt_of_ne ?_
    intro z
    rw [← z, zero_mul] at hc
    exact (lt_irrefl _) hc
  have c : d.n*d.xC + d.h + d.p < 0 := by
    rw [← r.c5]
    linarith only [vc, mul_nonpos_of_nonneg_of_nonpos r.s0 tc.le]
  have xc : d.xC < 0 := by
    by_contra! h
    linarith only [c, mul_nonneg r.n0 h, r.h0, r.p0]
  have lower : d.a-d.b ≤ d.xC := by
    linarith only [r.c2, mul_nonpos_of_nonneg_of_nonpos r.k0 vc.le,
      mul_nonpos_of_nonneg_of_nonpos r.i0 tc.le]
  have ab : d.a < d.b := sub_neg.mp (lower.trans_lt xc)
  refine ⟨mul_neg_of_pos_of_neg wc vc, ?_, ?_⟩
  · by_contra! pos
    have hv := pos_of_mul_pos_right pos r.wB0
    have hw := pos_of_mul_pos_left pos hv.le
    have small := le_of_mul_le_mul_left (r.h37.trans_eq (mul_one d.wB).symm) hw
    have cmp : d.xB ≤ d.xC := by
      linarith only [r.b2, lower, r.i0, mul_nonneg r.k0 hv.le,
        mul_le_mul_of_nonneg_left small r.a0]
    linarith only [r.b5, hv, r.s0, c, mul_le_mul_of_nonneg_left cmp r.n0]
  have v52 : d.w52*d.v52 ≤ 0 := by
    by_contra! pos
    have hv := pos_of_mul_pos_right pos r.w520
    have hw := pos_of_mul_pos_left pos hv.le
    have small := le_of_mul_le_mul_left (r.h52.trans_eq (mul_one d.w52).symm) hw
    have cmp : d.x52 ≤ d.xC := by
      linarith only [r.d2, lower, r.i0, mul_nonneg r.k0 hv.le]
    linarith only [r.d5, hv, r.s0, c, mul_le_mul_of_nonneg_left cmp r.n0,
      mul_le_mul_of_nonneg_left small r.p0]
  refine add_nonpos ?_ v52
  by_contra! pos
  have vp := pos_of_mul_pos_right pos r.P0
  have wp := pos_of_mul_pos_left pos vp.le
  have hh : d.w48 + d.w49*(-d.u-d.e*d.vP-d.d) ≤ d.wP := by
    unfold Data.wP
    have h : -d.u-d.e*d.vP-d.d ≤ 0 := by
      linarith only [r.u0, r.d0, mul_nonneg r.e0 vp.le]
    linarith only [mul_nonpos_of_nonneg_of_nonpos r.w490 h, r.w490]
  have strict : d.a < d.b + d.i + 1 + d.k*d.vP := by
    linarith only [ab, r.i0, mul_nonneg r.k0 vp.le]
  linarith only [r.pair2, mul_le_mul_of_nonneg_left hh r.a0, mul_lt_mul_of_pos_right strict wp]

theorem c_forces (hc : d.wC*d.TC < 0) : d.wA < d.T := by
  obtain ⟨cv,bv,vd⟩ := r.c_negative hc
  by_contra! ht
  have vn : d.VN ≤ 0 := add_nonpos (add_nonpos bv cv.le) vd
  have nx : 0 ≤ d.XN := by
    have cw : 0 < d.wC := by
      refine r.wC0.lt_of_ne ?_
      intro z
      rw [← z, zero_mul] at hc
      exact (lt_irrefl _) hc
    have wn : 0 < d.wN := by
      unfold Data.wN
      linarith only [cw, r.wB0, r.D0]
    have hit : 0 < d.f*d.XN := by
      linarith only [wn, r.outside, mul_nonpos_of_nonneg_of_nonpos r.r0 (sub_nonpos.mpr ht),
        mul_nonpos_of_nonneg_of_nonpos r.j0 vn]
    exact (pos_of_mul_pos_right hit r.f0).le
  have xb : d.n*d.xB ≤ d.s := by
    rcases le_or_gt d.xB 0 with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos r.n0 h) r.s0
    · linarith only [(r.b_imp h).1, r.b5, r.h0, r.p0]
  have xd : d.n*d.XD ≤ d.s*d.wD := by
    rcases le_or_gt d.XD 0 with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos r.n0 h) (mul_nonneg r.s0 r.D0)
    have ident : (1+d.p*d.m)*d.VD =
        (d.n+d.p*d.t)*d.XD + (d.h+d.p*d.q-d.s)*d.wD := by
      unfold Data.VD Data.XD Data.wD
      linarith only [congrArg (fun z => d.wP*z) r.pair, congrArg (fun z => d.w52*z) r.d5]
    linarith only [ident, vd, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.p0 r.m0) vd,
      mul_nonneg (mul_nonneg r.p0 r.t0) h.le, mul_nonneg (add_nonneg r.h0
        (mul_nonneg r.p0 r.q0)) r.D0]
  have st := mul_nonpos_of_nonneg_of_nonpos r.s0 (sub_nonpos.mpr ht)
  have mn := mul_nonneg r.n0 nx
  unfold Data.T at st
  unfold Data.XN at mn
  linarith only [st, mn, xd, cv, mul_le_mul_of_nonneg_left xb r.wB0,
    congrArg (fun z => d.wC*z) r.c5, mul_nonneg r.wC0 r.h0, mul_nonneg r.wC0 r.p0]

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.b_imp, ``Law.c_negative, ``Law.c_forces] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.EightShared

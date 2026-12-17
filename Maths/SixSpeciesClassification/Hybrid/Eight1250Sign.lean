import Maths.SixSpeciesClassification.Hybrid.Eight1250Law

/-! The weighted deficit of species 3 is positive. The only potential
negative contribution to this sum is from mask 44. In that case
feasibility on mask 52 controls the extra interaction in row 4. -/
namespace Maths.SixSpeciesClassification.Hybrid.Eight1250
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
    linarith only [r.b2, r.b0, mul_nonneg r.a0 r.d0, h1, h2]
  exact ⟨v, by linarith only [v, r.b5, r.h0, mul_nonneg r.n0 h.le]⟩

theorem c_negative (hc : d.wC*d.vC < 0) : d.VD ≤ 0 := by
  have vc : d.vC < 0 := lt_of_not_ge (fun h => hc.not_ge (mul_nonneg r.wC0 h))
  have c : d.n*d.xC + d.h + d.p < 0 := by
    rw [← r.c5]
    exact mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg r.s0 r.l0)) vc
  have xc : d.xC < 0 := by
    by_contra! h
    linarith only [c, mul_nonneg r.n0 h, r.h0, r.p0]
  have ab : d.a < d.b := by
    linarith only [xc, r.c2, mul_nonpos_of_nonneg_of_nonpos r.k0 vc.le]
  have v52 : d.w52*d.v52 ≤ 0 := by
    by_contra! pos
    have hv := pos_of_mul_pos_right pos r.w520
    have hw := pos_of_mul_pos_left pos hv.le
    have small := le_of_mul_le_mul_left (r.h52.trans_eq (mul_one d.w52).symm) hw
    have cmp : d.x52 ≤ d.xC := by
      linarith only [r.d2, r.c2, mul_nonneg r.k0 hv.le,
        mul_nonpos_of_nonneg_of_nonpos r.k0 vc.le]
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
  have strict : d.a < d.b + 1 + d.k*d.vP := by
    linarith only [ab, mul_nonneg r.k0 vp.le]
  linarith only [r.pair2, mul_le_mul_of_nonneg_left hh r.a0, mul_lt_mul_of_pos_right strict wp]

theorem c_forces (hc : d.wC*d.vC < 0) : 0 < d.T := by
  have vd := r.c_negative hc
  have nx : 0 ≤ d.XN := by
    have cw : 0 < d.wC := by
      refine r.wC0.lt_of_ne ?_
      intro z
      rw [← z, zero_mul] at hc
      exact (lt_irrefl _) hc
    have wn : 0 < d.wN := by
      unfold Data.wN
      linarith only [cw, r.wB0, r.D0]
    exact (pos_of_mul_pos_right (wn.trans_le r.outside) r.f0).le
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
  by_contra! ht
  have st := mul_nonpos_of_nonneg_of_nonpos r.s0 ht
  have mn := mul_nonneg r.n0 nx
  unfold Data.T at st
  unfold Data.XN at mn
  linarith only [st, mn, xd, hc, mul_le_mul_of_nonneg_left xb r.wB0,
    congrArg (fun z => d.wC*z) r.c5, mul_nonneg r.wC0 r.h0, mul_nonneg r.wC0 r.p0,
    mul_nonneg r.s0 r.A0]

theorem c_nonnegative (hc : 0 ≤ d.wC*d.vC) : 0 < d.T := by
  by_contra! h
  have st : d.T = 0 := le_antisymm h (add_nonneg (add_nonneg (add_nonneg r.A0 r.wB0) r.D0)
    (mul_nonneg r.l0 hc))
  unfold Data.T at h
  have hw : d.wA + d.wB + d.wD ≤ 0 := by linarith only [h, mul_nonneg r.l0 hc]
  have aw : d.wA = 0 := by linarith only [hw, r.A0, r.D0, r.wB0]
  have bw : d.wB = 0 := by linarith only [hw, r.A0, r.D0, r.wB0]
  have dw : d.wD = 0 := by linarith only [hw, r.A0, r.D0, r.wB0]
  have mass := r.mass
  unfold Data.wN at mass
  have cw : d.wC = 1 := by linarith only [mass, aw, bw, dw]
  unfold Data.wA at aw
  unfold Data.wD Data.wP at dw
  have w6 : d.w6 = 0 := by linarith only [aw, r.w60, r.w220, r.w380]
  have w22 : d.w22 = 0 := by linarith only [aw, r.w60, r.w220, r.w380]
  have w38 : d.w38 = 0 := by linarith only [aw, r.w60, r.w220, r.w380]
  have w48 : d.w48 = 0 := by linarith only [dw, r.w480, r.w490, r.w520]
  have w49 : d.w49 = 0 := by linarith only [dw, r.w480, r.w490, r.w520]
  have w52 : d.w52 = 0 := by linarith only [dw, r.w480, r.w490, r.w520]
  have z0 := r.z0
  have z1 := r.z1
  rw [st, mul_zero, add_zero] at z0
  simp [Data.J,Data.JD,Data.wA,Data.X,Data.XA,Data.XN,Data.XD,Data.wP,Data.V,Data.VA,
    Data.VN,Data.VD,Data.wD,Data.Y,Data.wN,bw,cw,w6,w22,w38,w48,w49,w52] at z0 z1 hc
  have xc : 0 ≤ d.xC := by
    by_contra! h'
    linarith only [z1, mul_nonpos_of_nonneg_of_nonpos r.f0 h'.le]
  linarith only [z0, mul_nonneg r.u0 xc, mul_nonneg r.e0 hc]

theorem means : 0 < d.T ∧ 0 < d.V ∧ 0 < d.X ∧ d.J ≤ 0 ∧ d.Y < 0 ∧ d.XA < 0 := by
  have ht : 0 < d.T := (lt_or_ge (d.wC*d.vC) 0).elim r.c_forces r.c_nonnegative
  have hv : 0 < d.V := by
    by_contra! h
    linarith only [ht, r.z3, mul_nonpos_of_nonneg_of_nonpos r.l0 h]
  have hx : 0 < d.X := by
    by_contra! h
    have y : d.Y ≤ 0 := by linarith only [r.z1, mul_nonpos_of_nonneg_of_nonpos r.f0 h]
    have a : d.H ≤ 0 := by
      linarith only [r.z4, mul_nonpos_of_nonneg_of_nonpos r.t0 h, mul_nonneg r.m0 hv.le,
        mul_nonpos_of_nonneg_of_nonpos r.q0 y]
    linarith only [r.z5, hv, mul_nonpos_of_nonneg_of_nonpos r.h0 y,
      mul_nonpos_of_nonneg_of_nonpos r.n0 h, mul_nonneg r.s0 ht.le,
      mul_nonpos_of_nonneg_of_nonpos r.p0 a]
  have j : d.J ≤ 0 := by
    linarith only [r.z0, mul_nonneg r.u0 hx.le, mul_nonneg r.e0 hv.le, mul_nonneg r.d0 ht.le]
  have y : d.Y < 0 := by
    by_contra! h
    linarith only [hx, r.z2, mul_nonpos_of_nonneg_of_nonpos r.a0 j, mul_nonneg r.b0 h,
      mul_nonneg r.k0 hv.le]
  refine ⟨ht, hv, hx, j, y, ?_⟩
  by_contra! h
  exact y.not_ge (add_nonneg (mul_nonneg r.f0 h) r.N0)

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.b_imp, ``Law.c_negative, ``Law.c_forces, ``Law.c_nonnegative,
      ``Law.means] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Eight1250

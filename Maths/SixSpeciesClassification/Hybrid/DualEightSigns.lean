import Maths.SixSpeciesClassification.Hybrid.DualEightLaw

/-! A negative deficit sum for species 5 in C rules out a positive
sum for species 5 on all of D at once. No comparison of individual
faces within D is needed. The result forces a positive deficit for
species 3 even when row 1 has input from 3. -/
namespace Maths.SixSpeciesClassification.Hybrid.DualEight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {q : Data p}

theorem Law.c_bounds (r : Law q) (vc : q.VC < 0) :
    0 < q.wC ∧ p.a-p.b+p.L ≤ q.xC ∧ p.n*q.xC+p.h+p.p < 0 := by
  have w : 0 < q.wC := by
    rcases r.wCn.eq_or_lt with z|pos
    · unfold Data.VC at vc
      rw [← z,zero_mul] at vc
      exact False.elim (lt_irrefl _ vc)
    · exact pos
  have neg : q.vC < 0 := by
    by_contra hn
    exact vc.not_ge (mul_nonneg w.le (le_of_not_gt hn))
  have z := mul_nonpos_of_nonneg_of_nonpos (add_nonneg p.k0 (mul_nonneg p.i0 p.l0)) neg.le
  refine ⟨w,by linarith only [r.c2,z],?_⟩
  rw [← r.c5]
  exact mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.s0 p.l0)) neg

/-- A group whose average coordinate 2 deficit is bounded by that at C
cannot support positive aggregate resident growth balance in coordinate 5. -/
theorem Law.c_compare (r : Law q) (vc : q.VC < 0) {w X : ℝ}
    (hw : 0 ≤ w) (h : X ≤ (p.a-p.b+p.L)*w) :
    p.n*X+(p.h+p.p)*w ≤ 0 := by
  obtain ⟨_,le,neg⟩ := r.c_bounds vc
  have z := h.trans (mul_le_mul_of_nonneg_right le hw)
  linarith only [mul_le_mul_of_nonneg_left z p.n0,mul_nonpos_of_nonpos_of_nonneg neg.le hw]

theorem Law.c_negative (r : Law q) (vc : q.VC < 0) :
    q.VB ≤ 0 ∧ q.VD ≤ 0 := by
  constructor
  · by_contra hn
    have vb : 0 < q.VB := lt_of_not_ge hn
    have xb : q.XB ≤ (p.a-p.b+p.L)*q.wB := by
      linarith only [r.b2,mul_le_mul_of_nonneg_left r.boundB p.a0,
        mul_nonneg p.i0 r.wBn,mul_nonneg p.k0 vb.le]
    linarith only [r.c_compare vc r.wBn xb,r.b5,vb,mul_nonneg p.s0 r.wBn]
  · by_contra hn
    have vd : 0 < q.VD := lt_of_not_ge hn
    have xd : q.XD ≤ (p.a-p.b+p.L)*q.wD := by
      linarith only [r.d2,mul_le_mul_of_nonneg_left r.mask0_D p.a0,
        mul_nonneg p.i0 r.wDn,mul_nonneg p.L0 r.wDn,
        mul_nonneg (add_nonneg p.k0 (mul_nonneg p.L0 p.m0)) vd.le]
    linarith only [r.c_compare vc r.wDn xd,r.d5,vd,mul_nonneg p.s0 r.wDn,
      mul_nonneg p.p0 r.wDn,mul_nonneg (mul_nonneg p.p0 p.m0) vd.le]

theorem Law.tn_pos_of_c (r : Law q) (vc : q.VC < 0) : 0 < q.TN := by
  by_contra hn
  have tn : q.TN ≤ 0 := le_of_not_gt hn
  obtain ⟨vb,vd⟩ := r.c_negative vc
  have wn : 0 < q.wN :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos r.wBn (r.c_bounds vc).1) r.wDn
  have fx : 0 < p.f*q.XN := by
    linarith only [wn,r.n1,mul_nonpos_of_nonneg_of_nonpos p.r0 tn]
  have xn := pos_of_mul_pos_right fx p.f0
  have h : 0 ≤ q.HN := sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos p.m0 vd).trans (add_nonneg r.wBn r.wCn))
  have vn : q.VN < 0 := by
    unfold Data.VN
    linarith only [vb,vc,vd]
  linarith only [r.n5,vn,mul_nonneg p.h0 wn.le,mul_nonneg p.n0 xn.le,
    mul_nonpos_of_nonneg_of_nonpos p.s0 tn,mul_nonneg p.p0 h]

theorem Law.tn_nonneg (r : Law q) : 0 ≤ q.TN := by
  rcases lt_or_ge q.VC 0 with vc|vc
  · exact (r.tn_pos_of_c vc).le
  · exact add_nonneg (add_nonneg r.wBn r.wDn) (mul_nonneg p.l0 vc)

theorem Law.t_pos (r : Law q) : 0 < q.T := by
  rcases lt_or_ge q.VC 0 with vc|vc
  · exact add_pos_of_nonneg_of_pos r.wAn (r.tn_pos_of_c vc)
  by_contra hn
  have t : q.T ≤ 0 := le_of_not_gt hn
  unfold Data.T Data.TN at t
  have lc := mul_nonneg p.l0 vc
  have a : q.wA = 0 := by linarith only [r.wAn,r.wBn,r.wDn,lc,t]
  have b : q.wB = 0 := by linarith only [r.wAn,r.wBn,r.wDn,lc,t]
  have d : q.wD = 0 := by linarith only [r.wAn,r.wBn,r.wDn,lc,t]
  have c : 0 < q.wC := by
    have mass := r.mass
    unfold Data.wN at mass
    linarith only [a,b,d,mass]
  have ha : q.HA = 0 := by
    unfold Data.wA Data.wL at a
    have z : q.w22 = 0 := by linarith only [a,r.w6n,r.w22n,r.w38n]
    unfold Data.HA Data.HL
    rw [z,mul_zero]
    linarith only [a,z]
  have g := r.g4
  unfold Data.H Data.HN Data.V Data.VN at g
  rw [ha,b,(r.emptyA a).2,r.emptyB b] at g
  linarith only [g,c,mul_nonneg p.m0 vc]

theorem Law.v_pos (r : Law q) : 0 < q.V :=
  pos_of_mul_pos_right (by linarith only [r.t_pos,r.g3] : 0 < p.l*q.V) p.l0

theorem Law.h_nonpos (r : Law q) : q.H ≤ 0 := by
  linarith only [r.g4,mul_nonneg p.m0 r.v_pos.le]

theorem Law.x_pos (r : Law q) : 0 < q.X := by
  by_contra hn
  have x : q.X ≤ 0 := le_of_not_gt hn
  have h : p.h*q.Y ≤ 0 := by
    rcases p.hr with z|z
    · rw [z,zero_mul]
    · have g := r.g1
      rw [z,zero_mul] at g
      exact mul_nonpos_of_nonneg_of_nonpos p.h0
        (by linarith only [g,mul_nonpos_of_nonneg_of_nonpos p.f0 x])
  linarith only [r.g5,r.v_pos,h,mul_nonpos_of_nonneg_of_nonpos p.n0 x,
    mul_nonneg p.s0 r.t_pos.le,mul_nonpos_of_nonneg_of_nonpos p.p0 r.h_nonpos]

theorem Law.j_nonpos (r : Law q) : q.J ≤ 0 := by
  linarith only [r.g0,mul_nonneg p.u0 r.x_pos.le,mul_nonneg p.d0 r.t_pos.le,
    mul_nonpos_of_nonneg_of_nonpos p.R0 r.h_nonpos,mul_nonneg p.e0 r.v_pos.le]

theorem Law.y_neg (r : Law q) : q.Y < 0 := by
  by_contra hn
  have y : 0 ≤ q.Y := le_of_not_gt hn
  linarith only [r.g2,r.x_pos,mul_nonpos_of_nonneg_of_nonpos p.a0 r.j_nonpos,
    mul_nonneg p.b0 y,mul_nonneg p.i0 r.t_pos.le,
    mul_nonpos_of_nonneg_of_nonpos p.L0 r.h_nonpos,mul_nonneg p.k0 r.v_pos.le]

theorem Law.xa_neg (r : Law q) : q.XA < 0 := by
  have y := r.y_neg
  unfold Data.Y at y
  by_contra hn
  have x : 0 ≤ q.XA := le_of_not_gt hn
  linarith only [y,r.wNn,mul_nonneg p.f0 x,mul_nonneg p.r0 r.wAn]

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.c_bounds, ``Law.c_compare, ``Law.c_negative, ``Law.tn_pos_of_c, ``Law.tn_nonneg, ``Law.t_pos, ``Law.v_pos, ``Law.h_nonpos, ``Law.x_pos, ``Law.j_nonpos, ``Law.y_neg, ``Law.xa_neg] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.DualEight

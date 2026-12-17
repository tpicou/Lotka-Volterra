import Maths.SixSpeciesClassification.Hybrid.EightSharedC

/-! Mean deficit signs with alternative inputs to species 1 and 3.
The only face where species 3 can contribute a deficit below one is 44.
The case of a single occupied face 44 is excluded separately. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightShared
noncomputable section
set_option maxHeartbeats 6000000
namespace Law
variable {d : Data} (r : Law d)
include r

theorem c_nonnegative (hc : 0 ≤ d.wC*d.TC) : 0 < d.T := by
  by_contra! h
  have st : d.T = 0 := le_antisymm h (add_nonneg (add_nonneg (add_nonneg r.A0 r.wB0) r.D0) hc)
  unfold Data.T at h
  have hw : d.wA + d.wB + d.wD ≤ 0 := by linarith only [h, hc]
  have aw : d.wA = 0 := by linarith only [hw, r.A0, r.D0, r.wB0]
  have bw : d.wB = 0 := by linarith only [hw, r.A0, r.D0, r.wB0]
  have dw : d.wD = 0 := by linarith only [hw, r.A0, r.D0, r.wB0]
  have mass := r.mass
  unfold Data.wN at mass
  have cw : d.wC = 1 := by linarith only [mass, aw, bw, dw]
  have tc : d.TC = 0 := by simpa only [Data.T,aw,bw,dw,cw,zero_add,one_mul] using st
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
  have z4 := r.z4
  rw [st] at z0 z1
  simp [Data.J,Data.JD,Data.wA,Data.X,Data.XA,Data.XN,Data.XD,Data.wP,Data.V,Data.VA,
    Data.VN,Data.VD,Data.wD,Data.Y,Data.wN,Data.H,Data.HA,Data.HD,
    bw,cw,w6,w22,w38,w48,w49,w52] at z0 z1 z4
  have vc : 0 ≤ d.vC := by
    by_contra! bad
    have xc : d.xC < 0 := by
      by_contra! pos
      have c := r.c5
      rw [tc, mul_zero, add_zero] at c
      linarith only [c, bad, mul_nonneg r.n0 pos, r.h0, r.p0]
    linarith only [z1, mul_nonpos_of_nonneg_of_nonpos r.f0 xc.le,
      mul_nonpos_of_nonneg_of_nonpos r.j0 bad.le]
  have xc : 0 ≤ d.xC := by
    by_contra! bad
    rcases r.rh with ⟨_,j⟩ | ⟨_,q⟩
    · rw [j, zero_mul] at z1
      linarith only [z1, mul_nonpos_of_nonneg_of_nonpos r.f0 bad.le]
    · rw [q] at z4
      linarith only [z4, mul_nonpos_of_nonneg_of_nonpos r.t0 bad.le, mul_nonneg r.m0 vc]
  linarith only [z0, mul_nonneg r.u0 xc, mul_nonneg r.e0 vc]

theorem deficit : 0 < d.T ∧ d.wA ≤ d.T := by
  rcases lt_or_ge (d.wC*d.TC) 0 with neg | pos
  · have a := r.c_forces neg
    exact ⟨r.A0.trans_lt a, a.le⟩
  refine ⟨r.c_nonnegative pos, ?_⟩
  unfold Data.T
  linarith only [r.wB0, r.D0, pos]

theorem third (ht : 0 < d.T) : d.T ≤ d.l*d.V := by
  have gj : d.g*d.J ≤ 0 := by
    rcases r.ge with g | ⟨u,e⟩
    · simp only [g, zero_mul, le_refl]
    · have h := r.z0
      rw [u, e, zero_mul, zero_mul, add_zero, add_zero] at h
      exact mul_nonpos_of_nonneg_of_nonpos r.g0
        (by linarith only [h, mul_nonneg r.d0 ht.le])
  linarith only [gj, r.z3]

theorem second (ht : 0 < d.T) (hv : 0 < d.V) : 0 < d.X := by
  by_contra! h
  have both : d.h*d.Y ≤ 0 ∧ d.q*d.Y ≤ 0 := by
    rcases r.rh with ⟨a,j⟩ | ⟨b,q⟩
    · have z := r.z1
      rw [a,j,zero_mul,zero_mul] at z
      have y : d.Y ≤ 0 := by linarith only [z, mul_nonpos_of_nonneg_of_nonpos r.f0 h]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos r.h0 y, mul_nonpos_of_nonneg_of_nonpos r.q0 y⟩
    · simp only [b,q,zero_mul,le_refl,and_self]
  have a : d.H ≤ 0 := by
    linarith only [r.z4, mul_nonpos_of_nonneg_of_nonpos r.t0 h, mul_nonneg r.m0 hv.le, both.2]
  linarith only [r.z5, hv, both.1, mul_nonpos_of_nonneg_of_nonpos r.n0 h,
    mul_nonneg r.s0 ht.le, mul_nonpos_of_nonneg_of_nonpos r.p0 a]

theorem a_negative (y : d.Y < 0) : d.XA < 0 := by
  by_contra! h
  have jv : d.j*d.VA < 0 := by
    unfold Data.Y at y
    linarith only [y, mul_nonneg r.f0 h, mul_nonneg r.r0 r.A0, r.N0]
  have s : d.s = 0 := by
    rcases r.js with j | zero
    · rw [j, zero_mul] at jv
      exact (lt_irrefl _ jv).elim
    · exact zero
  have v : d.VA < 0 := lt_of_not_ge (fun a => jv.not_ge (mul_nonneg r.j0 a))
  unfold Data.VA at v
  have wv : d.w38*d.v38 < 0 := by linarith only [v, r.w60, r.w220]
  have vv : d.v38 < 0 := lt_of_not_ge (fun a => wv.not_ge (mul_nonneg r.w380 a))
  have w : 0 < d.w38 := by
    refine r.w380.lt_of_ne ?_
    intro z
    rw [← z, zero_mul] at wv
    exact (lt_irrefl _) wv
  have x : d.x38 < 0 := by
    by_contra! pos
    linarith only [r.v38, vv, s, r.p0, mul_nonneg (add_nonneg r.n0 (mul_nonneg r.h0 r.f0)) pos]
  have order : d.x6 ≤ d.x38 := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg r.b0 r.f0))
    rw [r.a6,r.a38]
    have hk := add_nonneg r.k0 (mul_nonneg r.b0 r.j0)
    linarith only [hk, mul_nonpos_of_nonneg_of_nonpos hk vv.le]
  unfold Data.XA at h
  linarith only [h, mul_neg_of_pos_of_neg w x, mul_nonpos_of_nonneg_of_nonpos
    (add_nonneg r.w60 r.w220) (order.trans x.le)]

theorem means : 0 < d.T ∧ 0 < d.V ∧ 0 < d.X ∧ d.J ≤ 0 ∧ d.Y < 0 ∧ d.XA < 0 := by
  have ht := r.deficit.1
  have hv := pos_of_mul_pos_right (ht.trans_le (r.third ht)) r.l0
  have hx := r.second ht hv
  have j : d.J ≤ 0 := by
    linarith only [r.z0, mul_nonneg r.u0 hx.le, mul_nonneg r.e0 hv.le, mul_nonneg r.d0 ht.le]
  have y : d.Y < 0 := by
    by_contra! h
    linarith only [hx, r.z2, mul_nonpos_of_nonneg_of_nonpos r.a0 j, mul_nonneg r.b0 h,
      mul_nonneg r.i0 ht.le, mul_nonneg r.k0 hv.le]
  exact ⟨ht, hv, hx, j, y, r.a_negative y⟩

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.c_nonnegative, ``Law.deficit, ``Law.third, ``Law.second, ``Law.a_negative, ``Law.means] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.EightShared

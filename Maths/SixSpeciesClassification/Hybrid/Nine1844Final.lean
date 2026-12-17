import Maths.SixSpeciesClassification.Hybrid.Nine1844Compare

/-! Recover the strict margins needed for the product proof from the six
mean inequalities. No coefficient is required to be nonzero in advance. -/
namespace Maths.SixSpeciesClassification.Hybrid.Nine1844
noncomputable section
set_option maxHeartbeats 4000000

namespace Law
variable {s : Data} (r : Law s)
include r

theorem terminal_positive (hm : 0 < s.M) (hv : 1 ≤ s.v)
    (hx : 0 < s.x) (hy : 0 < s.y) : 0 < s.K := by
  have gap : s.X < s.z := by
    apply lt_of_mul_lt_mul_left _ r.f0
    unfold Data.M at hm
    linarith only [hm, hy, r.eqY2, mul_nonneg r.d0 hx.le]
  unfold Data.K
  linarith only [r.eqX0, hx, mul_le_mul_of_nonneg_left gap.le r.b0,
    mul_nonneg r.ell0 (zero_lt_one.le.trans hv)]

theorem terminal_bound (hf : 0 < s.f) (hv : 1 ≤ s.v)
    (hx : 0 < s.x) (hy : 0 < s.y) : s.b * s.M < s.f * s.K := by
  have id : s.f * s.K - s.b * s.M =
      s.f * s.x + s.b * s.y + s.b * s.d * s.x + s.f * s.ell * s.v := by
    unfold Data.K Data.M
    linarith only [congrArg (fun z : ℝ => s.f * z) r.eqX0,
      congrArg (fun z : ℝ => s.b * z) r.eqY2]
  apply sub_pos.mp
  rw [id]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hf hx) (mul_nonneg r.b0 hy.le))
    (mul_nonneg (mul_nonneg r.b0 r.d0) hx.le))
    (mul_nonneg (mul_nonneg r.f0 r.ell0) (zero_lt_one.le.trans hv))

theorem resident : s.i * s.G = s.D2 * s.Z + s.Q * s.x := by
  have h := r.eqY
  unfold Data.G Data.Z Data.D2
  unfold Data.D2 at h
  linarith only [r.eqX, h]

theorem margin (hq : s.i + s.m < s.Q) : s.i * s.j * s.D < s.D2 * s.J := by
  have h : 0 ≤ s.Q + s.m - s.i := by linarith only [hq, r.m0]
  rw [r.Jeq]
  unfold Data.D
  linarith only [mul_pos r.B3pos r.Lpos, mul_nonneg r.i0 r.j0,
    mul_nonneg (mul_nonneg r.l0 r.j0) h]

end Law

theorem excludes {s : Data} (r : Law s) : False := by
  obtain ⟨a⟩ := r.source
  have hit := a.Apos.trans_le a.row2
  have hW : 0 < s.W := by
    refine r.W0.lt_of_ne ?_
    intro z
    unfold Data.W at z
    have wo : s.omega = 0 := by linarith only [z, r.omega0, r.w20]
    have hw : s.w2 = 0 := by linarith only [z, r.omega0, r.w20]
    rw [wo, hw, mul_zero, mul_zero, add_zero] at hit
    exact (lt_irrefl _) hit
  obtain ⟨hz, weighted⟩ := r.terminal hW hit.le
  obtain ⟨hv, hit1, _, hg⟩ := r.tail hz
  have hb := r.beta_pos a hW hz weighted
  obtain ⟨hx,hy⟩ := r.face13 hb
  have hp := r.M2_neg hy ((add_nonneg r.i0 r.m0).trans_lt a.dominance)
  have row2 : a.A ≤ s.M * s.omega := by
    linarith only [a.row2, mul_nonpos_of_nonpos_of_nonneg hp.le r.w20]
  have hm := pos_of_mul_pos_left (a.Apos.trans_le row2) r.omega0
  have ho := pos_of_mul_pos_right (a.Apos.trans_le row2) hm.le
  have hf : 0 < s.f := by
    unfold Data.M at hm
    exact pos_of_mul_pos_left (by linarith only [hm, r.d0] : 0 < s.f * s.z) hz.le
  have it : 0 < s.IT := zero_lt_one.trans_le hit1
  have dom : s.i + s.m < s.Q := by
    unfold Data.Q
    linarith only [a.dominance, hg, mul_nonneg r.h0 r.d0]
  have hq := (add_nonneg r.i0 r.m0).trans_lt dom
  have hk := r.terminal_positive hm hv hx hy
  have h0 : s.K * s.omega ≤ s.H * s.gamma0 := by
    linarith only [r.row0, (r.middle_terms a).2, mul_nonneg (mul_nonneg r.a0 it.le) r.w10]
  have hh := pos_of_mul_pos_left ((mul_pos hk ho).trans_le h0) r.gamma00
  have row0 : s.K * s.omega ≤ s.H * s.gamma := by
    unfold Data.gamma
    linarith only [h0, mul_nonneg hh.le r.gamma10]
  have hgamma := pos_of_mul_pos_right ((mul_pos hk ho).trans_le row0) hh.le
  have hd := pos_of_mul_pos_left ((mul_pos r.Jpos hgamma).trans_le r.row5)
    (add_nonneg (add_nonneg (add_nonneg r.alpha0 r.eta0) r.lam0) r.beta0)
  have hT := add_pos_of_pos_of_nonneg a.rhoPos r.X0
  have hj : 0 < s.j := by
    have h := add_pos_of_pos_of_nonneg r.Gpos a.C0
    rw [a.sum] at h
    exact pos_of_mul_pos_left h hT.le
  have hF := pos_of_mul_pos_left (r.product a hk it weighted) hb.le
  have disp : a.u < s.x := by
    have h : 0 < s.c * (s.x - a.u) := by
      linarith only [a.difference, hF, a.popPos, mul_nonneg r.p0 hT.le]
    exact sub_pos.mp (pos_of_mul_pos_right h r.c0)
  have bound : s.H < s.b * s.Z := by
    unfold Data.H Data.Z
    linarith only [r.eqX0, hx]
  have hZ := pos_of_mul_pos_right (hh.trans bound) r.b0
  have hb' := pos_of_mul_pos_left (hh.trans bound) hZ.le
  have hi : 0 < s.i := by
    apply pos_of_mul_pos_left _ r.Gpos.le
    rw [r.resident]
    exact add_pos (mul_pos r.D2pos hZ) (mul_pos hq hx)
  exact RowOneExtension.reduced_cone_exclusion
    s.i s.G s.J s.D s.j s.Z s.D2 s.Q s.x s.H s.M s.f s.K s.b
    a.E a.h a.C (a.rho + s.X) a.A a.S s.beta s.gamma s.omega a.sourceQ a.u a.residual
    hi r.Gpos r.Jpos hd hj hZ hq hx hh.le hm hf hk hb' a.hPos a.C0 hT a.Apos
    a.nonneg disp (a.residualPos hy) r.resident (r.margin dom) bound
    (r.terminal_bound hf hv hx hy) a.gain a.sum row2 row0 a.row5 a.row4 a.source

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.terminal_positive, ``Law.terminal_bound, ``Law.resident,
      ``Law.margin, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nine1844

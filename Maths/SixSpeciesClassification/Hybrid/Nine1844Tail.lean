import Maths.SixSpeciesClassification.Hybrid.Nine1844Law

/-! Weighted terminal equations on the three faces 56, 58 and 57.
The species-1 growth on face 57 may have either sign. -/
namespace Maths.SixSpeciesClassification.Hybrid.Nine1844
noncomputable section
set_option maxHeartbeats 4000000

namespace Law
variable {s : Data} (r : Law s)
include r

theorem tail (hz : 0 < s.z) :
    1 ≤ s.v ∧ 1 ≤ s.IT ∧ 0 < s.K + s.a * s.IT ∧ s.h < s.g := by
  have w : 0 ≤ s.w - 1 :=
    nonneg_of_mul_nonneg_right (r.eqW.symm ▸ mul_nonneg r.j0 hz.le) r.B3pos
  have v : 0 ≤ s.v - 1 := r.eqV.symm ▸ mul_nonneg r.l0 w
  have it : 1 ≤ s.IT := by
    unfold Data.IT
    linarith only [r.c0, mul_nonneg r.p0 hz.le, mul_nonneg r.q0 w, mul_nonneg r.t0 v]
  refine ⟨sub_nonneg.mp v, it, ?_, ?_⟩
  · unfold Data.K
    linarith only [mul_nonneg r.b0 hz.le, mul_nonneg r.ell0 v,
      mul_le_mul_of_nonneg_left it r.a0]
  · linarith only [r.eqZ, hz, mul_nonneg r.i0 w, mul_nonneg r.m0 v]

theorem T_le : s.T ≤ 1 := by
  by_contra! bad
  have z : s.z2 ≤ 0 := by
    by_contra! pos
    have w : 0 ≤ s.w2pop - 1 :=
      nonneg_of_mul_nonneg_right (r.eqW2.symm ▸ mul_nonneg r.j0 pos.le) r.B3pos
    have v : 0 ≤ s.v2 - 1 := r.eqV2.symm ▸ mul_nonneg r.l0 w
    linarith only [pos, r.eqZ2, r.h0, mul_nonpos_of_nonneg_of_nonpos r.g0 (sub_nonpos.mpr bad.le),
      mul_nonneg r.i0 w, mul_nonneg r.m0 v]
  have w : s.w2pop - 1 ≤ 0 :=
    nonpos_of_mul_nonpos_right (r.eqW2.symm ▸ mul_nonpos_of_nonneg_of_nonpos r.j0 z) r.B3pos
  have v : s.v2 - 1 ≤ 0 := r.eqV2.symm ▸ mul_nonpos_of_nonneg_of_nonpos r.l0 w
  linarith only [bad, r.eqT, r.a0, mul_nonpos_of_nonneg_of_nonpos r.b0 z,
    mul_nonpos_of_nonneg_of_nonpos r.ell0 v]

theorem U0 : 0 ≤ s.U :=
  add_nonneg r.omega0 (mul_nonneg (sub_nonneg.mpr r.T_le) r.w20)

theorem compare_z (hw : 0 < s.w2) : s.z2 ≤ s.z := by
  by_contra! bad
  have w : s.w - 1 ≤ s.w2pop - 1 := by
    apply le_of_mul_le_mul_left _ r.B3pos
    rw [r.eqW, r.eqW2]
    exact mul_le_mul_of_nonneg_left bad.le r.j0
  have v : s.v - 1 ≤ s.v2 - 1 := by
    rw [r.eqV, r.eqV2]
    exact mul_le_mul_of_nonneg_left w r.l0
  linarith only [bad, r.eqZ, r.eqZ2, mul_nonneg r.g0 (r.face57 hw).le,
    mul_le_mul_of_nonneg_left w r.i0, mul_le_mul_of_nonneg_left v r.m0]

theorem K_of_57 (hw : 0 < s.w2) : 0 < s.K := by
  have z := r.compare_z hw
  have w : s.w2pop - 1 ≤ s.w - 1 := by
    apply le_of_mul_le_mul_left _ r.B3pos
    rw [r.eqW2, r.eqW]
    exact mul_le_mul_of_nonneg_left z r.j0
  have v : s.v2 - 1 ≤ s.v - 1 := by
    rw [r.eqV2, r.eqV]
    exact mul_le_mul_of_nonneg_left w r.l0
  unfold Data.K
  linarith only [r.eqT, r.face57 hw, mul_le_mul_of_nonneg_left z r.b0,
    mul_le_mul_of_nonneg_left v r.ell0]

theorem weighted_input (ho : 0 < s.W) (hp : 0 < s.P) :
    0 < s.IT * s.omega + s.I2 * s.w2 := by
  have w : 0 ≤ (s.w - 1) * s.omega + (s.w2pop - 1) * s.w2 := by
    apply nonneg_of_mul_nonneg_right _ r.B3pos
    rw [mul_add, ← mul_assoc, ← mul_assoc, r.eqW, r.eqW2, mul_assoc, mul_assoc,
      ← mul_add]
    exact mul_nonneg r.j0 hp.le
  have v : 0 ≤ (s.v - 1) * s.omega + (s.v2 - 1) * s.w2 := by
    rw [r.eqV, r.eqV2, mul_assoc, mul_assoc, ← mul_add]
    exact mul_nonneg r.l0 w
  have c := mul_nonneg r.c0 r.U0
  have p := mul_nonneg r.p0 hp.le
  unfold Data.W at ho
  unfold Data.U at c
  unfold Data.P at p
  unfold Data.IT Data.I2
  linarith only [ho, c, p, mul_nonneg r.q0 w, mul_nonneg r.t0 v]

theorem terminal (ho : 0 < s.W) (hm : 0 ≤ s.M * s.omega + s.M2 * s.w2) :
    0 < s.z ∧ 0 < s.IT * s.omega + s.I2 * s.w2 := by
  have fp : 0 < s.f * s.P := by
    have h := mul_nonneg r.d0 r.U0
    unfold Data.M Data.M2 at hm
    unfold Data.W at ho
    unfold Data.U at h
    unfold Data.P
    linarith only [h, ho, hm]
  have hp := pos_of_mul_pos_right fp r.f0
  have z : s.z2 * s.w2 ≤ s.z * s.w2 := by
    rcases r.w20.eq_or_lt with zero | pos
    · rw [← zero, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (r.compare_z pos) pos.le
  refine ⟨pos_of_mul_pos_left ?_ ho.le, r.weighted_input ho hp⟩
  unfold Data.W
  unfold Data.P at hp
  linarith only [hp, z]

theorem no_terminal_only (ho : 0 < s.W) (hm : 0 ≤ s.M * s.omega + s.M2 * s.w2)
    (hb : s.beta = 0) (hg : s.gamma = 0) : False := by
  obtain ⟨hz, positive⟩ := r.terminal ho hm
  obtain ⟨_, it, k, _⟩ := r.tail hz
  unfold Data.gamma at hg
  have g0 : s.gamma0 = 0 := by linarith only [r.gamma00, r.gamma10, hg]
  have g1 : s.gamma1 = 0 := by linarith only [r.gamma00, r.gamma10, hg]
  have c := r.row1
  have d := r.row0
  rw [hb, g0, mul_zero, mul_zero, zero_add] at c
  rw [g0, g1, mul_zero, mul_zero, add_zero] at d
  have hi := zero_lt_one.trans_le it
  rcases r.w20.eq_or_lt with zero | pos
  · rw [← zero, mul_zero, add_zero] at c
    have hw : s.w0 = 0 := by
      refine le_antisymm ?_ r.w00
      by_contra! bad
      exact (mul_pos hi bad).not_ge c
    have h : s.omega = s.w1 := by rw [Data.omega, hw, zero_add]
    rw [← h, ← add_mul] at d
    rw [Data.W, ← zero, add_zero] at ho
    exact (mul_pos k ho).not_ge d
  · have hw : s.omega = 0 := by
      refine le_antisymm ?_ r.omega0
      by_contra! bad
      exact (add_pos_of_pos_of_nonneg (mul_pos (r.K_of_57 pos) bad)
        (mul_nonneg (mul_nonneg r.a0 hi.le) r.w10)).not_ge d
    rw [hw, mul_zero, zero_add] at positive
    linarith only [c, positive, mul_nonneg hi.le r.w00]

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.tail, ``Law.T_le, ``Law.U0, ``Law.compare_z, ``Law.K_of_57,
      ``Law.weighted_input, ``Law.terminal, ``Law.no_terminal_only] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nine1844

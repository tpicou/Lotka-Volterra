import Maths.SixSpeciesClassification.Hybrid.Nine1844Source

/-! Compensation of the species-1 rate on face 57 via the species-0
inequality. Compare the two formal systems on 13 and 57 to recover the
strict sign of the species-2 growth at 57. -/
namespace Maths.SixSpeciesClassification.Hybrid.Nine1844
noncomputable section
set_option maxHeartbeats 4000000

namespace Law
variable {s : Data} (r : Law s)
include r

theorem middle_terms (a : Source s) :
    0 ≤ s.I * s.gamma0 ∧ 0 ≤ (s.a * s.I - s.H) * s.gamma1 := by
  rcases r.gamma0.eq_or_lt with zero | pos
  · unfold Data.gamma at zero
    have g0 : s.gamma0 = 0 := by linarith only [zero, r.gamma00, r.gamma10]
    have g1 : s.gamma1 = 0 := by linarith only [zero, r.gamma00, r.gamma10]
    rw [g0, g1, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨i, h⟩ := a.middle pos
  exact ⟨mul_nonneg i.le r.gamma00, mul_nonneg h.le r.gamma10⟩

theorem compensate (a : Source s) (hk : 0 < s.K) (hi : 0 < s.IT) :
    s.IT * s.w1 ≤ s.I * s.gamma0 := by
  obtain ⟨left, right⟩ := r.middle_terms a
  rcases r.w10.eq_or_lt with zero | pos
  · rw [← zero, mul_zero]
    exact left
  have hw : 0 < s.omega := add_pos_of_nonneg_of_pos r.w00 pos
  have prod : 0 < s.H * s.gamma0 := by
    linarith only [r.row0, mul_pos hk hw, right, mul_nonneg (mul_nonneg r.a0 hi.le) r.w10]
  have hh := pos_of_mul_pos_left prod r.gamma00
  have hg := pos_of_mul_pos_right prod hh.le
  obtain ⟨i, gain⟩ := a.middle (add_pos_of_pos_of_nonneg hg r.gamma10)
  have ha := pos_of_mul_pos_left (by linarith only [hh, gain] : 0 < s.a * s.I) i.le
  apply le_of_mul_le_mul_left _ ha
  linarith only [r.row0, mul_pos hk hw, right, mul_pos gain hg]

theorem product (a : Source s) (hk : 0 < s.K) (hi : 0 < s.IT)
    (weighted : 0 < s.IT * s.omega + s.I2 * s.w2) : 0 < s.F * s.beta := by
  unfold Data.omega at weighted
  linarith only [r.row1, r.compensate a hk hi, weighted]

theorem beta_pos (a : Source s) (ho : 0 < s.W) (hz : 0 < s.z)
    (weighted : 0 < s.IT * s.omega + s.I2 * s.w2) : 0 < s.beta := by
  obtain ⟨_, it, k, _⟩ := r.tail hz
  have hi := zero_lt_one.trans_le it
  refine r.beta0.lt_of_ne ?_
  intro nb
  rcases r.w20.eq_or_lt with zero | pos
  · have h := r.row1
    rw [← nb, ← zero, mul_zero, mul_zero, add_zero] at h
    obtain ⟨left, right⟩ := r.middle_terms a
    have g0 : s.gamma0 = 0 := by
      refine le_antisymm ?_ r.gamma00
      by_contra! bad
      have i := (a.middle (add_pos_of_pos_of_nonneg bad r.gamma10)).1
      exact (add_pos_of_pos_of_nonneg (mul_pos i bad) (mul_nonneg hi.le r.w00)).not_ge h
    have w0 : s.w0 = 0 := by
      refine le_antisymm ?_ r.w00
      by_contra! bad
      exact (add_pos_of_nonneg_of_pos left (mul_pos hi bad)).not_ge h
    rw [Data.W, ← zero, add_zero] at ho
    have he : s.omega = s.w1 := by rw [Data.omega, w0, zero_add]
    have d := r.row0
    rw [g0, mul_zero, ← he, ← add_mul] at d
    exact (add_pos_of_pos_of_nonneg (mul_pos k ho) right).not_ge d
  · have h := r.product a (r.K_of_57 pos) hi weighted
    rw [← nb, mul_zero] at h
    exact (lt_irrefl _) h

theorem M2_neg (hy : 0 < s.y) (hh : 0 < s.h) : s.M2 < 0 := by
  by_contra! bad
  unfold Data.M2 at bad
  have ht := sub_nonneg.mpr r.T_le
  have fz : 0 < s.f * s.z2 := by linarith only [bad, mul_nonneg r.d0 ht]
  have z := pos_of_mul_pos_right fz r.f0
  have hf := pos_of_mul_pos_left fz z.le
  have w : 0 ≤ s.w2pop - 1 :=
    nonneg_of_mul_nonneg_right (r.eqW2.symm ▸ mul_nonneg r.j0 z.le) r.B3pos
  have v : 0 ≤ s.v2 - 1 := r.eqV2.symm ▸ mul_nonneg r.l0 w
  have fg : s.d < s.f * s.g := by
    by_contra! no
    have zu : s.z2 ≤ s.g * (1 - s.T) := by
      linarith only [r.eqZ2, hh, mul_nonneg r.i0 w, mul_nonneg r.m0 v]
    linarith only [bad, mul_le_mul_of_nonneg_left zu r.f0, mul_le_mul_of_nonneg_right no ht]
  have xx : s.X = s.g * (1 - s.x) + s.h * (s.y - 1) + s.i + s.m := by
    have eq := r.eqX
    unfold Data.L Data.Q at eq
    linarith only [eq, congrArg (fun z : ℝ => s.h * z) r.eqY2]
  have wp : 0 ≤ s.w2pop := by linarith only [w]
  have vp : 0 ≤ s.v2 := by linarith only [v]
  have gap : s.g * (s.T - s.x) < s.X - s.z2 := by
    linarith only [xx, r.eqZ2, mul_pos hh hy, mul_nonneg r.i0 wp, mul_nonneg r.m0 vp]
  have zx : s.z2 < s.X := by
    by_contra! no
    have tx : s.x ≤ s.T := by
      linarith only [r.eqT, r.eqX0, mul_le_mul_of_nonneg_left no r.b0, mul_nonneg r.ell0 vp]
    linarith only [gap, no, mul_nonneg r.g0 (sub_nonneg.mpr tx)]
  have xt : 0 < s.T - s.x := by
    apply pos_of_mul_pos_right _ r.d0
    linarith only [bad, hy, r.eqY2, mul_lt_mul_of_pos_left zx hf]
  linarith only [bad, hy, r.eqY2, mul_lt_mul_of_pos_left gap hf, mul_lt_mul_of_pos_right fg xt]

end Law

open Lean Elab Command in
run_cmd do
  for decl in #[``Law.middle_terms, ``Law.compensate, ``Law.product, ``Law.beta_pos,
      ``Law.M2_neg] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nine1844

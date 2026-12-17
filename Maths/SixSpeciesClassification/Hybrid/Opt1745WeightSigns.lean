import Maths.SixSpeciesClassification.Hybrid.Opt1745Ratio

/-! Consequences of the two losses of species 0 at masks 38 and 56. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745.Weight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

/-- Quantities used to compare species 0, 1, 2, 4 and 5. They are defined even
when one or both of 28 and 29 are omitted. -/
structure Signs (p : Params) (x : ℕ → Pop) : Prop where
  u : 0 < p.a05
  X : x 38 5 < 0
  Y : x 38 2 < 0
  t : 0 < x 38 1
  tq : x 38 1 ≤ x 35 1
  q : x 35 1 < 1
  Z : x 56 5 < 0
  HC : p.a42 < p.a41
  gain38 : 0 < p.G (x 38) 4
  gain35 : p.a25*(-x 38 5) < p.G (x 35) 2
  loss56 : -p.G (x 56) 2 < p.a25*(-x 56 5)
  row56 : 1 - p.a15*x 56 5 ≤ p.G (x 56) 1

private theorem at56 (h : Faces p w x) (l56 : p.G (x 56) 0 < 0) :
    x 56 5 < 0 ∧ p.a42 < p.a41 ∧ 1 - p.a15*x 56 5 ≤ p.G (x 56) 1 := by
  have a0 := h.absent 56 (by decide +kernel) 0 rfl
  have a1 := h.absent 56 (by decide +kernel) 1 rfl
  have a2 := h.absent 56 (by decide +kernel) 2 rfl
  have r3 : p.g3 (x 56) = 0 := h.resident 56 (by decide +kernel) 3 rfl
  have r4 : p.g4 (x 56) = 0 := h.resident 56 (by decide +kernel) 4 rfl
  have r5 : p.g5 (x 56) = 0 := h.resident 56 (by decide +kernel) 5 rfl
  rw [Params.g3] at r3
  rw [Params.g4, a1, a2] at r4
  rw [Params.g5, a0, a2] at r5
  change p.g0 (x 56) < 0 at l56
  rw [Params.g0, a0] at l56
  have Z : x 56 5 < 0 := by
    apply lt_of_mul_lt_mul_left _ p.h05
    linarith only [l56]
  have e4 : x 56 4 < 0 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (mul_nonneg p.h53 p.h34) p.h54)
    linarith only [Z, r5, congrArg (fun v => p.a53*v) r3, p.h50, p.h52]
  have e3 : x 56 3 ≤ 0 := by
    linarith only [r3, mul_nonpos_of_nonneg_of_nonpos p.h34 e4.le]
  refine ⟨Z, ?_, ?_⟩
  · linarith only [r4, e4, mul_nonpos_of_nonneg_of_nonpos p.h43 e3]
  · change _ ≤ p.g1 (x 56)
    rw [Params.g1, a1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos p.h13 e3,
      mul_nonpos_of_nonneg_of_nonpos p.h14 e4.le]

theorem signs (h : Faces p w x) (b : 0 < w 35)
    (l38 : p.G (x 38) 0 < 0) (l56 : p.G (x 56) 0 < 0) : Signs p x := by
  obtain ⟨Z, HC, row56⟩ := at56 h l56
  obtain ⟨nn35, _, _⟩ := bounds35 h
  have a0 := h.absent 38 (by decide +kernel) 0 rfl
  have a3 := h.absent 38 (by decide +kernel) 3 rfl
  have a4 := h.absent 38 (by decide +kernel) 4 rfl
  have r1 : p.g1 (x 38) = 0 := h.resident 38 (by decide +kernel) 1 rfl
  have r2 : p.g2 (x 38) = 0 := h.resident 38 (by decide +kernel) 2 rfl
  have r5 : p.g5 (x 38) = 0 := h.resident 38 (by decide +kernel) 5 rfl
  rw [Params.g1, a3, a4] at r1
  rw [Params.g2, a0] at r2
  rw [Params.g5, a0, a3, a4] at r5
  change p.g0 (x 38) < 0 at l38
  rw [Params.g0, a0] at l38
  have X : x 38 5 < 0 := by
    apply lt_of_mul_lt_mul_left _ p.h05
    linarith only [l38]
  have Y : x 38 2 < 0 := by
    apply lt_of_mul_lt_mul_left _ p.h52
    linarith only [r5, X, p.h50, p.h53, p.h54]
  have At : p.a20 + p.a25*(-x 38 5) < p.a21*x 38 1 := by linarith only [Y, r2]
  have A : p.a20 < p.a21*x 38 1 := by
    linarith only [At, mul_nonneg p.h25 (neg_nonneg.mpr X.le)]
  have t := pos_of_mul_pos_right (p.h20.trans_lt A) p.h21
  have tq : x 38 1 ≤ x 35 1 := by
    have eq : p.g1 (x 35) = 0 := h.resident 35 (by decide +kernel) 1 rfl
    rw [Params.g1, h.absent 35 (by decide +kernel) 3 rfl,
      h.absent 35 (by decide +kernel) 4 rfl] at eq
    linarith only [r1, eq, mul_le_mul_of_nonneg_left (X.le.trans nn35) p.h15]
  have q := h.feasible 35 (by decide +kernel) b 1 rfl
  refine ⟨?_, X, Y, t, tq, q, Z, HC, ?_, ?_, ?_, row56⟩
  · rcases p.h05.eq_or_lt with z | u
    · rw [← z, zero_mul] at l38
      linarith only [l38]
    · exact u
  · change 0 < p.g4 (x 38)
    rw [Params.g4, a3, a4]
    linarith only [mul_nonneg p.h41 t.le, mul_nonpos_of_nonneg_of_nonpos p.h42 Y.le, p.h43]
  · have eq : p.g0 (x 35) = 0 := h.resident 35 (by decide +kernel) 0 rfl
    rw [Params.g0] at eq
    have e0 : x 35 0 ≤ 0 := by linarith only [eq, mul_nonneg p.h05 nn35]
    change _ < p.g2 (x 35)
    rw [Params.g2, h.absent 35 (by decide +kernel) 2 rfl]
    linarith only [At, p.h20, mul_le_mul_of_nonneg_left tq p.h21,
      mul_nonpos_of_nonneg_of_nonpos p.h20 e0, mul_nonneg p.h25 nn35]
  · change -p.g2 (x 56) < _
    rw [Params.g2, h.absent 56 (by decide +kernel) 2 rfl,
      h.absent 56 (by decide +kernel) 0 rfl, h.absent 56 (by decide +kernel) 1 rfl]
    linarith only [A, mul_le_mul_of_nonneg_left (tq.trans q.le) p.h21]

/-- Comparing the second row at 28 and 38 also gives the gain bound at 28. -/
theorem bounds28 (h : Faces p w x) (s : Signs p x) :
    1 - p.a15 ≤ p.G (x 28) 1 ∧ p.a52*p.a21*(1 - x 38 1) ≤ p.G (x 28) 5 := by
  have a0 := h.absent 28 (by decide +kernel) 0 rfl
  have a1 := h.absent 28 (by decide +kernel) 1 rfl
  have a5 := h.absent 28 (by decide +kernel) 5 rfl
  have r2 : p.g2 (x 28) = 0 := h.resident 28 (by decide +kernel) 2 rfl
  have r3 : p.g3 (x 28) = 0 := h.resident 28 (by decide +kernel) 3 rfl
  have r4 : p.g4 (x 28) = 0 := h.resident 28 (by decide +kernel) 4 rfl
  rw [Params.g2, a0, a1, a5] at r2
  rw [Params.g3] at r3
  rw [Params.g4, a1] at r4
  have m2 : p.g2 (x 38) = 0 := h.resident 38 (by decide +kernel) 2 rfl
  have m5 : p.g5 (x 38) = 0 := h.resident 38 (by decide +kernel) 5 rfl
  have m0 := h.absent 38 (by decide +kernel) 0 rfl
  rw [Params.g2, m0] at m2
  rw [Params.g5, m0, h.absent 38 (by decide +kernel) 3 rfl,
    h.absent 38 (by decide +kernel) 4 rfl] at m5
  have bound : x 28 2 ≤ x 38 2 - p.a21*(1 - x 38 1) := by
    linarith only [m2, r2, p.h25, mul_nonpos_of_nonneg_of_nonpos p.h25 s.X.le]
  have e2 : x 28 2 ≤ 0 := by
    linarith only [bound, s.Y, mul_nonneg p.h21 (sub_nonneg.mpr (s.tq.trans s.q.le))]
  have e4 : x 28 4 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h43 p.h34))
    linarith only [r4, congrArg (fun v => p.a43*v) r3, p.h41,
      mul_nonpos_of_nonneg_of_nonpos p.h42 e2]
  have e3 : x 28 3 ≤ 0 := by
    linarith only [r3, mul_nonpos_of_nonneg_of_nonpos p.h34 e4]
  constructor
  · change _ ≤ p.g1 (x 28)
    rw [Params.g1, a1, a5]
    linarith only [mul_nonpos_of_nonneg_of_nonpos p.h13 e3,
      mul_nonpos_of_nonneg_of_nonpos p.h14 e4]
  · change _ ≤ p.g5 (x 28)
    rw [Params.g5, a0, a5]
    linarith only [mul_le_mul_of_nonneg_left bound p.h52, m5, s.X, p.h53, p.h54,
      mul_nonpos_of_nonneg_of_nonpos p.h53 e3, mul_nonpos_of_nonneg_of_nonpos p.h54 e4]

open Lean Elab Command in
run_cmd do
  for decl in #[``signs, ``bounds28] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745.Weight

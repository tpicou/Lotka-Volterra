import Maths.SixSpeciesClassification.Hybrid.Opt1745Faces

/-! A bound for the loss at 22 relative to the gain at 29, shared by both weight arguments. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745.Weight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

/-- These inequalities use the resident equations at 29 even when its weight vanishes. -/
theorem bounds29 (h : Faces p w x) :
    1 - p.a15 ≤ p.G (x 29) 1 ∧
    1 + p.a50*p.a05 + p.a52*p.a21 ≤ p.G (x 29) 5 := by
  have r0 : p.g0 (x 29) = 0 := h.resident 29 (by decide +kernel) 0 rfl
  have r2 : p.g2 (x 29) = 0 := h.resident 29 (by decide +kernel) 2 rfl
  have r3 : p.g3 (x 29) = 0 := h.resident 29 (by decide +kernel) 3 rfl
  have r4 : p.g4 (x 29) = 0 := h.resident 29 (by decide +kernel) 4 rfl
  have a1 := h.absent 29 (by decide +kernel) 1 rfl
  have a5 := h.absent 29 (by decide +kernel) 5 rfl
  rw [Params.g0, a5, mul_one] at r0
  rw [Params.g2, a1, a5] at r2
  rw [Params.g3] at r3
  rw [Params.g4, a1] at r4
  have e0 : x 29 0 = -p.a05 := by linarith only [r0]
  have e2 : x 29 2 ≤ -p.a21 := by
    rw [e0] at r2
    linarith only [r2, mul_nonneg p.h20 p.h05, p.h25]
  have e4 : x 29 4 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h43 p.h34))
    linarith only [r4, congrArg (fun v => p.a43*v) r3, p.h41,
      mul_nonpos_of_nonneg_of_nonpos p.h42 (e2.trans (neg_nonpos.mpr p.h21))]
  have e3 : x 29 3 ≤ 0 := by
    linarith only [r3, mul_nonpos_of_nonneg_of_nonpos p.h34 e4]
  constructor
  · change 1 - p.a15 ≤ p.g1 (x 29)
    rw [Params.g1, a1, a5]
    linarith only [mul_nonpos_of_nonneg_of_nonpos p.h13 e3,
      mul_nonpos_of_nonneg_of_nonpos p.h14 e4]
  · change _ ≤ p.g5 (x 29)
    rw [Params.g5, a5, e0]
    linarith only [mul_le_mul_of_nonneg_left e2 p.h52,
      mul_nonpos_of_nonneg_of_nonpos p.h53 e3, mul_nonpos_of_nonneg_of_nonpos p.h54 e4]

theorem bounds35 (h : Faces p w x) :
    0 ≤ x 35 5 ∧ p.a15*x 35 5 ≤ x 35 1 ∧
      (1 + p.a50*p.a05)*x 35 5 = p.a52 + p.a53 + p.a54 := by
  have r0 : p.g0 (x 35) = 0 := h.resident 35 (by decide +kernel) 0 rfl
  have r1 : p.g1 (x 35) = 0 := h.resident 35 (by decide +kernel) 1 rfl
  have r5 : p.g5 (x 35) = 0 := h.resident 35 (by decide +kernel) 5 rfl
  have a3 := h.absent 35 (by decide +kernel) 3 rfl
  have a4 := h.absent 35 (by decide +kernel) 4 rfl
  rw [Params.g0] at r0
  rw [Params.g1, a3, a4] at r1
  rw [Params.g5, h.absent 35 (by decide +kernel) 2 rfl, a3, a4] at r5
  have eq : (1 + p.a50*p.a05)*x 35 5 = p.a52 + p.a53 + p.a54 := by
    linarith only [r5, congrArg (fun v => p.a50*v) r0]
  refine ⟨?_, ?_, eq⟩
  · apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h50 p.h05))
    rw [eq]
    exact add_nonneg (add_nonneg p.h52 p.h53) p.h54
  · linarith only [r1, p.h13, p.h14]

/-- The upper bound on L/g₅²⁹ with denominators cleared. -/
theorem ratio (h : Faces p w x) (a : 0 < w 22) (b : 0 < w 35)
    (hu : 0 < p.a05) (hb : 1 < p.a15) :
    p.a05*p.a15*(-p.G (x 22) 5) ≤ (p.a15+p.a05)*p.G (x 29) 5 := by
  have r1 : p.g1 (x 22) = 0 := h.resident 22 (by decide +kernel) 1 rfl
  have a3 := h.absent 22 (by decide +kernel) 3 rfl
  have a5 := h.absent 22 (by decide +kernel) 5 rfl
  rw [Params.g1, a3, a5] at r1
  have e4 : x 22 4 < 0 := by
    apply lt_of_mul_lt_mul_left _ p.h14
    linarith only [r1, h.feasible 22 (by decide +kernel) a 1 rfl, p.h13, hb]
  have loss : -p.G (x 22) 5 ≤ p.a50 + (p.a52 + p.a53 + p.a54) := by
    change -p.g5 (x 22) ≤ _
    rw [Params.g5, h.absent 22 (by decide +kernel) 0 rfl, a3, a5]
    linarith only [mul_le_mul_of_nonneg_left (h.feasible 22 (by decide +kernel) a 2 rfl).le p.h52,
      mul_nonpos_of_nonneg_of_nonpos p.h54 e4.le, p.h54]
  have gain : 1 + p.a50*p.a05 ≤ p.G (x 29) 5 := by
    linarith only [(bounds29 h).2, mul_nonneg p.h52 p.h21]
  obtain ⟨_, low, eq⟩ := bounds35 h
  have bound : p.a15*(p.a52 + p.a53 + p.a54) ≤ p.G (x 29) 5 := by
    apply le_trans _ gain
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left
      (low.trans (h.feasible 35 (by decide +kernel) b 1 rfl).le)
      (add_nonneg zero_le_one (mul_nonneg p.h50 p.h05))]
  linarith only [mul_le_mul_of_nonneg_left loss (mul_nonneg hu.le p.h15),
    mul_le_mul_of_nonneg_left bound hu.le, mul_le_mul_of_nonneg_left gain p.h15, p.h15]

open Lean Elab Command in
run_cmd do
  for decl in #[``bounds29, ``bounds35, ``ratio] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745.Weight

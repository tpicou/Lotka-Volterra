import Maths.SixSpeciesClassification.Hybrid.Opt740Faces

/-! Two gains, two identities and a one-way comparison for point 740.
The two unconditional gains use the formal equations alone. The comparison
uses strict feasibility on the occupied face 42. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt740
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.shared4 (h : Faces p w x) :
    x 22 4 = x 18 4 ∧ 0 ≤ x 18 4 := by
  have r18_1 : p.g1 (x 18) = 0 := h.resident 18 (by decide +kernel) 1 rfl
  rw [Params.g1] at r18_1
  have r18_4 : p.g4 (x 18) = 0 := h.resident 18 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 18 (by decide +kernel) 3 rfl,h.absent 18 (by decide +kernel) 5 rfl] at r18_4
  have r22_1 : p.g1 (x 22) = 0 := h.resident 22 (by decide +kernel) 1 rfl
  rw [Params.g1] at r22_1
  have r22_4 : p.g4 (x 22) = 0 := h.resident 22 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 22 (by decide +kernel) 3 rfl,h.absent 22 (by decide +kernel) 5 rfl] at r22_4
  have pos : 0 < 1 + p.a41*p.a14 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h41 p.h14)
  have eq18 : (1+p.a41*p.a14)*x 18 4 = p.a43+p.a45 := by
    linarith only [r18_4,congrArg (p.a41 * ·) r18_1]
  have eq22 : (1+p.a41*p.a14)*x 22 4 = p.a43+p.a45 := by
    linarith only [r22_4,congrArg (p.a41 * ·) r22_1]
  refine ⟨mul_left_cancel₀ pos.ne' (eq22.trans eq18.symm),?_⟩
  apply nonneg_of_mul_nonneg_right _ pos
  rw [eq18]
  exact add_nonneg p.h43 p.h45

theorem Faces.x22_2_nonpos (h : Faces p w x) : x 22 2 ≤ 0 := by
  have r22_2 : p.g2 (x 22) = 0 := h.resident 22 (by decide +kernel) 2 rfl
  rw [Params.g2,h.absent 22 (by decide +kernel) 0 rfl,h.absent 22 (by decide +kernel) 5 rfl] at r22_2
  rw [h.shared4.1] at r22_2
  have r22_1 : p.g1 (x 22) = 0 := h.resident 22 (by decide +kernel) 1 rfl
  rw [Params.g1,h.shared4.1] at r22_1
  have n : x 22 1 ≤ 0 := by linarith only [r22_1,mul_nonneg p.h14 h.shared4.2]
  linarith only [r22_2,p.h20,p.h25,mul_nonneg p.h24 h.shared4.2,
    mul_nonpos_of_nonneg_of_nonpos p.h21 n]

theorem Faces.a1 (h : Faces p w x) : 0 < w 18 → 0 < p.G (x 18) 2 := by
  intro _
  change 0 < p.g2 (x 18)
  rw [Params.g2,
    h.absent 18 (by decide +kernel) 2 rfl,
    h.absent 18 (by decide +kernel) 0 rfl,
    h.absent 18 (by decide +kernel) 5 rfl]
  have r18_1 : p.g1 (x 18) = 0 := h.resident 18 (by decide +kernel) 1 rfl
  rw [Params.g1] at r18_1
  have n : x 18 1 ≤ 0 := by linarith only [r18_1,mul_nonneg p.h14 h.shared4.2]
  linarith only [p.h20,p.h25,mul_nonneg p.h24 h.shared4.2,
    mul_nonpos_of_nonneg_of_nonpos p.h21 n]

theorem Faces.a2 (h : Faces p w x) : 0 < w 22 → 0 < p.G (x 22) 5 := by
  intro _
  change 0 < p.g5 (x 22)
  rw [Params.g5,h.absent 22 (by decide +kernel) 5 rfl,h.absent 22 (by decide +kernel) 3 rfl]
  rw [h.shared4.1]
  linarith only [mul_nonpos_of_nonneg_of_nonpos p.h52 h.x22_2_nonpos,p.h53,
    mul_nonneg p.h54 h.shared4.2]

theorem Faces.id1 (h : Faces p w x) :
    0 < w 18 → 0 < w 22 → p.G (x 18) 3 = p.G (x 22) 3 := by
  intro _ _
  change p.g3 (x 18) = p.g3 (x 22)
  rw [Params.g3,Params.g3,h.absent 18 (by decide +kernel) 3 rfl,
    h.absent 22 (by decide +kernel) 3 rfl,h.absent 18 (by decide +kernel) 5 rfl,
    h.absent 22 (by decide +kernel) 5 rfl]

theorem Faces.id2 (h : Faces p w x) :
    0 < w 40 → 0 < w 42 → p.G (x 40) 0 = p.G (x 42) 0 := by
  intro _ _
  change p.g0 (x 40) = p.g0 (x 42)
  rw [Params.g0,Params.g0,h.absent 40 (by decide +kernel) 0 rfl,
    h.absent 42 (by decide +kernel) 0 rfl,h.absent 40 (by decide +kernel) 2 rfl,
    h.absent 42 (by decide +kernel) 2 rfl,h.absent 40 (by decide +kernel) 4 rfl,
    h.absent 42 (by decide +kernel) 4 rfl]

theorem Faces.id3 (h : Faces p w x) :
    0 < w 40 → 0 < w 42 → 0 < p.G (x 40) 2 → 0 < p.G (x 42) 2 := by
  intro _ w42 g
  have r40_3 : p.g3 (x 40) = 0 := h.resident 40 (by decide +kernel) 3 rfl
  rw [Params.g3] at r40_3
  have r40_5 : p.g5 (x 40) = 0 := h.resident 40 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 40 (by decide +kernel) 2 rfl,h.absent 40 (by decide +kernel) 4 rfl] at r40_5
  have r42_3 : p.g3 (x 42) = 0 := h.resident 42 (by decide +kernel) 3 rfl
  rw [Params.g3] at r42_3
  have r42_5 : p.g5 (x 42) = 0 := h.resident 42 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 42 (by decide +kernel) 2 rfl,h.absent 42 (by decide +kernel) 4 rfl] at r42_5
  have pos : 0 < 1 + p.a53*p.a35 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h53 p.h35)
  have eq : x 40 5 = x 42 5 := by
    apply mul_left_cancel₀ pos.ne'
    linarith only [r40_5,r42_5,congrArg (p.a53 * ·) r40_3,congrArg (p.a53 * ·) r42_3]
  change 0 < p.g2 (x 40) at g
  rw [Params.g2,h.absent 40 (by decide +kernel) 2 rfl,h.absent 40 (by decide +kernel) 0 rfl,
    h.absent 40 (by decide +kernel) 4 rfl,h.absent 40 (by decide +kernel) 1 rfl,eq] at g
  change 0 < p.g2 (x 42)
  rw [Params.g2,h.absent 42 (by decide +kernel) 2 rfl,h.absent 42 (by decide +kernel) 0 rfl,
    h.absent 42 (by decide +kernel) 4 rfl]
  linarith only [g,mul_le_mul_of_nonneg_left (h.feasible 42 (by decide +kernel) w42 1 rfl).le p.h21]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.shared4, ``Faces.x22_2_nonpos, ``Faces.a1, ``Faces.a2, ``Faces.id1, ``Faces.id2, ``Faces.id3] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt740

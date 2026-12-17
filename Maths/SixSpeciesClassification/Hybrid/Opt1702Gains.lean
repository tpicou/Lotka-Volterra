import Maths.SixSpeciesClassification.Hybrid.Opt1702Faces

/-! Three gains and three identities for formal resident equations.
The gains hold even without occupancy. The weak coefficients never
appear in denominators. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1702
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.shared4 (h : Faces p w x) :
    x 22 4 = x 18 4 ∧ 0 ≤ x 18 4 := by
  have r18_1 : p.g1 (x 18) = 0 := h.resident 18 (by decide +kernel) 1 rfl
  rw [Params.g1,h.absent 18 (by decide +kernel) 3 rfl,h.absent 18 (by decide +kernel) 5 rfl] at r18_1
  have r18_4 : p.g4 (x 18) = 0 := h.resident 18 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 18 (by decide +kernel) 3 rfl,h.absent 18 (by decide +kernel) 5 rfl] at r18_4
  have r22_1 : p.g1 (x 22) = 0 := h.resident 22 (by decide +kernel) 1 rfl
  rw [Params.g1,h.absent 22 (by decide +kernel) 3 rfl,h.absent 22 (by decide +kernel) 5 rfl] at r22_1
  have r22_4 : p.g4 (x 22) = 0 := h.resident 22 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 22 (by decide +kernel) 3 rfl,h.absent 22 (by decide +kernel) 5 rfl] at r22_4
  have pos : 0 < 1 + p.a41*p.a14 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h41 p.h14)
  have eq18 : (1+p.a41*p.a14)*x 18 4 = p.a41*(p.a13+p.a15)+p.a43+p.a45 := by
    linarith only [r18_4,congrArg (p.a41 * ·) r18_1]
  have eq22 : (1+p.a41*p.a14)*x 22 4 = p.a41*(p.a13+p.a15)+p.a43+p.a45 := by
    linarith only [r22_4,congrArg (p.a41 * ·) r22_1]
  refine ⟨mul_left_cancel₀ pos.ne' (eq22.trans eq18.symm),?_⟩
  apply nonneg_of_mul_nonneg_right _ pos
  rw [eq18]
  exact add_nonneg (add_nonneg (mul_nonneg p.h41 (add_nonneg p.h13 p.h15)) p.h43) p.h45

theorem Faces.x22_2_nonpos (h : Faces p w x) : x 22 2 ≤ 0 := by
  have r22_2 : p.g2 (x 22) = 0 := h.resident 22 (by decide +kernel) 2 rfl
  rw [Params.g2,h.absent 22 (by decide +kernel) 0 rfl,h.absent 22 (by decide +kernel) 5 rfl] at r22_2
  rw [h.shared4.1] at r22_2
  linarith only [r22_2,p.h20,p.h25,mul_nonneg p.h24 h.shared4.2]

theorem Faces.x52_5_nonpos (h : Faces p w x) : x 52 5 ≤ 0 := by
  by_contra hn
  have v : 0 < x 52 5 := lt_of_not_ge hn
  have r52_4 : p.g4 (x 52) = 0 := h.resident 52 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 52 (by decide +kernel) 1 rfl,h.absent 52 (by decide +kernel) 3 rfl] at r52_4
  have r52_2 : p.g2 (x 52) = 0 := h.resident 52 (by decide +kernel) 2 rfl
  rw [Params.g2,h.absent 52 (by decide +kernel) 0 rfl] at r52_2
  have r52_5 : p.g5 (x 52) = 0 := h.resident 52 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 52 (by decide +kernel) 3 rfl] at r52_5
  have y : 0 ≤ x 52 4 := by
    linarith only [r52_4,p.h41,p.h43,mul_nonneg p.h45 v.le]
  have z : x 52 2 ≤ 0 := by
    linarith only [r52_2,p.h20,mul_nonneg p.h24 y,mul_nonneg p.h25 v.le]
  linarith only [r52_5,v,mul_nonpos_of_nonneg_of_nonpos p.h52 z,p.h53,mul_nonneg p.h54 y]

theorem Faces.a1 (h : Faces p w x) : 0 < w 18 → 0 < p.G (x 18) 2 := by
  intro _
  change 0 < p.g2 (x 18)
  rw [Params.g2,
    h.absent 18 (by decide +kernel) 2 rfl,
    h.absent 18 (by decide +kernel) 0 rfl,
    h.absent 18 (by decide +kernel) 5 rfl]
  linarith only [p.h20,p.h25,mul_nonneg p.h24 h.shared4.2]

theorem Faces.a2 (h : Faces p w x) : 0 < w 22 → 0 < p.G (x 22) 5 := by
  intro _
  change 0 < p.g5 (x 22)
  rw [Params.g5,h.absent 22 (by decide +kernel) 5 rfl,h.absent 22 (by decide +kernel) 3 rfl]
  rw [h.shared4.1]
  linarith only [mul_nonpos_of_nonneg_of_nonpos p.h52 h.x22_2_nonpos,p.h53,
    mul_nonneg p.h54 h.shared4.2]

theorem Faces.a3 (h : Faces p w x) : 0 < w 52 → 0 < p.G (x 52) 3 := by
  intro _
  change 0 < p.g3 (x 52)
  rw [Params.g3,h.absent 52 (by decide +kernel) 3 rfl]
  linarith only [mul_nonpos_of_nonneg_of_nonpos p.h35 h.x52_5_nonpos]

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
    0 < w 40 → 0 < w 42 → p.G (x 40) 2 = p.G (x 42) 2 := by
  intro _ _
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
  change p.g2 (x 40) = p.g2 (x 42)
  rw [Params.g2,Params.g2,h.absent 40 (by decide +kernel) 2 rfl,
    h.absent 42 (by decide +kernel) 2 rfl,h.absent 40 (by decide +kernel) 0 rfl,
    h.absent 42 (by decide +kernel) 0 rfl,h.absent 40 (by decide +kernel) 4 rfl,
    h.absent 42 (by decide +kernel) 4 rfl,eq]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.shared4, ``Faces.x22_2_nonpos, ``Faces.x52_5_nonpos, ``Faces.a1, ``Faces.a2, ``Faces.a3, ``Faces.id1, ``Faces.id2, ``Faces.id3] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1702

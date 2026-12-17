import Maths.SixSpeciesClassification.Hybrid.Opt1702Gains

/-! Eight feasible-face comparisons. All feedback magnitudes may vanish.
Comparisons use the strict resident bound only at positive mass. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1702
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.c49 (h : Faces p w x) (w49 : 0 < w 49) (g : p.G (x 18) 5 ≤ 0) :
    x 18 4 < x 49 4 := by
  have r49_5 : p.g5 (x 49) = 0 := h.resident 49 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 49 (by decide +kernel) 2 rfl,h.absent 49 (by decide +kernel) 3 rfl] at r49_5
  change p.g5 (x 18) ≤ 0 at g
  rw [Params.g5,
    h.absent 18 (by decide +kernel) 5 rfl,
    h.absent 18 (by decide +kernel) 2 rfl,
    h.absent 18 (by decide +kernel) 3 rfl] at g
  apply lt_of_mul_lt_mul_left _ p.h54
  linarith only [r49_5,g,h.feasible 49 (by decide +kernel) w49 5 rfl]

theorem Faces.f1 (h : Faces p w x) :
    0 < w 18 → 0 < w 49 → 0 < p.G (x 18) 0 ∨ 0 < p.G (x 18) 5 := by
  intro _ w49
  apply or_iff_not_imp_right.mpr
  intro hn
  have e := h.c49 w49 (le_of_not_gt hn)
  have r49_0 : p.g0 (x 49) = 0 := h.resident 49 (by decide +kernel) 0 rfl
  rw [Params.g0,h.absent 49 (by decide +kernel) 2 rfl] at r49_0
  change 0 < p.g0 (x 18)
  rw [Params.g0,h.absent 18 (by decide +kernel) 0 rfl,h.absent 18 (by decide +kernel) 2 rfl]
  linarith only [r49_0,h.feasible 49 (by decide +kernel) w49 0 rfl,mul_le_mul_of_nonneg_left e.le p.h04]

theorem Faces.f2 (h : Faces p w x) :
    0 < w 18 → 0 < w 49 → 0 < p.G (x 18) 5 ∨ 0 < p.G (x 49) 1 := by
  intro w18 w49
  apply or_iff_not_imp_left.mpr
  intro hn
  have e := h.c49 w49 (le_of_not_gt hn)
  have r18_1 : p.g1 (x 18) = 0 := h.resident 18 (by decide +kernel) 1 rfl
  rw [Params.g1,h.absent 18 (by decide +kernel) 3 rfl,h.absent 18 (by decide +kernel) 5 rfl] at r18_1
  change 0 < p.g1 (x 49)
  rw [Params.g1,h.absent 49 (by decide +kernel) 1 rfl,h.absent 49 (by decide +kernel) 3 rfl]
  linarith only [r18_1,h.feasible 18 (by decide +kernel) w18 1 rfl,mul_le_mul_of_nonneg_left e.le p.h14,
    mul_le_mul_of_nonneg_left (h.feasible 49 (by decide +kernel) w49 5 rfl).le p.h15]

theorem Faces.f3 (h : Faces p w x) :
    0 < w 18 → 0 < w 22 → 0 < w 49 → 0 < p.G (x 18) 5 ∨ 0 < p.G (x 22) 0 := by
  intro _ _ w49
  apply or_iff_not_imp_left.mpr
  intro hn
  have e := h.c49 w49 (le_of_not_gt hn)
  have r49_0 : p.g0 (x 49) = 0 := h.resident 49 (by decide +kernel) 0 rfl
  rw [Params.g0,h.absent 49 (by decide +kernel) 2 rfl] at r49_0
  change 0 < p.g0 (x 22)
  rw [Params.g0,h.absent 22 (by decide +kernel) 0 rfl]
  rw [h.shared4.1]
  linarith only [r49_0,h.feasible 49 (by decide +kernel) w49 0 rfl,p.h02,
    mul_nonpos_of_nonneg_of_nonpos p.h02 h.x22_2_nonpos,mul_le_mul_of_nonneg_left e.le p.h04]

theorem Faces.f4 (h : Faces p w x) :
    0 < w 40 → 0 < w 52 → 0 < p.G (x 40) 2 ∨ 0 < p.G (x 40) 4 := by
  intro w40 w52
  apply or_iff_not_imp_right.mpr
  intro hn
  have g := le_of_not_gt hn
  change p.g4 (x 40) ≤ 0 at g
  rw [Params.g4,h.absent 40 (by decide +kernel) 4 rfl,h.absent 40 (by decide +kernel) 1 rfl] at g
  have r52_4 : p.g4 (x 52) = 0 := h.resident 52 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 52 (by decide +kernel) 1 rfl,h.absent 52 (by decide +kernel) 3 rfl] at r52_4
  have r52_2 : p.g2 (x 52) = 0 := h.resident 52 (by decide +kernel) 2 rfl
  rw [Params.g2,h.absent 52 (by decide +kernel) 0 rfl] at r52_2
  have e : x 52 5 < x 40 5 := by
    apply lt_of_mul_lt_mul_left _ p.h45
    linarith only [r52_4,g,h.feasible 52 (by decide +kernel) w52 4 rfl,
      mul_le_mul_of_nonneg_left (h.feasible 40 (by decide +kernel) w40 3 rfl).le p.h43]
  change 0 < p.g2 (x 40)
  rw [Params.g2,
    h.absent 40 (by decide +kernel) 2 rfl,
    h.absent 40 (by decide +kernel) 0 rfl,
    h.absent 40 (by decide +kernel) 4 rfl]
  linarith only [r52_2,h.feasible 52 (by decide +kernel) w52 2 rfl,mul_le_mul_of_nonneg_left e.le p.h25,
    mul_le_mul_of_nonneg_left (h.feasible 52 (by decide +kernel) w52 4 rfl).le p.h24]

theorem Faces.f5 (h : Faces p w x) :
    0 < w 42 → 0 < w 49 → 0 < p.G (x 42) 4 ∨ 0 < p.G (x 49) 3 := by
  intro w42 w49
  apply or_iff_not_imp_right.mpr
  intro hn
  have g := le_of_not_gt hn
  change p.g3 (x 49) ≤ 0 at g
  rw [Params.g3,h.absent 49 (by decide +kernel) 3 rfl] at g
  have r49_4 : p.g4 (x 49) = 0 := h.resident 49 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 49 (by decide +kernel) 1 rfl,h.absent 49 (by decide +kernel) 3 rfl] at r49_4
  have r42_3 : p.g3 (x 42) = 0 := h.resident 42 (by decide +kernel) 3 rfl
  rw [Params.g3] at r42_3
  have e : x 42 5 < x 49 5 := by
    apply lt_of_mul_lt_mul_left _ p.h35
    linarith only [r42_3,g,h.feasible 42 (by decide +kernel) w42 3 rfl]
  change 0 < p.g4 (x 42)
  rw [Params.g4,h.absent 42 (by decide +kernel) 4 rfl]
  linarith only [r49_4,h.feasible 49 (by decide +kernel) w49 4 rfl,mul_le_mul_of_nonneg_left e.le p.h45,
    mul_le_mul_of_nonneg_left (h.feasible 42 (by decide +kernel) w42 1 rfl).le p.h41,
    mul_le_mul_of_nonneg_left (h.feasible 42 (by decide +kernel) w42 3 rfl).le p.h43]

theorem Faces.c50 (h : Faces p w x) (w50 : 0 < w 50) :
    x 50 4 ≤ x 49 4 ∧ x 49 5 ≤ x 50 5 := by
  have r49_4 : p.g4 (x 49) = 0 := h.resident 49 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 49 (by decide +kernel) 1 rfl,h.absent 49 (by decide +kernel) 3 rfl] at r49_4
  have r49_5 : p.g5 (x 49) = 0 := h.resident 49 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 49 (by decide +kernel) 2 rfl,h.absent 49 (by decide +kernel) 3 rfl] at r49_5
  have r50_4 : p.g4 (x 50) = 0 := h.resident 50 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 50 (by decide +kernel) 3 rfl] at r50_4
  have r50_5 : p.g5 (x 50) = 0 := h.resident 50 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 50 (by decide +kernel) 2 rfl,h.absent 50 (by decide +kernel) 3 rfl] at r50_5
  have e : x 50 4 ≤ x 49 4 := by
    by_contra hn
    have z := lt_of_not_ge hn
    have f : x 50 5 ≤ x 49 5 := by
      linarith only [r49_5,r50_5,mul_le_mul_of_nonneg_left z.le p.h54]
    linarith only [r49_4,r50_4,z,mul_le_mul_of_nonneg_left f p.h45,
      mul_le_mul_of_nonneg_left (h.feasible 50 (by decide +kernel) w50 1 rfl).le p.h41]
  exact ⟨e,by linarith only [r49_5,r50_5,mul_le_mul_of_nonneg_left e p.h54]⟩

theorem Faces.f6 (h : Faces p w x) :
    0 < w 49 → 0 < w 50 → 0 < p.G (x 49) 1 := by
  intro _ w50
  obtain ⟨e,f⟩ := h.c50 w50
  have r50_1 : p.g1 (x 50) = 0 := h.resident 50 (by decide +kernel) 1 rfl
  rw [Params.g1,h.absent 50 (by decide +kernel) 3 rfl] at r50_1
  change 0 < p.g1 (x 49)
  rw [Params.g1,h.absent 49 (by decide +kernel) 1 rfl,h.absent 49 (by decide +kernel) 3 rfl]
  linarith only [r50_1,h.feasible 50 (by decide +kernel) w50 1 rfl,
    mul_le_mul_of_nonneg_left e p.h14,mul_le_mul_of_nonneg_left f p.h15]

theorem Faces.f7 (h : Faces p w x) :
    0 < w 49 → 0 < w 50 → 0 < p.G (x 50) 0 := by
  intro w49 w50
  have r49_0 : p.g0 (x 49) = 0 := h.resident 49 (by decide +kernel) 0 rfl
  rw [Params.g0,h.absent 49 (by decide +kernel) 2 rfl] at r49_0
  change 0 < p.g0 (x 50)
  rw [Params.g0,h.absent 50 (by decide +kernel) 0 rfl,h.absent 50 (by decide +kernel) 2 rfl]
  linarith only [r49_0,h.feasible 49 (by decide +kernel) w49 0 rfl,
    mul_le_mul_of_nonneg_left (h.c50 w50).1 p.h04]

/-- On 56 a negative coordinate 4 forces a negative coordinate 5 by row 4,
which contradicts row 5. This argument uses only formal equations. -/
theorem Faces.x56_4_nonneg (h : Faces p w x) : 0 ≤ x 56 4 := by
  have r56_3 : p.g3 (x 56) = 0 := h.resident 56 (by decide +kernel) 3 rfl
  rw [Params.g3] at r56_3
  have r56_4 : p.g4 (x 56) = 0 := h.resident 56 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 56 (by decide +kernel) 1 rfl] at r56_4
  have r56_5 : p.g5 (x 56) = 0 := h.resident 56 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 56 (by decide +kernel) 2 rfl] at r56_5
  by_contra hn
  have y := lt_of_not_ge hn
  rcases le_or_gt 0 (x 56 5) with v|v
  · have t : 0 ≤ x 56 3 := by linarith only [r56_3,mul_nonneg p.h35 v]
    linarith only [r56_4,y,p.h41,mul_nonneg p.h43 t,mul_nonneg p.h45 v]
  · have t : x 56 3 ≤ 0 := by
      linarith only [r56_3,mul_nonpos_of_nonneg_of_nonpos p.h35 v.le]
    linarith only [r56_5,v,p.h52,mul_nonpos_of_nonneg_of_nonpos p.h53 t,
      mul_nonpos_of_nonneg_of_nonpos p.h54 y.le]

theorem Faces.f8 (h : Faces p w x) :
    0 < w 52 → 0 < w 56 → 0 < p.G (x 56) 2 := by
  intro w52 w56
  have r52_2 : p.g2 (x 52) = 0 := h.resident 52 (by decide +kernel) 2 rfl
  rw [Params.g2,h.absent 52 (by decide +kernel) 0 rfl] at r52_2
  have r52_4 : p.g4 (x 52) = 0 := h.resident 52 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 52 (by decide +kernel) 1 rfl,h.absent 52 (by decide +kernel) 3 rfl] at r52_4
  have r52_5 : p.g5 (x 52) = 0 := h.resident 52 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 52 (by decide +kernel) 3 rfl] at r52_5
  have r56_3 : p.g3 (x 56) = 0 := h.resident 56 (by decide +kernel) 3 rfl
  rw [Params.g3] at r56_3
  have r56_4 : p.g4 (x 56) = 0 := h.resident 56 (by decide +kernel) 4 rfl
  rw [Params.g4,h.absent 56 (by decide +kernel) 1 rfl] at r56_4
  have r56_5 : p.g5 (x 56) = 0 := h.resident 56 (by decide +kernel) 5 rfl
  rw [Params.g5,h.absent 56 (by decide +kernel) 2 rfl] at r56_5
  change 0 < p.g2 (x 56)
  rw [Params.g2,h.absent 56 (by decide +kernel) 2 rfl,h.absent 56 (by decide +kernel) 0 rfl]
  rcases le_total (p.a25*p.a54) p.a24 with low|high
  · have y := h.x56_4_nonneg
    rcases le_or_gt 0 (x 56 5) with v|v
    · linarith only [p.h20,mul_nonneg p.h24 y,mul_nonneg p.h25 v]
    · have t : x 56 3 ≤ 0 := by
        linarith only [r56_3,mul_nonpos_of_nonneg_of_nonpos p.h35 v.le]
      have d : 0 ≤ x 56 5 + p.a54*x 56 4 := by
        linarith only [r56_5,p.h52,mul_nonpos_of_nonneg_of_nonpos p.h53 t]
      linarith only [p.h20,mul_nonneg p.h25 d,mul_le_mul_of_nonneg_right low y]
  · have e4 : x 56 4-x 52 4 ≤ p.a45*(x 56 5-x 52 5) := by
      linarith only [r52_4,r56_4,mul_le_mul_of_nonneg_left (h.feasible 56 (by decide +kernel) w56 3 rfl).le p.h43]
    have e5 : 0 ≤ x 56 5-x 52 5 + p.a54*(x 56 4-x 52 4) := by
      linarith only [r52_5,r56_5,mul_le_mul_of_nonneg_left (h.feasible 56 (by decide +kernel) w56 3 rfl).le p.h53,
        mul_le_mul_of_nonneg_left (h.feasible 52 (by decide +kernel) w52 2 rfl).le p.h52]
    have v : 0 ≤ x 56 5-x 52 5 := by
      by_contra hn
      have z := lt_of_not_ge hn
      have y := e4.trans (mul_nonpos_of_nonneg_of_nonpos p.h45 z.le)
      linarith only [e5,z,mul_nonpos_of_nonneg_of_nonpos p.h54 y]
    rcases le_total 0 (x 56 4-x 52 4) with y|y
    · linarith only [r52_2,h.feasible 52 (by decide +kernel) w52 2 rfl,
        mul_nonneg p.h24 y,mul_nonneg p.h25 v]
    · linarith only [r52_2,h.feasible 52 (by decide +kernel) w52 2 rfl,
        mul_nonneg p.h25 e5,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr high) y]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.c49, ``Faces.f1, ``Faces.f2, ``Faces.f3, ``Faces.f4, ``Faces.f5, ``Faces.c50, ``Faces.f6, ``Faces.f7, ``Faces.x56_4_nonneg, ``Faces.f8] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1702

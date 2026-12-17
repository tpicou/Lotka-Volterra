import Maths.SixSpeciesClassification.Hybrid.Opt1745Equations

/-! Six gains and auxiliary sign bounds for the eight formal faces of point 1745. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.a1 (h : Faces p w x) (_ : 0 < w 22) : 0 < p.G (x 22) 0 := by
  rw [h.e22_0]
  exact add_pos_of_pos_of_nonneg one_pos p.h05

theorem Faces.a2 (h : Faces p w x) (_ : 0 < w 23) : 0 < p.G (x 23) 3 := by
  have u : x 23 0 ≤ 0 := by linarith only [h.r23_0,p.h05]
  have v : x 23 4 ≤ 0 := by
    by_contra! ht
    have y : 0 ≤ x 23 1 := by linarith only [h.r23_1,p.h13,p.h15,mul_nonneg p.h14 ht.le]
    have z : x 23 2 ≤ 0 := by
      linarith only [h.r23_2,p.h25,mul_nonpos_of_nonneg_of_nonpos p.h20 u,mul_nonneg p.h21 y]
    linarith only [h.r23_4,ht,p.h43,mul_nonneg p.h41 y,mul_nonpos_of_nonneg_of_nonpos p.h42 z]
  linarith only [h.e23_3,mul_nonpos_of_nonneg_of_nonpos p.h34 v]

theorem Faces.a3 (h : Faces p w x) (_ : 0 < w 28) : 0 < p.G (x 28) 0 := by
  rw [h.e28_0]
  exact add_pos_of_pos_of_nonneg one_pos p.h05

theorem Faces.bounds29 (h : Faces p w x) :
    1 - p.a15 ≤ p.G (x 29) 1 ∧ 1 + p.a50*p.a05 ≤ p.G (x 29) 5 := by
  have u : x 29 0 ≤ 0 := by linarith only [p.h05,h.r29_0]
  have v : x 29 2 ≤ 0 := by
    linarith only [h.r29_2,p.h21,p.h25,mul_nonpos_of_nonneg_of_nonpos p.h20 u]
  have z : x 29 4 ≤ 0 := by
    by_contra! gt
    have y : 0 ≤ x 29 3 := by linarith only [h.r29_3,mul_nonneg p.h34 gt.le]
    linarith only [h.r29_4,gt,p.h41,mul_nonneg p.h43 y,mul_nonpos_of_nonneg_of_nonpos p.h42 v]
  have y : x 29 3 ≤ 0 := by linarith only [h.r29_3,mul_nonpos_of_nonneg_of_nonpos p.h34 z]
  constructor
  · linarith only [h.e29_1,mul_nonpos_of_nonneg_of_nonpos p.h13 y,mul_nonpos_of_nonneg_of_nonpos p.h14 z]
  · linarith only [h.e29_5,congrArg (p.a50 * ·) h.r29_0,
      mul_nonpos_of_nonneg_of_nonpos p.h52 v,mul_nonpos_of_nonneg_of_nonpos p.h53 y,
      mul_nonpos_of_nonneg_of_nonpos p.h54 z]

theorem Faces.a4 (h : Faces p w x) (_ : 0 < w 29) : 0 < p.G (x 29) 5 :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h50 p.h05)) h.bounds29.2

theorem Faces.nonneg35 (h : Faces p w x) : 0 ≤ x 35 5 := by
  by_contra! neg
  have z : 0 ≤ x 35 0 := by
    linarith only [h.r35_0,mul_nonpos_of_nonneg_of_nonpos p.h05 neg.le]
  linarith only [neg,h.r35_5,mul_nonneg p.h50 z,p.h52,p.h53,p.h54]

theorem Faces.a5 (h : Faces p w x) (_ : 0 < w 35) : 0 < p.G (x 35) 2 := by
  have z : x 35 0 ≤ 0 := by linarith only [h.r35_0,mul_nonneg p.h05 h.nonneg35]
  have a : 0 ≤ x 35 1 := by linarith only [h.r35_1,p.h13,p.h14,mul_nonneg p.h15 h.nonneg35]
  linarith only [h.e35_2,mul_nonpos_of_nonneg_of_nonpos p.h20 z,mul_nonneg p.h21 a,
    mul_nonneg p.h25 h.nonneg35]

theorem Faces.nonneg58 (h : Faces p w x) : 0 ≤ x 58 5 := by
  by_contra! neg
  have y : x 58 4 < 0 := by
    by_contra! yy
    have z : 0 ≤ x 58 3 := by linarith only [h.r58_3,mul_nonneg p.h34 yy]
    linarith only [neg,h.r58_5,p.h50,p.h52,mul_nonneg p.h53 z,mul_nonneg p.h54 yy]
  have z : x 58 3 ≤ 0 := by linarith only [h.r58_3,mul_nonpos_of_nonneg_of_nonpos p.h34 y.le]
  have a : x 58 1 ≤ 0 := by
    linarith only [h.r58_1,mul_nonpos_of_nonneg_of_nonpos p.h13 z,
      mul_nonpos_of_nonneg_of_nonpos p.h14 y.le,mul_nonpos_of_nonneg_of_nonpos p.h15 neg.le]
  linarith only [h.r58_4,y,p.h42,mul_nonpos_of_nonneg_of_nonpos p.h41 a,
    mul_nonpos_of_nonneg_of_nonpos p.h43 z]

theorem Faces.a6 (h : Faces p w x) (_ : 0 < w 58) : 0 < p.G (x 58) 0 := by
  linarith only [h.e58_0,mul_nonneg p.h05 h.nonneg58]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.a1, ``Faces.a2, ``Faces.a3, ``Faces.bounds29, ``Faces.a4, ``Faces.nonneg35, ``Faces.a5, ``Faces.nonneg58, ``Faces.a6] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

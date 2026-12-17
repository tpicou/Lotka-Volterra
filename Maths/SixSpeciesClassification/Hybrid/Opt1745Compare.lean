import Maths.SixSpeciesClassification.Hybrid.Opt1745Gains

/-! Seven sign comparisons on occupied faces. Non-strict alternatives include zero growth. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.f1 (h : Faces p w x) (a : 0 < w 22) (_ : 0 < w 29) :
    0 < p.G (x 22) 3 ∨ 0 < p.G (x 29) 1 := by
  apply or_iff_not_imp_left.mpr
  intro ng
  have pos : 0 < x 22 4 := by
    by_contra! nn
    linarith only [h.e22_3,le_of_not_gt ng,mul_nonpos_of_nonneg_of_nonpos p.h34 nn]
  linarith only [h.bounds29.1,h.r22_1,h.feasible 22 (by decide +kernel) a 1 rfl,
    p.h13,mul_nonneg p.h14 pos.le]

theorem Faces.f2 (h : Faces p w x) (a : 0 < w 23) (b : 0 < w 35) :
    0 < p.G (x 23) 5 := by
  have t := h.feasible 35 (by decide +kernel) b 5 rfl
  have y := h.feasible 23 (by decide +kernel) a 2 rfl
  have z := h.feasible 23 (by decide +kernel) a 4 rfl
  have q : x 23 0 ≤ x 35 0 := by
    linarith only [h.r23_0,h.r35_0,mul_le_mul_of_nonneg_left t.le p.h05]
  linarith only [h.e23_5,h.r35_5,t,mul_le_mul_of_nonneg_left q p.h50,
    mul_le_mul_of_nonneg_left y.le p.h52,mul_le_mul_of_nonneg_left z.le p.h54]

theorem Faces.f3 (h : Faces p w x) (a : 0 < w 28) (b : 0 < w 56) :
    0 < p.G (x 28) 5 := by
  have y := h.feasible 28 (by decide +kernel) a 2 rfl
  have v : x 28 4 ≤ x 56 4 := by
    by_contra! gt
    have z : x 56 3 ≤ x 28 3 := by
      linarith only [h.r56_3,h.r28_3,mul_le_mul_of_nonneg_left gt.le p.h34]
    linarith only [h.r28_4,h.r56_4,gt,mul_le_mul_of_nonneg_left y.le p.h42,
      mul_le_mul_of_nonneg_left z p.h43]
  have t : x 28 3 ≤ x 56 3 := by
    linarith only [h.r28_3,h.r56_3,mul_le_mul_of_nonneg_left v p.h34]
  linarith only [h.e28_5,h.r56_5,h.feasible 56 (by decide +kernel) b 5 rfl,
    mul_le_mul_of_nonneg_left v p.h54,mul_le_mul_of_nonneg_left t p.h53,
    mul_le_mul_of_nonneg_left y.le p.h52]

theorem Faces.row38 (h : Faces p w x) (neg : x 38 5 < 0) :
    x 38 2 < 0 ∧ p.a20 < p.a21*x 38 1 ∧ 0 < x 38 1 ∧ 1 ≤ p.G (x 38) 4 := by
  have n : x 38 2 < 0 := by
    by_contra! z
    linarith only [h.r38_5,neg,p.h50,p.h53,p.h54,mul_nonneg p.h52 z]
  have t : p.a20 < p.a21*x 38 1 := by
    linarith only [h.r38_2,n,mul_nonpos_of_nonneg_of_nonpos p.h25 neg.le]
  have u := pos_of_mul_pos_right (p.h20.trans_lt t) p.h21
  refine ⟨n,t,u,?_⟩
  linarith only [h.e38_4,p.h43,mul_nonneg p.h41 u.le,mul_nonpos_of_nonneg_of_nonpos p.h42 n.le]

theorem Faces.low38 (h : Faces p w x) (ng : ¬ 0 < p.G (x 38) 0) :
    0 < p.a05 ∧ x 38 5 < 0 := by
  have a : p.a05*x 38 5 < 0 := by linarith only [le_of_not_gt ng,h.e38_0]
  have b : 0 < p.a05 := by
    rcases p.h05.eq_or_lt with hz|hp
    · rw [← hz,zero_mul] at a
      exact False.elim ((lt_irrefl _) a)
    · exact hp
  refine ⟨b,?_⟩
  by_contra! z
  exact a.not_ge (mul_nonneg p.h05 z)

theorem Faces.f4 (h : Faces p w x) (_ : 0 < w 38) :
    0 < p.G (x 38) 0 ∨ 0 < p.G (x 38) 4 := by
  apply or_iff_not_imp_left.mpr
  intro ng
  exact zero_lt_one.trans_le (h.row38 (h.low38 ng).2).2.2.2

theorem Faces.f5 (h : Faces p w x) (a : 0 < w 38) (_ : 0 < w 56) :
    0 < p.G (x 38) 0 ∨ p.G (x 56) 0 < 0 ∨ 0 < p.G (x 56) 2 := by
  apply or_iff_not_imp_left.mpr
  intro u
  apply or_iff_not_imp_left.mpr
  intro v
  have t : x 38 5 ≤ x 56 5 := by
    apply le_of_mul_le_mul_left _ (h.low38 u).1
    linarith only [h.e38_0,h.e56_0,le_of_not_gt u,le_of_not_gt v]
  linarith only [h.r38_2,(h.row38 (h.low38 u).2).1,h.e56_2,
    mul_le_mul_of_nonneg_left t p.h25,
    mul_le_mul_of_nonneg_left (h.feasible 38 (by decide +kernel) a 1 rfl).le p.h21]

theorem Faces.f6 (h : Faces p w x) (_ : 0 < w 35) (_ : 0 < w 38) (a : 0 < w 58) :
    0 < p.G (x 35) 4 ∨ 0 < p.G (x 38) 0 ∨ 0 < p.G (x 58) 2 := by
  apply or_iff_not_imp_left.mpr
  intro u
  apply or_iff_not_imp_left.mpr
  intro v
  have t : x 35 1 ≤ x 58 1 := by
    by_contra! gt
    linarith only [h.r58_4,h.e35_4,le_of_not_gt u,
      mul_le_mul_of_nonneg_left gt.le p.h41,h.feasible 58 (by decide +kernel) a 4 rfl,
      mul_le_mul_of_nonneg_left (h.feasible 58 (by decide +kernel) a 3 rfl).le p.h43]
  have s : x 38 1 ≤ x 58 1 := by
    linarith only [t,h.r38_1,h.r35_1,mul_le_mul_of_nonneg_left
      ((h.low38 v).2.le.trans h.nonneg35) p.h15]
  linarith only [h.e58_2,(h.row38 (h.low38 v).2).2.1,mul_le_mul_of_nonneg_left s p.h21,
    mul_nonneg p.h25 h.nonneg58]

theorem Faces.f7 (h : Faces p w x) (a : 0 < w 23) (_ : 0 < w 29) (c : 0 < w 38) :
    0 < p.G (x 23) 5 ∨ 0 < p.G (x 29) 1 ∨ 0 < p.G (x 38) 4 := by
  by_contra! bad
  obtain ⟨u,v,z⟩ := bad
  have y : x 23 4 < 0 := by
    by_contra! nn
    linarith only [v,h.bounds29.1,h.r23_1,p.h13,mul_nonneg p.h14 nn,
      h.feasible 23 (by decide +kernel) a 1 rfl]
  have b : 0 ≤ x 38 5 := by
    by_contra! neg
    linarith only [z,(h.row38 neg).2.2.2]
  have e : 0 ≤ x 38 1 := by linarith only [h.r38_1,p.h13,p.h14,mul_nonneg p.h15 b]
  have f : 1 + p.a43 ≤ p.a42*x 38 2 := by
    linarith only [z,h.e38_4,mul_nonneg p.h41 e]
  have g := pos_of_mul_pos_right ((add_pos_of_pos_of_nonneg one_pos p.h43).trans_le f) p.h42
  have n : x 23 0 ≤ 0 := by linarith only [h.r23_0,p.h05]
  have lt : x 38 2 < x 23 2 := by
    by_contra! ge
    linarith only [u,h.e23_5,h.r38_5,p.h50,p.h54,
      h.feasible 38 (by decide +kernel) c 5 rfl,mul_nonpos_of_nonneg_of_nonpos p.h50 n,
      mul_nonpos_of_nonneg_of_nonpos p.h54 y.le,mul_le_mul_of_nonneg_left ge p.h52]
  have j : x 23 1 < 0 := by
    by_contra! nn
    linarith only [h.r23_2,g,lt,mul_nonpos_of_nonneg_of_nonpos p.h20 n,mul_nonneg p.h21 nn,p.h25]
  linarith only [h.r23_4,y,f,mul_nonpos_of_nonneg_of_nonpos p.h41 j.le,
    mul_le_mul_of_nonneg_left lt.le p.h42]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.f1, ``Faces.f2, ``Faces.f3, ``Faces.row38, ``Faces.low38, ``Faces.f4, ``Faces.f5, ``Faces.f6, ``Faces.f7] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

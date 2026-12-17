import Maths.SixSpeciesClassification.Hybrid.Opt1745Restrict
import Maths.SixSpeciesClassification.Hybrid.Opt1745Ratio

/-! Weighted exclusion T. The proof retains zero weights at 28 and 29 until the mean inequalities force 29 to be occupied. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.t (h : Faces p w x) (a : 0 < w 22) (b : 0 < w 35) (d : 0 < w 56) :
    (0 < w 38 ∧ p.G (x 38) 0 < 0) ∨ (0 < w 23 ∧ p.G (x 23) 5 < 0) ∨
    (0 < w 28 ∧ p.G (x 28) 5 < 0) ∨ p.G (x 56) 1 < 0 := by
  by_contra bad
  have n38 := h.no_loss 38 (by decide +kernel) 0 (fun y => bad (.inl y))
  have n58 := h.no_loss 58 (by decide +kernel) 0 (fun y => (h.a6 y.1).asymm y.2)
  have n23 := h.no_loss 23 (by decide +kernel) 5 (fun y => bad (.inr (.inl y)))
  have n28 := h.no_loss 28 (by decide +kernel) 5 (fun y => bad (.inr (.inr (.inl y))))
  have w28 := h.nn 28 (by decide +kernel)
  have w29 := h.nn 29 (by decide +kernel)
  have m0 : (1+p.a05)*(w 22+w 28) ≤ w 56*(-p.G (x 56) 0) := by
    have m := h.mean0
    rw [h.e22_0,h.e28_0] at m
    linarith only [m,n38,n58]
  have m5 : w 29*p.G (x 29) 5 ≤ w 22*(-p.G (x 22) 5) := by
    linarith only [h.mean5,n23,n28]
  have ng := pos_of_mul_pos_right ((mul_pos (add_pos_of_pos_of_nonneg one_pos p.h05)
    (add_pos_of_pos_of_nonneg a w28)).trans_le m0) d.le
  have neg : p.a05*x 56 5 < 0 := by linarith only [ng,h.e56_0]
  have hu : 0 < p.a05 := by
    rcases p.h05.eq_or_lt with hz|hp
    · rw [← hz,zero_mul] at neg
      exact False.elim ((lt_irrefl _) neg)
    · exact hp
  have low5 : x 56 5 < 0 := by
    by_contra! nn
    exact neg.not_ge (mul_nonneg p.h05 nn)
  have low4 : x 56 4 < 0 := by
    by_contra! nn
    have z : 0 ≤ x 56 3 := by linarith only [h.r56_3,mul_nonneg p.h34 nn]
    linarith only [h.r56_5,low5,p.h50,p.h52,mul_nonneg p.h53 z,mul_nonneg p.h54 nn]
  have low3 : x 56 3 ≤ 0 := by
    linarith only [h.r56_3,mul_nonpos_of_nonneg_of_nonpos p.h34 low4.le]
  have t1 : p.a15*(-p.G (x 56) 0) < p.a05*p.G (x 56) 1 := by
    rw [h.e56_0,h.e56_1]
    linarith only [hu,p.h15,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.h05 p.h13) low3,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.h05 p.h14) low4.le]
  have t2 : w 28*(-p.G (x 28) 1) ≤ w 28*p.a15 := by
    rcases w28.eq_or_lt with z|hit
    · rw [← z,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ w28
    have f := h.feasible 28 (by decide +kernel) hit
    linarith only [h.e28_1,h.r35_1,h.feasible 35 (by decide +kernel) b 1 rfl,
      mul_nonneg p.h15 h.nonneg35,mul_le_mul_of_nonneg_left (f 3 rfl).le p.h13,
      mul_le_mul_of_nonneg_left (f 4 rfl).le p.h14]
  have m1 : w 56*p.G (x 56) 1 ≤ w 28*p.a15 + w 29*(p.a15-1) := by
    linarith only [h.mean1,t2,mul_le_mul_of_nonneg_left h.bounds29.1 w29]
  have bound : p.a15*(1+p.a05)*w 22 < p.a05*w 29*(p.a15-1) := by
    linarith only [mul_le_mul_of_nonneg_left m0 p.h15,mul_lt_mul_of_pos_left t1 d,
      mul_le_mul_of_nonneg_left m1 p.h05,mul_nonneg p.h15 w28]
  have hb : 1 < p.a15 := by
    have lt := (mul_nonneg (mul_nonneg p.h15 (add_nonneg zero_le_one p.h05)) a.le).trans_lt bound
    exact sub_pos.mp (pos_of_mul_pos_right lt (mul_nonneg p.h05 w29))
  have lim := Weight.ratio h a b hu hb
  have gp : 0 < p.G (x 29) 5 :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h50 p.h05)) h.bounds29.2
  have lhs : (p.a15+p.a05)*w 22 < p.a05*p.a15*w 29 := by
    linarith only [bound,mul_nonneg (mul_nonneg p.h05 (sub_nonneg.mpr hb.le)) a.le,
      mul_nonneg p.h05 w29]
  linarith only [mul_lt_mul_of_pos_right lhs gp,
    mul_le_mul_of_nonneg_left m5 (mul_nonneg p.h05 p.h15),mul_le_mul_of_nonneg_left lim a.le]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.t] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

import Maths.SixSpeciesClassification.Hybrid.Opt1745Compare

/-! Restrict means to faces 28 and 56. Row 5 only needs the weak inequality, including at zero parameters. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.mean0 (h : Faces p w x) :
    w 22*p.G (x 22) 0 + w 28*p.G (x 28) 0 + w 38*p.G (x 38) 0 + w 56*p.G (x 56) 0 + w 58*p.G (x 58) 0 ≤ 0 := by
  have s := h.mean 0
  simp only [total] at s
  rw [h.resident 23 (by decide +kernel) 0 rfl,
    h.resident 29 (by decide +kernel) 0 rfl,
    h.resident 35 (by decide +kernel) 0 rfl] at s
  linarith only [s]

theorem Faces.mean1 (h : Faces p w x) :
    w 28*p.G (x 28) 1 + w 29*p.G (x 29) 1 + w 56*p.G (x 56) 1 ≤ 0 := by
  have s := h.mean 1
  simp only [total] at s
  rw [h.resident 22 (by decide +kernel) 1 rfl,
    h.resident 23 (by decide +kernel) 1 rfl,
    h.resident 35 (by decide +kernel) 1 rfl,
    h.resident 38 (by decide +kernel) 1 rfl,
    h.resident 58 (by decide +kernel) 1 rfl] at s
  linarith only [s]

theorem Faces.mean5 (h : Faces p w x) :
    w 22*p.G (x 22) 5 + w 23*p.G (x 23) 5 + w 28*p.G (x 28) 5 + w 29*p.G (x 29) 5 ≤ 0 := by
  have s := h.mean 5
  simp only [total] at s
  rw [h.resident 35 (by decide +kernel) 5 rfl,
    h.resident 38 (by decide +kernel) 5 rfl,
    h.resident 56 (by decide +kernel) 5 rfl,
    h.resident 58 (by decide +kernel) 5 rfl] at s
  linarith only [s]

theorem Faces.no_loss (h : Faces p w x) (m : ℕ) (hm : m ∈ masks) (i : Fin 6)
    (s : ¬ (0 < w m ∧ p.G (x m) i < 0)) :
    0 ≤ w m * p.G (x m) i := by
  rcases (h.nn m hm).eq_or_lt with a|a
  · rw [← a,zero_mul]
  exact mul_nonneg a.le (le_of_not_gt fun neg => s ⟨a,neg⟩)

theorem Faces.r (h : Faces p w x) (a : 0 < w 28) (b : 0 < w 56) (d : 0 ≤ p.G (x 28) 5) :
    (0 < w 38 ∧ p.G (x 38) 0 < 0) ∨ (0 < w 29 ∧ p.G (x 29) 1 < 0) := by
  by_contra bad
  have n38 := h.no_loss 38 (by decide +kernel) 0 (fun y => bad (.inl y))
  have n29 := h.no_loss 29 (by decide +kernel) 1 (fun y => bad (.inr y))
  have n22 := h.no_loss 22 (by decide +kernel) 0 (fun y => (h.a1 y.1).asymm y.2)
  have n58 := h.no_loss 58 (by decide +kernel) 0 (fun y => (h.a6 y.1).asymm y.2)
  let z : Pop := fun i => w 28*x 28 i + w 56*x 56 i
  have h0 : w 28 + w 56 + p.a05 * z 5 ≤ 0 := by
    unfold z
    linarith only [h.mean0,n22,n38,n58,congrArg (w 28 * ·) h.e28_0,
      congrArg (w 56 * ·) h.e56_0,congrArg (fun v => w 28*p.a05*v) (h.absent 28 (by decide +kernel) 5 rfl)]
  have h1 : w 28 + w 56 - p.a13*z 3 - p.a14*z 4 - p.a15*z 5 ≤ 0 := by
    unfold z
    linarith only [h.mean1,n29,congrArg (w 28 * ·) h.e28_1,congrArg (w 56 * ·) h.e56_1,
      congrArg (fun v => w 28*p.a15*v) (h.absent 28 (by decide +kernel) 5 rfl)]
  have h3 : z 3 = p.a34*z 4 := by
    unfold z
    linarith only [congrArg (w 28 * ·) h.r28_3,congrArg (w 56 * ·) h.r56_3]
  have h4 : z 4 + p.a41*(w 28+w 56) - p.a42*z 2 + p.a43*z 3 = 0 := by
    unfold z
    linarith only [congrArg (w 28 * ·) h.r28_4,congrArg (w 56 * ·) h.r56_4,
      congrArg (fun v => w 56*p.a42*v) (h.absent 56 (by decide +kernel) 2 rfl)]
  have h5 : 0 ≤ z 5 - p.a50*(w 28+w 56) - p.a52*z 2 - p.a53*z 3 - p.a54*z 4 := by
    unfold z
    linarith only [congrArg (w 28 * ·) h.e28_5,congrArg (w 56 * ·) h.r56_5,mul_nonneg a.le d,
      congrArg (w 28 * ·) (h.absent 28 (by decide +kernel) 5 rfl),
      congrArg (fun v => w 56*p.a52*v) (h.absent 56 (by decide +kernel) 2 rfl)]
  have n5 : z 5 < 0 := by
    by_contra! nn
    linarith only [h0,a,b,mul_nonneg p.h05 nn]
  have n4 : 0 < z 4 := by
    by_contra! nn
    have n3 : z 3 ≤ 0 := h3.trans_le (mul_nonpos_of_nonneg_of_nonpos p.h34 nn)
    linarith only [a,b,h1,mul_nonpos_of_nonneg_of_nonpos p.h13 n3,
      mul_nonpos_of_nonneg_of_nonpos p.h14 nn,mul_nonpos_of_nonneg_of_nonpos p.h15 n5.le]
  have n3 : 0 ≤ z 3 := by rw [h3]; exact mul_nonneg p.h34 n4.le
  have n2 : 0 < z 2 := by
    apply pos_of_mul_pos_right _ p.h42
    linarith only [h4,n4,mul_nonneg p.h41 (add_pos a b).le,mul_nonneg p.h43 n3]
  linarith only [n5,h5,mul_nonneg p.h50 (add_pos a b).le,mul_nonneg p.h52 n2.le,
    mul_nonneg p.h53 n3,mul_nonneg p.h54 n4.le]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.mean0, ``Faces.mean1, ``Faces.mean5, ``Faces.no_loss, ``Faces.r] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

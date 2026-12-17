import Maths.SixSpeciesClassification.Hybrid.Opt1745Faces

/-! Resident equations and growth rates on missing species, including faces of zero weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Faces.e22_0 (h : Faces p w x) :
    p.G (x 22) 0 = 1 + p.a05 := by
  change p.g0 (x 22) = _
  unfold Params.g0
  rw [h.absent 22 (by decide +kernel) 0 rfl, h.absent 22 (by decide +kernel) 5 rfl]
  simp only [mul_one]

theorem Faces.r22_1 (h : Faces p w x) :
    x 22 1 - p.a13 - p.a14*x 22 4 - p.a15 = 0 := by
  have e : p.g1 (x 22) = 0 := h.resident 22 (by decide +kernel) 1 rfl
  unfold Params.g1 at e
  rw [h.absent 22 (by decide +kernel) 3 rfl, h.absent 22 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r22_2 (h : Faces p w x) :
    x 22 2 - p.a20 + p.a21*x 22 1 + p.a25 = 0 := by
  have e : p.g2 (x 22) = 0 := h.resident 22 (by decide +kernel) 2 rfl
  unfold Params.g2 at e
  rw [h.absent 22 (by decide +kernel) 0 rfl, h.absent 22 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e22_3 (h : Faces p w x) :
    p.G (x 22) 3 = 1 - p.a34*x 22 4 := by
  change p.g3 (x 22) = _
  unfold Params.g3
  rw [h.absent 22 (by decide +kernel) 3 rfl]

theorem Faces.r22_4 (h : Faces p w x) :
    x 22 4 + p.a41*x 22 1 - p.a42*x 22 2 + p.a43 = 0 := by
  have e : p.g4 (x 22) = 0 := h.resident 22 (by decide +kernel) 4 rfl
  unfold Params.g4 at e
  rw [h.absent 22 (by decide +kernel) 3 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e22_5 (h : Faces p w x) :
    p.G (x 22) 5 = 1 - p.a50 - p.a52*x 22 2 - p.a53 - p.a54*x 22 4 := by
  change p.g5 (x 22) = _
  unfold Params.g5
  rw [h.absent 22 (by decide +kernel) 5 rfl, h.absent 22 (by decide +kernel) 0 rfl, h.absent 22 (by decide +kernel) 3 rfl]
  simp only [mul_one]

theorem Faces.r23_0 (h : Faces p w x) :
    x 23 0 + p.a05 = 0 := by
  have e : p.g0 (x 23) = 0 := h.resident 23 (by decide +kernel) 0 rfl
  unfold Params.g0 at e
  rw [h.absent 23 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r23_1 (h : Faces p w x) :
    x 23 1 - p.a13 - p.a14*x 23 4 - p.a15 = 0 := by
  have e : p.g1 (x 23) = 0 := h.resident 23 (by decide +kernel) 1 rfl
  unfold Params.g1 at e
  rw [h.absent 23 (by decide +kernel) 3 rfl, h.absent 23 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r23_2 (h : Faces p w x) :
    x 23 2 - p.a20*x 23 0 + p.a21*x 23 1 + p.a25 = 0 := by
  have e : p.g2 (x 23) = 0 := h.resident 23 (by decide +kernel) 2 rfl
  unfold Params.g2 at e
  rw [h.absent 23 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e23_3 (h : Faces p w x) :
    p.G (x 23) 3 = 1 - p.a34*x 23 4 := by
  change p.g3 (x 23) = _
  unfold Params.g3
  rw [h.absent 23 (by decide +kernel) 3 rfl]

theorem Faces.r23_4 (h : Faces p w x) :
    x 23 4 + p.a41*x 23 1 - p.a42*x 23 2 + p.a43 = 0 := by
  have e : p.g4 (x 23) = 0 := h.resident 23 (by decide +kernel) 4 rfl
  unfold Params.g4 at e
  rw [h.absent 23 (by decide +kernel) 3 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e23_5 (h : Faces p w x) :
    p.G (x 23) 5 = 1 - p.a50*x 23 0 - p.a52*x 23 2 - p.a53 - p.a54*x 23 4 := by
  change p.g5 (x 23) = _
  unfold Params.g5
  rw [h.absent 23 (by decide +kernel) 5 rfl, h.absent 23 (by decide +kernel) 3 rfl]
  simp only [mul_one]

theorem Faces.e28_0 (h : Faces p w x) :
    p.G (x 28) 0 = 1 + p.a05 := by
  change p.g0 (x 28) = _
  unfold Params.g0
  rw [h.absent 28 (by decide +kernel) 0 rfl, h.absent 28 (by decide +kernel) 5 rfl]
  simp only [mul_one]

theorem Faces.e28_1 (h : Faces p w x) :
    p.G (x 28) 1 = 1 - p.a13*x 28 3 - p.a14*x 28 4 - p.a15 := by
  change p.g1 (x 28) = _
  unfold Params.g1
  rw [h.absent 28 (by decide +kernel) 1 rfl, h.absent 28 (by decide +kernel) 5 rfl]
  simp only [mul_one]

theorem Faces.r28_2 (h : Faces p w x) :
    x 28 2 - p.a20 + p.a21 + p.a25 = 0 := by
  have e : p.g2 (x 28) = 0 := h.resident 28 (by decide +kernel) 2 rfl
  unfold Params.g2 at e
  rw [h.absent 28 (by decide +kernel) 0 rfl, h.absent 28 (by decide +kernel) 1 rfl, h.absent 28 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r28_3 (h : Faces p w x) :
    x 28 3 - p.a34*x 28 4 = 0 := by
  have e : p.g3 (x 28) = 0 := h.resident 28 (by decide +kernel) 3 rfl
  unfold Params.g3 at e
  exact e

theorem Faces.r28_4 (h : Faces p w x) :
    x 28 4 + p.a41 - p.a42*x 28 2 + p.a43*x 28 3 = 0 := by
  have e : p.g4 (x 28) = 0 := h.resident 28 (by decide +kernel) 4 rfl
  unfold Params.g4 at e
  rw [h.absent 28 (by decide +kernel) 1 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e28_5 (h : Faces p w x) :
    p.G (x 28) 5 = 1 - p.a50 - p.a52*x 28 2 - p.a53*x 28 3 - p.a54*x 28 4 := by
  change p.g5 (x 28) = _
  unfold Params.g5
  rw [h.absent 28 (by decide +kernel) 5 rfl, h.absent 28 (by decide +kernel) 0 rfl]
  simp only [mul_one]

theorem Faces.r29_0 (h : Faces p w x) :
    x 29 0 + p.a05 = 0 := by
  have e : p.g0 (x 29) = 0 := h.resident 29 (by decide +kernel) 0 rfl
  unfold Params.g0 at e
  rw [h.absent 29 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e29_1 (h : Faces p w x) :
    p.G (x 29) 1 = 1 - p.a13*x 29 3 - p.a14*x 29 4 - p.a15 := by
  change p.g1 (x 29) = _
  unfold Params.g1
  rw [h.absent 29 (by decide +kernel) 1 rfl, h.absent 29 (by decide +kernel) 5 rfl]
  simp only [mul_one]

theorem Faces.r29_2 (h : Faces p w x) :
    x 29 2 - p.a20*x 29 0 + p.a21 + p.a25 = 0 := by
  have e : p.g2 (x 29) = 0 := h.resident 29 (by decide +kernel) 2 rfl
  unfold Params.g2 at e
  rw [h.absent 29 (by decide +kernel) 1 rfl, h.absent 29 (by decide +kernel) 5 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r29_3 (h : Faces p w x) :
    x 29 3 - p.a34*x 29 4 = 0 := by
  have e : p.g3 (x 29) = 0 := h.resident 29 (by decide +kernel) 3 rfl
  unfold Params.g3 at e
  exact e

theorem Faces.r29_4 (h : Faces p w x) :
    x 29 4 + p.a41 - p.a42*x 29 2 + p.a43*x 29 3 = 0 := by
  have e : p.g4 (x 29) = 0 := h.resident 29 (by decide +kernel) 4 rfl
  unfold Params.g4 at e
  rw [h.absent 29 (by decide +kernel) 1 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e29_5 (h : Faces p w x) :
    p.G (x 29) 5 = 1 - p.a50*x 29 0 - p.a52*x 29 2 - p.a53*x 29 3 - p.a54*x 29 4 := by
  change p.g5 (x 29) = _
  unfold Params.g5
  rw [h.absent 29 (by decide +kernel) 5 rfl]

theorem Faces.r35_0 (h : Faces p w x) :
    x 35 0 + p.a05*x 35 5 = 0 := by
  have e : p.g0 (x 35) = 0 := h.resident 35 (by decide +kernel) 0 rfl
  unfold Params.g0 at e
  exact e

theorem Faces.r35_1 (h : Faces p w x) :
    x 35 1 - p.a13 - p.a14 - p.a15*x 35 5 = 0 := by
  have e : p.g1 (x 35) = 0 := h.resident 35 (by decide +kernel) 1 rfl
  unfold Params.g1 at e
  rw [h.absent 35 (by decide +kernel) 3 rfl, h.absent 35 (by decide +kernel) 4 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e35_2 (h : Faces p w x) :
    p.G (x 35) 2 = 1 - p.a20*x 35 0 + p.a21*x 35 1 + p.a25*x 35 5 := by
  change p.g2 (x 35) = _
  unfold Params.g2
  rw [h.absent 35 (by decide +kernel) 2 rfl]

theorem Faces.e35_3 (h : Faces p w x) :
    p.G (x 35) 3 = 1 - p.a34 := by
  change p.g3 (x 35) = _
  unfold Params.g3
  rw [h.absent 35 (by decide +kernel) 3 rfl, h.absent 35 (by decide +kernel) 4 rfl]
  simp only [mul_one]

theorem Faces.e35_4 (h : Faces p w x) :
    p.G (x 35) 4 = 1 + p.a41*x 35 1 - p.a42 + p.a43 := by
  change p.g4 (x 35) = _
  unfold Params.g4
  rw [h.absent 35 (by decide +kernel) 4 rfl, h.absent 35 (by decide +kernel) 2 rfl, h.absent 35 (by decide +kernel) 3 rfl]
  simp only [mul_one]

theorem Faces.r35_5 (h : Faces p w x) :
    x 35 5 - p.a50*x 35 0 - p.a52 - p.a53 - p.a54 = 0 := by
  have e : p.g5 (x 35) = 0 := h.resident 35 (by decide +kernel) 5 rfl
  unfold Params.g5 at e
  rw [h.absent 35 (by decide +kernel) 2 rfl, h.absent 35 (by decide +kernel) 3 rfl, h.absent 35 (by decide +kernel) 4 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e38_0 (h : Faces p w x) :
    p.G (x 38) 0 = 1 + p.a05*x 38 5 := by
  change p.g0 (x 38) = _
  unfold Params.g0
  rw [h.absent 38 (by decide +kernel) 0 rfl]

theorem Faces.r38_1 (h : Faces p w x) :
    x 38 1 - p.a13 - p.a14 - p.a15*x 38 5 = 0 := by
  have e : p.g1 (x 38) = 0 := h.resident 38 (by decide +kernel) 1 rfl
  unfold Params.g1 at e
  rw [h.absent 38 (by decide +kernel) 3 rfl, h.absent 38 (by decide +kernel) 4 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r38_2 (h : Faces p w x) :
    x 38 2 - p.a20 + p.a21*x 38 1 + p.a25*x 38 5 = 0 := by
  have e : p.g2 (x 38) = 0 := h.resident 38 (by decide +kernel) 2 rfl
  unfold Params.g2 at e
  rw [h.absent 38 (by decide +kernel) 0 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e38_3 (h : Faces p w x) :
    p.G (x 38) 3 = 1 - p.a34 := by
  change p.g3 (x 38) = _
  unfold Params.g3
  rw [h.absent 38 (by decide +kernel) 3 rfl, h.absent 38 (by decide +kernel) 4 rfl]
  simp only [mul_one]

theorem Faces.e38_4 (h : Faces p w x) :
    p.G (x 38) 4 = 1 + p.a41*x 38 1 - p.a42*x 38 2 + p.a43 := by
  change p.g4 (x 38) = _
  unfold Params.g4
  rw [h.absent 38 (by decide +kernel) 4 rfl, h.absent 38 (by decide +kernel) 3 rfl]
  simp only [mul_one]

theorem Faces.r38_5 (h : Faces p w x) :
    x 38 5 - p.a50 - p.a52*x 38 2 - p.a53 - p.a54 = 0 := by
  have e : p.g5 (x 38) = 0 := h.resident 38 (by decide +kernel) 5 rfl
  unfold Params.g5 at e
  rw [h.absent 38 (by decide +kernel) 0 rfl, h.absent 38 (by decide +kernel) 3 rfl, h.absent 38 (by decide +kernel) 4 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e56_0 (h : Faces p w x) :
    p.G (x 56) 0 = 1 + p.a05*x 56 5 := by
  change p.g0 (x 56) = _
  unfold Params.g0
  rw [h.absent 56 (by decide +kernel) 0 rfl]

theorem Faces.e56_1 (h : Faces p w x) :
    p.G (x 56) 1 = 1 - p.a13*x 56 3 - p.a14*x 56 4 - p.a15*x 56 5 := by
  change p.g1 (x 56) = _
  unfold Params.g1
  rw [h.absent 56 (by decide +kernel) 1 rfl]

theorem Faces.e56_2 (h : Faces p w x) :
    p.G (x 56) 2 = 1 - p.a20 + p.a21 + p.a25*x 56 5 := by
  change p.g2 (x 56) = _
  unfold Params.g2
  rw [h.absent 56 (by decide +kernel) 2 rfl, h.absent 56 (by decide +kernel) 0 rfl, h.absent 56 (by decide +kernel) 1 rfl]
  simp only [mul_one]

theorem Faces.r56_3 (h : Faces p w x) :
    x 56 3 - p.a34*x 56 4 = 0 := by
  have e : p.g3 (x 56) = 0 := h.resident 56 (by decide +kernel) 3 rfl
  unfold Params.g3 at e
  exact e

theorem Faces.r56_4 (h : Faces p w x) :
    x 56 4 + p.a41 - p.a42 + p.a43*x 56 3 = 0 := by
  have e : p.g4 (x 56) = 0 := h.resident 56 (by decide +kernel) 4 rfl
  unfold Params.g4 at e
  rw [h.absent 56 (by decide +kernel) 1 rfl, h.absent 56 (by decide +kernel) 2 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r56_5 (h : Faces p w x) :
    x 56 5 - p.a50 - p.a52 - p.a53*x 56 3 - p.a54*x 56 4 = 0 := by
  have e : p.g5 (x 56) = 0 := h.resident 56 (by decide +kernel) 5 rfl
  unfold Params.g5 at e
  rw [h.absent 56 (by decide +kernel) 0 rfl, h.absent 56 (by decide +kernel) 2 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.e58_0 (h : Faces p w x) :
    p.G (x 58) 0 = 1 + p.a05*x 58 5 := by
  change p.g0 (x 58) = _
  unfold Params.g0
  rw [h.absent 58 (by decide +kernel) 0 rfl]

theorem Faces.r58_1 (h : Faces p w x) :
    x 58 1 - p.a13*x 58 3 - p.a14*x 58 4 - p.a15*x 58 5 = 0 := by
  have e : p.g1 (x 58) = 0 := h.resident 58 (by decide +kernel) 1 rfl
  unfold Params.g1 at e
  exact e

theorem Faces.e58_2 (h : Faces p w x) :
    p.G (x 58) 2 = 1 - p.a20 + p.a21*x 58 1 + p.a25*x 58 5 := by
  change p.g2 (x 58) = _
  unfold Params.g2
  rw [h.absent 58 (by decide +kernel) 2 rfl, h.absent 58 (by decide +kernel) 0 rfl]
  simp only [mul_one]

theorem Faces.r58_3 (h : Faces p w x) :
    x 58 3 - p.a34*x 58 4 = 0 := by
  have e : p.g3 (x 58) = 0 := h.resident 58 (by decide +kernel) 3 rfl
  unfold Params.g3 at e
  exact e

theorem Faces.r58_4 (h : Faces p w x) :
    x 58 4 + p.a41*x 58 1 - p.a42 + p.a43*x 58 3 = 0 := by
  have e : p.g4 (x 58) = 0 := h.resident 58 (by decide +kernel) 4 rfl
  unfold Params.g4 at e
  rw [h.absent 58 (by decide +kernel) 2 rfl] at e
  simp only [mul_one] at e
  exact e

theorem Faces.r58_5 (h : Faces p w x) :
    x 58 5 - p.a50 - p.a52 - p.a53*x 58 3 - p.a54*x 58 4 = 0 := by
  have e : p.g5 (x 58) = 0 := h.resident 58 (by decide +kernel) 5 rfl
  unfold Params.g5 at e
  rw [h.absent 58 (by decide +kernel) 0 rfl, h.absent 58 (by decide +kernel) 2 rfl] at e
  simp only [mul_one] at e
  exact e

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.e22_0, ``Faces.r22_1, ``Faces.r22_2, ``Faces.e22_3, ``Faces.r22_4, ``Faces.e22_5, ``Faces.r23_0, ``Faces.r23_1, ``Faces.r23_2, ``Faces.e23_3, ``Faces.r23_4, ``Faces.e23_5, ``Faces.e28_0, ``Faces.e28_1, ``Faces.r28_2, ``Faces.r28_3, ``Faces.r28_4, ``Faces.e28_5, ``Faces.r29_0, ``Faces.e29_1, ``Faces.r29_2, ``Faces.r29_3, ``Faces.r29_4, ``Faces.e29_5, ``Faces.r35_0, ``Faces.r35_1, ``Faces.e35_2, ``Faces.e35_3, ``Faces.e35_4, ``Faces.r35_5, ``Faces.e38_0, ``Faces.r38_1, ``Faces.r38_2, ``Faces.e38_3, ``Faces.e38_4, ``Faces.r38_5, ``Faces.e56_0, ``Faces.e56_1, ``Faces.e56_2, ``Faces.r56_3, ``Faces.r56_4, ``Faces.r56_5, ``Faces.e58_0, ``Faces.r58_1, ``Faces.e58_2, ``Faces.r58_3, ``Faces.r58_4, ``Faces.r58_5] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

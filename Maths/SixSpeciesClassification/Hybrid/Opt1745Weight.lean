import Maths.SixSpeciesClassification.Hybrid.Opt1745WeightCompare

/-! The weighted contradiction for the twelve supports left at point 1745. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

namespace Weight

private theorem contribution (h : Faces p w x) (m : ℕ) (hm : m ∈ masks) (i : Fin 6)
    (gain : 0 < w m → 0 < p.G (x m) i) : 0 ≤ w m*p.G (x m) i := by
  rcases (h.nn m hm).eq_or_lt with z | pos
  · rw [← z, zero_mul]
  · exact (mul_pos pos (gain pos)).le

private theorem meanZero (h : Faces p w x) (c : 0 < w 38) (d : 0 < w 56)
    (g580 : 0 < w 58 → 0 < p.G (x 58) 0) :
    (1+p.a05)*(w 22+w 28) ≤ p.a05*(w 38*(-x 38 5) + w 56*(-x 56 5)) := by
  have m := h.mean 0
  simp only [total] at m
  rw [h.resident 23 (by decide +kernel) 0 rfl, h.resident 29 (by decide +kernel) 0 rfl,
    h.resident 35 (by decide +kernel) 0 rfl] at m
  have e22 : p.G (x 22) 0 = 1 + p.a05 := by
    change p.g0 (x 22) = _
    rw [Params.g0, h.absent 22 (by decide +kernel) 0 rfl,
      h.absent 22 (by decide +kernel) 5 rfl, mul_one]
  have e28 : p.G (x 28) 0 = 1 + p.a05 := by
    change p.g0 (x 28) = _
    rw [Params.g0, h.absent 28 (by decide +kernel) 0 rfl,
      h.absent 28 (by decide +kernel) 5 rfl, mul_one]
  have e38 : p.G (x 38) 0 = 1 + p.a05*x 38 5 := by
    change p.g0 (x 38) = _
    rw [Params.g0, h.absent 38 (by decide +kernel) 0 rfl]
  have e56 : p.G (x 56) 0 = 1 + p.a05*x 56 5 := by
    change p.g0 (x 56) = _
    rw [Params.g0, h.absent 56 (by decide +kernel) 0 rfl]
  rw [e22, e28, e38, e56] at m
  linarith only [m, c, d, contribution h 58 (by decide +kernel) 0 g580]

private theorem meanOne (h : Faces p w x) (s : Signs p x) (d : 0 < w 56)
    (e : 0 < w 28 ∨ 0 < w 29) (r28 : 1 - p.a15 ≤ p.G (x 28) 1) :
    1 < p.a15 ∧ p.a15*(w 56*(-x 56 5)) < (p.a15-1)*(w 28+w 29) := by
  have m := h.mean 1
  simp only [total] at m
  rw [h.resident 22 (by decide +kernel) 1 rfl, h.resident 23 (by decide +kernel) 1 rfl,
    h.resident 35 (by decide +kernel) 1 rfl, h.resident 38 (by decide +kernel) 1 rfl,
    h.resident 58 (by decide +kernel) 1 rfl] at m
  have x28 := h.nn 28 (by decide +kernel)
  have x29 := h.nn 29 (by decide +kernel)
  have bound : p.a15*(w 56*(-x 56 5)) < (p.a15-1)*(w 28+w 29) := by
    linarith only [m, d, mul_le_mul_of_nonneg_left s.row56 d.le,
      mul_le_mul_of_nonneg_left r28 x28, mul_le_mul_of_nonneg_left (bounds29 h).1 x29]
  refine ⟨?_, bound⟩
  have both : 0 < w 28+w 29 := by
    rcases e with a | b
    · exact add_pos_of_pos_of_nonneg a x29
    · exact add_pos_of_nonneg_of_pos x28 b
  apply lt_of_mul_lt_mul_right _ both.le
  linarith only [bound, mul_nonneg p.h15 (mul_pos d (neg_pos.mpr s.Z)).le]

private theorem meanFour (h : Faces p w x) (s : Signs p x) (b : 0 < w 35)
    (d : 0 < w 56) (l35 : p.G (x 35) 4 < 0) (l562 : p.G (x 56) 2 < 0)
    (g582 : 0 < w 58 → 0 < p.G (x 58) 2) :
    p.G (x 38) 4*(w 38*(-x 38 5)) ≤ (-p.G (x 35) 4)*(w 56*(-x 56 5)) := by
  have m2 := h.mean 2
  simp only [total] at m2
  rw [h.resident 22 (by decide +kernel) 2 rfl, h.resident 23 (by decide +kernel) 2 rfl,
    h.resident 28 (by decide +kernel) 2 rfl, h.resident 29 (by decide +kernel) 2 rfl,
    h.resident 38 (by decide +kernel) 2 rfl] at m2
  have pos := pos_of_mul_pos_left ((neg_pos.mpr l562).trans s.loss56) (neg_pos.mpr s.Z).le
  have shift : w 35*(-x 38 5) ≤ w 56*(-x 56 5) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [m2, contribution h 58 (by decide +kernel) 2 g582,
      mul_lt_mul_of_pos_left s.gain35 b, mul_lt_mul_of_pos_left s.loss56 d]
  have m4 := h.mean 4
  simp only [total] at m4
  rw [h.resident 22 (by decide +kernel) 4 rfl, h.resident 23 (by decide +kernel) 4 rfl,
    h.resident 28 (by decide +kernel) 4 rfl, h.resident 29 (by decide +kernel) 4 rfl,
    h.resident 56 (by decide +kernel) 4 rfl, h.resident 58 (by decide +kernel) 4 rfl] at m4
  linarith only [mul_le_mul_of_nonneg_right m4 (neg_pos.mpr s.X).le,
    mul_le_mul_of_nonneg_left shift (neg_pos.mpr l35).le]

private theorem meanFive (h : Faces p w x) (g23 : 0 < w 23 → 0 < p.G (x 23) 5) :
    w 28*p.G (x 28) 5 + w 29*p.G (x 29) 5 ≤ w 22*(-p.G (x 22) 5) := by
  have m := h.mean 5
  simp only [total] at m
  rw [h.resident 35 (by decide +kernel) 5 rfl, h.resident 38 (by decide +kernel) 5 rfl,
    h.resident 56 (by decide +kernel) 5 rfl, h.resident 58 (by decide +kernel) 5 rfl] at m
  linarith only [m, contribution h 23 (by decide +kernel) 5 g23]

end Weight

/-- The forced losses at 22, 35, 38 and 56 are incompatible with the
nonpositive means. Either optional face 28 or 29 may have zero weight. -/
theorem Faces.block (h : Faces p w x) (a : 0 < w 22) (b : 0 < w 35)
    (c : 0 < w 38) (d : 0 < w 56) (e : 0 < w 28 ∨ 0 < w 29)
    (l22 : p.G (x 22) 5 < 0) (l35 : p.G (x 35) 4 < 0)
    (l38 : p.G (x 38) 0 < 0) (l560 : p.G (x 56) 0 < 0) (l562 : p.G (x 56) 2 < 0)
    (g23 : 0 < w 23 → 0 < p.G (x 23) 5)
    (g580 : 0 < w 58 → 0 < p.G (x 58) 0)
    (g582 : 0 < w 58 → 0 < p.G (x 58) 2) : False := by
  have s := Weight.signs h b l38 l560
  obtain ⟨r28, f28⟩ := Weight.bounds28 h s
  obtain ⟨hb, m1⟩ := Weight.meanOne h s d e r28
  have f29 : p.a52*p.a21*(1 - x 38 1) ≤ p.G (x 29) 5 := by
    linarith only [(Weight.bounds29 h).2, mul_nonneg p.h50 p.h05,
      mul_nonneg (mul_nonneg p.h52 p.h21) s.t.le]
  have comp := Weight.compareLoss h s a l22
  have kg28 := comp.le.trans (mul_le_mul_of_nonneg_left f28 s.gain38.le)
  have kg29 := comp.le.trans (mul_le_mul_of_nonneg_left f29 s.gain38.le)
  exact Weight.balance s.u hb (neg_pos.mpr l22) (neg_pos.mpr l35) s.gain38
    (h.nn 28 (by decide +kernel)) (h.nn 29 (by decide +kernel))
    kg28 kg29 (Weight.ratio h a b s.u hb)
    (Weight.meanZero h c d g580) m1 (Weight.meanFour h s b d l35 l562 g582)
    (Weight.meanFive h g23)

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.block] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

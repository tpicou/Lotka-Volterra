import Mathlib.Basic.Real.Basic
import Lean.Util.CollectAxioms

/-! Sign conditions on the occupied faces at point 1745. Zero missing rates are allowed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section

def signMasks : List ℕ := [22,23,28,29,35,38,56,58]

structure SignRules (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  occupied : ∃ m ∈ signMasks, 0 < w m
  gain : ∀ m ∈ signMasks, 0 < w m → ∃ i : Fin 6, m.testBit i.val = false ∧ 0 < G m i
  pair : ∀ m ∈ signMasks, ∀ n ∈ signMasks, m ≠ n → 0 < w m → 0 < w n →
    (∃ i : Fin 6, m.testBit i.val = false ∧ n.testBit i.val = true ∧ 0 < G m i) ∨
    (∃ i : Fin 6, n.testBit i.val = false ∧ m.testBit i.val = true ∧ 0 < G n i)
  loss : ∀ m ∈ signMasks, ∀ i : Fin 6, m.testBit i.val = false → 0 < w m → 0 < G m i →
    ∃ n ∈ signMasks, n.testBit i.val = false ∧ 0 < w n ∧ G n i < 0


structure Facts (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  a1 : 0 < w 22 → 0 < G 22 0
  a2 : 0 < w 23 → 0 < G 23 3
  a3 : 0 < w 28 → 0 < G 28 0
  a4 : 0 < w 29 → 0 < G 29 5
  a5 : 0 < w 35 → 0 < G 35 2
  a6 : 0 < w 58 → 0 < G 58 0
  f1 : 0 < w 22 → 0 < w 29 → 0 < G 22 3 ∨ 0 < G 29 1
  f2 : 0 < w 23 → 0 < w 35 → 0 < G 23 5
  f3 : 0 < w 28 → 0 < w 56 → 0 < G 28 5
  f4 : 0 < w 38 → 0 < G 38 0 ∨ 0 < G 38 4
  f5 : 0 < w 38 → 0 < w 56 → 0 < G 38 0 ∨ G 56 0 < 0 ∨ 0 < G 56 2
  f6 : 0 < w 35 → 0 < w 38 → 0 < w 58 → 0 < G 35 4 ∨ 0 < G 38 0 ∨ 0 < G 58 2
  f7 : 0 < w 23 → 0 < w 29 → 0 < w 38 → 0 < G 23 5 ∨ 0 < G 29 1 ∨ 0 < G 38 4
  r : 0 < w 28 → 0 < w 56 → 0 ≤ G 28 5 →
    (0 < w 38 ∧ G 38 0 < 0) ∨ (0 < w 29 ∧ G 29 1 < 0)
  t : 0 < w 22 → 0 < w 35 → 0 < w 56 →
    (0 < w 38 ∧ G 38 0 < 0) ∨ (0 < w 23 ∧ G 23 5 < 0) ∨ (0 < w 28 ∧ G 28 5 < 0) ∨ G 56 1 < 0

theorem sign_masks_checked : signMasks.length = 8 ∧ signMasks.Nodup ∧
    (∀ m ∈ signMasks, ∃ i : Fin 6, m.testBit i.val = false) ∧
    (∀ m ∈ signMasks, ∀ n ∈ signMasks, m ≠ n → ∃ i : Fin 6, m.testBit i.val ≠ n.testBit i.val) := by
  decide +kernel

open Lean Elab Command in
run_cmd do
  for decl in #[``sign_masks_checked] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

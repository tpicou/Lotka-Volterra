import Mathlib.Basic.Real.Basic
import Lean.Util.CollectAxioms

/-! Point 740 in coordinates given by the permutation 013254.
A positive mass marks an occupied mask. Each comparison is conditional on
positive mass at its named masks. In particular, the third comparison
transfers only strict gains from 40 to 42. Zero missing rates are allowed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt740
noncomputable section

def signMasks : List ℕ := [18,22,40,42,49,50,52,56]

structure SignRules (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  occupied : ∃ m ∈ signMasks, 0 < w m
  gain : ∀ m ∈ signMasks, 0 < w m → ∃ i : Fin 6, m.testBit i.val = false ∧ 0 < G m i
  pair : ∀ m ∈ signMasks, ∀ n ∈ signMasks, m ≠ n → 0 < w m → 0 < w n →
    (∃ i : Fin 6, m.testBit i.val = false ∧ n.testBit i.val = true ∧ 0 < G m i) ∨
    (∃ i : Fin 6, n.testBit i.val = false ∧ m.testBit i.val = true ∧ 0 < G n i)
  loss : ∀ m ∈ signMasks, ∀ i : Fin 6, m.testBit i.val = false → 0 < w m → 0 < G m i →
    ∃ n ∈ signMasks, n.testBit i.val = false ∧ 0 < w n ∧ G n i < 0


structure Facts (w : ℕ → ℝ) (G : ℕ → Fin 6 → ℝ) : Prop where
  a1 : 0 < w 18 → 0 < G 18 2
  a2 : 0 < w 22 → 0 < G 22 5
  id1 : 0 < w 18 → 0 < w 22 → G 18 3 = G 22 3
  id2 : 0 < w 40 → 0 < w 42 → G 40 0 = G 42 0
  id3 : 0 < w 40 → 0 < w 42 → 0 < G 40 2 → 0 < G 42 2
  f1 : 0 < w 18 → 0 < w 49 → 0 < G 18 0 ∨ 0 < G 18 5
  f2 : 0 < w 18 → 0 < w 49 → 0 < G 18 5 ∨ 0 < G 49 1
  f3 : 0 < w 18 → 0 < w 22 → 0 < w 49 → 0 < G 18 5 ∨ 0 < G 22 0
  f4 : 0 < w 40 → 0 < w 52 → 0 < G 40 2 ∨ 0 < G 40 4
  f5 : 0 < w 42 → 0 < w 49 → 0 < G 42 4 ∨ 0 < G 49 3
  f6 : 0 < w 49 → 0 < w 50 → 0 < G 49 1
  f7 : 0 < w 49 → 0 < w 50 → 0 < G 50 0
  b1 : 0 < w 40 → 0 < G 40 1
  b2 : 0 < w 56 → 0 < G 56 1
  b3 : 0 < w 49 → 0 < w 52 → 0 < G 52 1 → 0 < G 49 1
  b4 : 0 < w 52 → 0 < G 52 1 ∨ 0 < G 52 3
  b5 : 0 < w 52 → 0 < w 56 → 0 < G 52 1 ∨ 0 < G 56 2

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
end Maths.SixSpeciesClassification.Hybrid.Opt740

import Maths.SixSpeciesClassification.Hybrid.Trace1123Wall
import Maths.SixSpeciesClassification.Hybrid.ProductTrace1123

/-! Extend the low-variable interpretation by actual minors and their products.
The equality below checks the full interleaving in the original refutation. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1123
open Maths.Counterexample TraceBlocks
open MinorDictionary1123 (key)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem products_equal : beyondWalls = ProductTrace1123.suffix := by decide +kernel

theorem weak_low : weak.all (fun c => c.all fun l => decide (l.1 < 60501)) = true := by
  decide +kernel

theorem lift_weak (base : Nat → Prop) (B : Interaction) (r : State) (h : All base weak) :
    All (MinorProducts1123.truth base B r) weak := by
  intro c hc
  obtain ⟨l,hl,hit⟩ := h c hc
  refine ⟨l,hl,?_⟩
  have bound : l.1 < 60501 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp weak_low c hc) l hl)
  unfold AveragedFamilyClauses.holds at hit ⊢
  rw [MinorProducts1123.lower base B r l.1 bound]
  exact hit

theorem exclude_products {B : Interaction} {r : State} {base : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (active : WallClauses.Active base B r) (hw : All base weak)
    (hc : All (MinorProducts1123.truth base B r) cramer)
    (rest : All (MinorProducts1123.truth base B r) ProductTrace1123.leftover) : False := by
  obtain ⟨products,bound⟩ := MinorProducts1123.bindings base B r
  apply exclude diag fit bound (MinorProducts1123.active active) (lift_weak base B r hw) hc
  rw [products_equal]
  exact ProductTrace1123.sound products rest

open Lean Elab Command in
run_cmd do
  for decl in #[``products_equal,``weak_low,``lift_weak,``exclude_products] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Trace1123

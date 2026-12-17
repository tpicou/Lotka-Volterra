import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
import Maths.SixSpeciesClassification.Hybrid.WallGroups1726
import Maths.SixSpeciesClassification.Hybrid.SumComplete1726

/-! Interpret the four determinant blocks of the point 1726 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1726
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1726 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1726.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1726.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1726.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1726.bindings base B r
  have low' : Trace414.Low (MinorProducts1726.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1726.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1726.truth base B r,MinorProducts1726.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1726.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1726.sound prod
    (SumBatch1726.all SumBatch1726.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1726

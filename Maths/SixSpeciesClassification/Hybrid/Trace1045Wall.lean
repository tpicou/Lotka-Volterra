import Maths.SixSpeciesClassification.Hybrid.Trace1045
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.WallGroups1045

/-! Remove the 397 wall hypotheses from the exact refuted formula.
The other blocks are taken from the same input without sorting, reindexing
or dropping duplicate literals. There are no assumptions about the solver. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1045
open Maths.Counterexample TraceBlocks
open MinorDictionary1045 (key table)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

noncomputable def raw : Clauses := decode input
noncomputable def weak : Clauses := raw.take 6785
noncomputable def cramer : Clauses := (raw.drop 6785).take 387
noncomputable def walls : Clauses := (raw.drop 7172).take 397
noncomputable def beyondWalls : Clauses := raw.drop 7569

theorem sizes : raw.length = 14966 ∧ weak.length = 6785 ∧ cramer.length = 387 ∧
    walls.length = 397 ∧ beyondWalls.length = 7397 := by
  have h : raw.length = 14966 := by decide +kernel
  simp [weak,cramer,walls,beyondWalls,h]

theorem walls_equal : walls = WallGroup1045.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1045.rows_sound diag fit bound active w hw

theorem exclude {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r)
    (hw : All v weak) (hc : All v cramer) (rest : All v beyondWalls) : False := by
  apply impossible (AveragedFamilyClauses.valuation v)
  apply TraceBlocks.satisfy
  change All v raw
  refine join3 6785 387 hw hc ?_
  refine join 397 (wall_block diag fit bound active) ?_
  rw [List.drop_drop]
  exact rest

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``walls_equal,``wall_block,``exclude] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace1045

import Maths.SixSpeciesClassification.Hybrid.Trace1347
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.WallGroups1347

/-! Remove the 446 wall hypotheses from the exact refuted formula.
The other blocks are taken from the same input without sorting, reindexing
or dropping duplicate literals. There are no assumptions about the solver. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1347
open Maths.Counterexample TraceBlocks
open MinorDictionary1347 (key table)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

noncomputable def raw : Clauses := decode input
noncomputable def weak : Clauses := raw.take 6311
noncomputable def cramer : Clauses := (raw.drop 6311).take 358
noncomputable def walls : Clauses := (raw.drop 6669).take 446
noncomputable def beyondWalls : Clauses := raw.drop 7115

theorem sizes : raw.length = 13083 ∧ weak.length = 6311 ∧ cramer.length = 358 ∧
    walls.length = 446 ∧ beyondWalls.length = 5968 := by
  have h : raw.length = 13083 := by decide +kernel
  simp [weak,cramer,walls,beyondWalls,h]

theorem walls_equal : walls = WallGroup1347.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1347.rows_sound diag fit bound active w hw

theorem exclude {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r)
    (hw : All v weak) (hc : All v cramer) (rest : All v beyondWalls) : False := by
  apply impossible (AveragedFamilyClauses.valuation v)
  apply TraceBlocks.satisfy
  change All v raw
  refine join3 6311 358 hw hc ?_
  refine join 446 (wall_block diag fit bound active) ?_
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
end Maths.SixSpeciesClassification.Hybrid.Trace1347

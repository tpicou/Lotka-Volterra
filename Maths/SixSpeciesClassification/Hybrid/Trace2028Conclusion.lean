import Maths.SixSpeciesClassification.Hybrid.SumComplete2028
import Maths.SixSpeciesClassification.Hybrid.PortfolioCovers

/-! The point-2028 trace excludes a proper-face cycle and a compensated
mixture in the visible graph. The same exclusion allows deletion of any
of the signed template's optional interactions. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace2028

theorem excludes : WallInput.Required MinorDictionary2028.key := by
  apply PortfolioPredecessor.required
  intro B r base diag fit principal low active graph
  exact SumBatch2028.exclude diag fit principal low active graph

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let decl := ``excludes
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Trace2028

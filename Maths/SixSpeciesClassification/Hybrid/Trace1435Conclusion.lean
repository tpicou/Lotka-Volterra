import Maths.SixSpeciesClassification.Hybrid.SumComplete1435
import Maths.SixSpeciesClassification.Hybrid.Portfolio1435Covers

/-! The point-1435 trace excludes a proper-face cycle and a compensated
mixture in the visible graph. The same exclusion allows deletion of any
of the signed template's optional interactions. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace1435

theorem excludes : WallInput.Required MinorDictionary1435.key := by
  apply PortfolioPredecessor.For1435.required
  intro B r base diag fit principal low active graph
  exact SumBatch1435.exclude diag fit principal low active graph

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let decl := ``excludes
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Trace1435

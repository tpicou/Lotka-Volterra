import Maths.SixSpeciesClassification.CondensedFacetTransport
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point1743Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

condensed_facet_refutation excludes_cycle 0x1ea4a8324 0x148000300
  (include_str "../../../research/six-species-classification/ad/1ea4a8324-148000300/facet.cnf")
  (include_str "../../../research/six-species-classification/ad/1ea4a8324-148000300/facet.lrat")
  (include_str "../../../research/six-species-classification/ad/1ea4a8324-148000300/facet.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``excludes_cycle
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point1743Rows

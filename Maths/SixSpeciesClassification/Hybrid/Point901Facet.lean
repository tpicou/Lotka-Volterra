import Maths.SixSpeciesClassification.CondensedFacetTransport
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point901Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

condensed_facet_refutation excludes_cycle 0x1ecd12c20 0xc0412000
  (include_str "../../../research/six-species-classification/extensions23/1ecd12c20-c0412000/facet.cnf")
  (include_str "../../../research/six-species-classification/extensions23/1ecd12c20-c0412000/facet.lrat")
  (include_str "../../../research/six-species-classification/extensions23/1ecd12c20-c0412000/facet.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``excludes_cycle
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point901Rows

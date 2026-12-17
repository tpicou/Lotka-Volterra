import Maths.SixSpeciesClassification.CondensedFacetTransport
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point525Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

condensed_facet_refutation excludes_cycle 0x6cd9b0810 0x5900800
  (include_str "../../../research/six-species-classification/extensions23/6cd9b0810-5900800/facet.cnf")
  (include_str "../../../research/six-species-classification/extensions23/6cd9b0810-5900800/facet.lrat")
  (include_str "../../../research/six-species-classification/extensions23/6cd9b0810-5900800/facet.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``excludes_cycle
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point525Rows

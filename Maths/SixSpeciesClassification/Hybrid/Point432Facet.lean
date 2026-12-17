import Maths.SixSpeciesClassification.CondensedFacetTransport
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point432Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

condensed_facet_refutation excludes_cycle 0x346c18c20 0x240018400
  (include_str "../../../research/six-species-classification/extensions23/346c18c20-240018400/facet.cnf")
  (include_str "../../../research/six-species-classification/extensions23/346c18c20-240018400/facet.lrat")
  (include_str "../../../research/six-species-classification/extensions23/346c18c20-240018400/facet.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``excludes_cycle
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point432Rows

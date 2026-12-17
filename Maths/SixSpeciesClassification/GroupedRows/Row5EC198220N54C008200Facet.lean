import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.GroupedRows.Row5EC198220N54C008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ec198220 0x54c008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ec198220 0x54c008200
  (include_str "../../../research/six-species-classification/grouped-rows/5ec198220-54c008200/facet.cnf")
  (include_str "../../../research/six-species-classification/grouped-rows/5ec198220-54c008200/facet.lrat")
  (include_str "../../../research/six-species-classification/grouped-rows/5ec198220-54c008200/facet.rules")

end Maths.SixSpeciesClassification.GroupedRows.Row5EC198220N54C008200

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.GroupedRows.Row4EC198220N44C008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec198220 0x44c008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec198220 0x44c008200
  (include_str "../../../research/six-species-classification/grouped-rows/4ec198220-44c008200/facet.cnf")
  (include_str "../../../research/six-species-classification/grouped-rows/4ec198220-44c008200/facet.lrat")
  (include_str "../../../research/six-species-classification/grouped-rows/4ec198220-44c008200/facet.rules")

end Maths.SixSpeciesClassification.GroupedRows.Row4EC198220N44C008200

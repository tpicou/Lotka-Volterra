import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.GroupedRows.Row7058B0610N500890010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7058b0610 0x500890010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7058b0610 0x500890010
  (include_str "../../../research/six-species-classification/grouped-rows/7058b0610-500890010/facet.cnf")
  (include_str "../../../research/six-species-classification/grouped-rows/7058b0610-500890010/facet.lrat")
  (include_str "../../../research/six-species-classification/grouped-rows/7058b0610-500890010/facet.rules")

end Maths.SixSpeciesClassification.GroupedRows.Row7058B0610N500890010

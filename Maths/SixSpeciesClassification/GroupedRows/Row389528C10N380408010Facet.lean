import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.GroupedRows.Row389528C10N380408010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x389528c10 0x380408010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x389528c10 0x380408010
  (include_str "../../../research/six-species-classification/grouped-rows/389528c10-380408010/facet.cnf")
  (include_str "../../../research/six-species-classification/grouped-rows/389528c10-380408010/facet.lrat")
  (include_str "../../../research/six-species-classification/grouped-rows/389528c10-380408010/facet.rules")

end Maths.SixSpeciesClassification.GroupedRows.Row389528C10N380408010

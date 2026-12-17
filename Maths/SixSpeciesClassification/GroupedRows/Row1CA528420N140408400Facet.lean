import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.GroupedRows.Row1CA528420N140408400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x1ca528420 0x140408400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x1ca528420 0x140408400
  (include_str "../../../research/six-species-classification/grouped-rows/1ca528420-140408400/facet.cnf")
  (include_str "../../../research/six-species-classification/grouped-rows/1ca528420-140408400/facet.lrat")
  (include_str "../../../research/six-species-classification/grouped-rows/1ca528420-140408400/facet.rules")

end Maths.SixSpeciesClassification.GroupedRows.Row1CA528420N140408400

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row54A528630N540408400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x54a528630 0x540408400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x54a528630 0x540408400
  (include_str "../../../research/six-species-classification/ring-rows/54a528630-540408400/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/54a528630-540408400/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/54a528630-540408400/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row54A528630N540408400

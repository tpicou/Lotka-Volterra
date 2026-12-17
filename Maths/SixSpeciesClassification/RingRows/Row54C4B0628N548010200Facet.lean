import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row54C4B0628N548010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x54c4b0628 0x548010200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x54c4b0628 0x548010200
  (include_str "../../../research/six-species-classification/ring-rows/54c4b0628-548010200/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/54c4b0628-548010200/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/54c4b0628-548010200/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row54C4B0628N548010200

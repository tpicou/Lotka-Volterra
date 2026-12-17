import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row66C50A320N440500100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x66c50a320 0x440500100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x66c50a320 0x440500100
  (include_str "../../../research/six-species-classification/ring-rows/66c50a320-440500100/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/66c50a320-440500100/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/66c50a320-440500100/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row66C50A320N440500100

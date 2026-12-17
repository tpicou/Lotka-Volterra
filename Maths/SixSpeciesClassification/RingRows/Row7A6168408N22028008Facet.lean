import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row7A6168408N22028008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a6168408 0x22028008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a6168408 0x22028008
  (include_str "../../../research/six-species-classification/ring-rows/7a6168408-22028008/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/7a6168408-22028008/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/7a6168408-22028008/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row7A6168408N22028008

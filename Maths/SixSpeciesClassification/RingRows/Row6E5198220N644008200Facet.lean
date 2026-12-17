import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row6E5198220N644008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e5198220 0x644008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e5198220 0x644008200
  (include_str "../../../research/six-species-classification/ring-rows/6e5198220-644008200/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/6e5198220-644008200/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/6e5198220-644008200/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row6E5198220N644008200

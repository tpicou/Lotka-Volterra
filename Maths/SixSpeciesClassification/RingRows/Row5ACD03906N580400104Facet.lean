import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row5ACD03906N580400104

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5acd03906 0x580400104) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5acd03906 0x580400104
  (include_str "../../../research/six-species-classification/ring-rows/5acd03906-580400104/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/5acd03906-580400104/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/5acd03906-580400104/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row5ACD03906N580400104

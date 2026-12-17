import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row464198A30N20190020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x464198a30 0x20190020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x464198a30 0x20190020
  (include_str "../../../research/six-species-classification/ring-rows/464198a30-20190020/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/464198a30-20190020/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/464198a30-20190020/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row464198A30N20190020

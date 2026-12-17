import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row709C22518N600422010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x709c22518 0x600422010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x709c22518 0x600422010
  (include_str "../../../research/six-species-classification/ring-rows/709c22518-600422010/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/709c22518-600422010/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/709c22518-600422010/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row709C22518N600422010

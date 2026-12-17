import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6190420N4C2090000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7e6190420 0x4c2090000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7e6190420 0x4c2090000
  (include_str "../../../research/six-species-classification/two-loss/7e6190420-4c2090000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7e6190420-4c2090000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7e6190420-4c2090000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6190420N4C2090000

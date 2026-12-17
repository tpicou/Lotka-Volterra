import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7E34E2410N582480010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7e34e2410 0x582480010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7e34e2410 0x582480010
  (include_str "../../../research/six-species-classification/two-loss/7e34e2410-582480010/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7e34e2410-582480010/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7e34e2410-582480010/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7E34E2410N582480010

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3862410N582800010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a3862410 0x582800010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a3862410 0x582800010
  (include_str "../../../research/six-species-classification/two-loss/7a3862410-582800010/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a3862410-582800010/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a3862410-582800010/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3862410N582800010

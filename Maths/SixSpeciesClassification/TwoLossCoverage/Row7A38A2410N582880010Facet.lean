import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38A2410N582880010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a38a2410 0x582880010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a38a2410 0x582880010
  (include_str "../../../research/six-species-classification/two-loss/7a38a2410-582880010/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a38a2410-582880010/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a38a2410-582880010/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A38A2410N582880010

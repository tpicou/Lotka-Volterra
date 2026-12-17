import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row76E988220N36C100200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x76e988220 0x36c100200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x76e988220 0x36c100200
  (include_str "../../../research/six-species-classification/two-loss/76e988220-36c100200/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/76e988220-36c100200/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/76e988220-36c100200/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row76E988220N36C100200

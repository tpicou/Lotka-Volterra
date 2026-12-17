import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928848N2E9008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e9928848 0x2e9008000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e9928848 0x2e9008000
  (include_str "../../../research/six-species-classification/two-loss/6e9928848-2e9008000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e9928848-2e9008000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e9928848-2e9008000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928848N2E9008000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6910420N4C2810000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e6910420 0x4c2810000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e6910420 0x4c2810000
  (include_str "../../../research/six-species-classification/two-loss/6e6910420-4c2810000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e6910420-4c2810000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e6910420-4c2810000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6910420N4C2810000

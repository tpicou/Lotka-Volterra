import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6D10420N4C2C10000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e6d10420 0x4c2c10000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e6d10420 0x4c2c10000
  (include_str "../../../research/six-species-classification/two-loss/6e6d10420-4c2c10000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e6d10420-4c2c10000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e6d10420-4c2c10000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6D10420N4C2C10000

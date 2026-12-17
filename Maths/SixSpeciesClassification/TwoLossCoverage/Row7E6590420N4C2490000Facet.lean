import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6590420N4C2490000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7e6590420 0x4c2490000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7e6590420 0x4c2490000
  (include_str "../../../research/six-species-classification/two-loss/7e6590420-4c2490000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7e6590420-4c2490000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7e6590420-4c2490000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7E6590420N4C2490000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7AD810808N22C000808

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7ad810808 0x22c000808) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7ad810808 0x22c000808
  (include_str "../../../research/six-species-classification/two-loss/7ad810808-22c000808/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7ad810808-22c000808/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7ad810808-22c000808/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7AD810808N22C000808

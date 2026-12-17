import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A7810808N224000808

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a7810808 0x224000808) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a7810808 0x224000808
  (include_str "../../../research/six-species-classification/four-gain/7a7810808-224000808/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a7810808-224000808/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a7810808-224000808/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A7810808N224000808

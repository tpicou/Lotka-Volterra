import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A69A1104N3A6000004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a69a1104 0x3a6000004) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a69a1104 0x3a6000004
  (include_str "../../../research/six-species-classification/four-gain/7a69a1104-3a6000004/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a69a1104-3a6000004/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a69a1104-3a6000004/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A69A1104N3A6000004

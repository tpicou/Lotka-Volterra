import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourGainCoverage.Row7A39A1104N3A2000004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a39a1104 0x3a2000004) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a39a1104 0x3a2000004
  (include_str "../../../research/six-species-classification/four-gain-pair/7a39a1104-3a2000004/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain-pair/7a39a1104-3a2000004/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain-pair/7a39a1104-3a2000004/facet.rules")

end Maths.SixSpeciesClassification.FourGainCoverage.Row7A39A1104N3A2000004

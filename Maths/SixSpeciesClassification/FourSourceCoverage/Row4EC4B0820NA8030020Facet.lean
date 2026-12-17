import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4B0820NA8030020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec4b0820 0xa8030020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec4b0820 0xa8030020
  (include_str "../../../research/six-species-classification/four-gain/4ec4b0820-a8030020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec4b0820-a8030020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec4b0820-a8030020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4B0820NA8030020

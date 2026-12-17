import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC452820N68010800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec452820 0x68010800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec452820 0x68010800
  (include_str "../../../research/six-species-classification/four-gain/4ec452820-68010800/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec452820-68010800/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec452820-68010800/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC452820N68010800

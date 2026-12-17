import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6A9928848N2A9008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6a9928848 0x2a9008000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6a9928848 0x2a9008000
  (include_str "../../../research/six-species-classification/four-gain/6a9928848-2a9008000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6a9928848-2a9008000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6a9928848-2a9008000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6A9928848N2A9008000

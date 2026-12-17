import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6A990A808N2A9008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6a990a808 0x2a9008000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6a990a808 0x2a9008000
  (include_str "../../../research/six-species-classification/four-gain/6a990a808-2a9008000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6a990a808-2a9008000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6a990a808-2a9008000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6A990A808N2A9008000

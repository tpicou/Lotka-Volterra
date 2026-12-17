import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7AA862208N680022008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7aa862208 0x680022008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7aa862208 0x680022008
  (include_str "../../../research/six-species-classification/four-gain/7aa862208-680022008/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7aa862208-680022008/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7aa862208-680022008/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7AA862208N680022008

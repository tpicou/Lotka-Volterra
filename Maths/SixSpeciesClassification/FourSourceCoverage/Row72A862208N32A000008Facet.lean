import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row72A862208N32A000008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x72a862208 0x32a000008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x72a862208 0x32a000008
  (include_str "../../../research/six-species-classification/four-gain/72a862208-32a000008/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/72a862208-32a000008/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/72a862208-32a000008/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row72A862208N32A000008

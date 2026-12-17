import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EC552104N54C000100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ec552104 0x54c000100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ec552104 0x54c000100
  (include_str "../../../research/six-species-classification/four-gain/5ec552104-54c000100/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ec552104-54c000100/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ec552104-54c000100/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EC552104N54C000100

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6EC491208N64C000200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6ec491208 0x64c000200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6ec491208 0x64c000200
  (include_str "../../../research/six-species-classification/four-gain/6ec491208-64c000200/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6ec491208-64c000200/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6ec491208-64c000200/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6EC491208N64C000200

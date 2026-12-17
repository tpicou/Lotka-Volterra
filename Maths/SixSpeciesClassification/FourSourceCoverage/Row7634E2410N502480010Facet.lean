import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7634E2410N502480010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7634e2410 0x502480010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7634e2410 0x502480010
  (include_str "../../../research/six-species-classification/four-gain/7634e2410-502480010/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7634e2410-502480010/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7634e2410-502480010/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7634E2410N502480010

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7218A2410N500880010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7218a2410 0x500880010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7218a2410 0x500880010
  (include_str "../../../research/six-species-classification/four-gain/7218a2410-500880010/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7218a2410-500880010/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7218a2410-500880010/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7218A2410N500880010

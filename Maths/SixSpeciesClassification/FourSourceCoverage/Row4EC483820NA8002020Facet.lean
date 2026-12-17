import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC483820NA8002020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec483820 0xa8002020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec483820 0xa8002020
  (include_str "../../../research/six-species-classification/four-gain/4ec483820-a8002020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec483820-a8002020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec483820-a8002020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC483820NA8002020

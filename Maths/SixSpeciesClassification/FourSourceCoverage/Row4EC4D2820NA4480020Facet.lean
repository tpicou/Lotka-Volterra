import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4D2820NA4480020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec4d2820 0xa4480020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec4d2820 0xa4480020
  (include_str "../../../research/six-species-classification/four-gain/4ec4d2820-a4480020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec4d2820-a4480020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec4d2820-a4480020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC4D2820NA4480020

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC8D2820NA4880020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec8d2820 0xa4880020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec8d2820 0xa4880020
  (include_str "../../../research/six-species-classification/four-gain/4ec8d2820-a4880020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec8d2820-a4880020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec8d2820-a4880020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC8D2820NA4880020

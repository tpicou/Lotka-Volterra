import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21450N500400440

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5a8c21450 0x500400440) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5a8c21450 0x500400440
  (include_str "../../../research/six-species-classification/four-gain/5a8c21450-500400440/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5a8c21450-500400440/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5a8c21450-500400440/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5A8C21450N500400440

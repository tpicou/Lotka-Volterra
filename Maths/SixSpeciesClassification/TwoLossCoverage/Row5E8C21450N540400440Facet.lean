import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5E8C21450N540400440

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5e8c21450 0x540400440) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5e8c21450 0x540400440
  (include_str "../../../research/six-species-classification/two-loss/5e8c21450-540400440/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5e8c21450-540400440/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5e8c21450-540400440/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5E8C21450N540400440

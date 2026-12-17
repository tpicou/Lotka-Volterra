import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21450N541400440

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5e9c21450 0x541400440) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5e9c21450 0x541400440
  (include_str "../../../research/six-species-classification/two-loss/5e9c21450-541400440/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21450-541400440/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21450-541400440/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21450N541400440

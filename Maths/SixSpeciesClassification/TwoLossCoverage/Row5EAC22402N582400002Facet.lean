import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22402N582400002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5eac22402 0x582400002) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5eac22402 0x582400002
  (include_str "../../../research/six-species-classification/two-loss/5eac22402-582400002/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac22402-582400002/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac22402-582400002/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22402N582400002

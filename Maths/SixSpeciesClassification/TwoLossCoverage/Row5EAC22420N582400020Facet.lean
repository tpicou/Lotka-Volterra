import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N582400020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5eac22420 0x582400020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5eac22420 0x582400020
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-582400020/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-582400020/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-582400020/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N582400020

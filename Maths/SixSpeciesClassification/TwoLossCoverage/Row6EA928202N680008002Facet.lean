import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6EA928202N680008002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6ea928202 0x680008002) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6ea928202 0x680008002
  (include_str "../../../research/six-species-classification/two-loss/6ea928202-680008002/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6ea928202-680008002/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6ea928202-680008002/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6EA928202N680008002

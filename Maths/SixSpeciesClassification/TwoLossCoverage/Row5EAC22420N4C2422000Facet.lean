import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N4C2422000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5eac22420 0x4c2422000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5eac22420 0x4c2422000
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-4c2422000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-4c2422000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac22420-4c2422000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC22420N4C2422000

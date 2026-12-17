import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC12420N4C2412000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5eac12420 0x4c2412000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5eac12420 0x4c2412000
  (include_str "../../../research/six-species-classification/two-loss/5eac12420-4c2412000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5eac12420-4c2412000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5eac12420-4c2412000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5EAC12420N4C2412000

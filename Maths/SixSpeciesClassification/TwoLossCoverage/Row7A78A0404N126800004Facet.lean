import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A78A0404N126800004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a78a0404 0x126800004) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a78a0404 0x126800004
  (include_str "../../../research/six-species-classification/two-loss/7a78a0404-126800004/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a78a0404-126800004/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a78a0404-126800004/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A78A0404N126800004

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6EE908420N22A008020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6ee908420 0x22a008020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6ee908420 0x22a008020
  (include_str "../../../research/six-species-classification/two-loss/6ee908420-22a008020/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6ee908420-22a008020/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6ee908420-22a008020/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6EE908420N22A008020

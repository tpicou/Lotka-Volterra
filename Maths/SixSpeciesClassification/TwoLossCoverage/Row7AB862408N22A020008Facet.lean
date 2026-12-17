import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7AB862408N22A020008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7ab862408 0x22a020008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7ab862408 0x22a020008
  (include_str "../../../research/six-species-classification/two-loss/7ab862408-22a020008/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7ab862408-22a020008/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7ab862408-22a020008/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7AB862408N22A020008

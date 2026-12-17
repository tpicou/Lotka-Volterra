import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5ED1A0810N125100800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ed1a0810 0x125100800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ed1a0810 0x125100800
  (include_str "../../../research/six-species-classification/two-loss/5ed1a0810-125100800/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5ed1a0810-125100800/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5ed1a0810-125100800/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5ED1A0810N125100800

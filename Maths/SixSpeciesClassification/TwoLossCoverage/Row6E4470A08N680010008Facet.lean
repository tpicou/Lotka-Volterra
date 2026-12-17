import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E4470A08N680010008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e4470a08 0x680010008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e4470a08 0x680010008
  (include_str "../../../research/six-species-classification/two-loss/6e4470a08-680010008/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e4470a08-680010008/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e4470a08-680010008/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E4470A08N680010008

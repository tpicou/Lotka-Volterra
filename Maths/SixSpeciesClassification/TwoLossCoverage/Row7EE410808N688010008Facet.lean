import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7EE410808N688010008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7ee410808 0x688010008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7ee410808 0x688010008
  (include_str "../../../research/six-species-classification/two-loss/7ee410808-688010008/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7ee410808-688010008/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7ee410808-688010008/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7EE410808N688010008

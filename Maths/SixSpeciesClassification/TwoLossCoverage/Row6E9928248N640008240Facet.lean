import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928248N640008240

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e9928248 0x640008240) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e9928248 0x640008240
  (include_str "../../../research/six-species-classification/two-loss/6e9928248-640008240/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e9928248-640008240/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e9928248-640008240/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928248N640008240

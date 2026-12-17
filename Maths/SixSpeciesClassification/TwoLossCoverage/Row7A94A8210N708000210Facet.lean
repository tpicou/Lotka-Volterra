import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A94A8210N708000210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a94a8210 0x708000210) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a94a8210 0x708000210
  (include_str "../../../research/six-species-classification/two-loss/7a94a8210-708000210/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a94a8210-708000210/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a94a8210-708000210/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A94A8210N708000210

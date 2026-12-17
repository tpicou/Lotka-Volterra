import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A14A8210N700000210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a14a8210 0x700000210) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a14a8210 0x700000210
  (include_str "../../../research/six-species-classification/four-gain/7a14a8210-700000210/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a14a8210-700000210/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a14a8210-700000210/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A14A8210N700000210

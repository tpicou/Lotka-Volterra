import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6A9928248N600008240

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6a9928248 0x600008240) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6a9928248 0x600008240
  (include_str "../../../research/six-species-classification/four-gain/6a9928248-600008240/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6a9928248-600008240/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6a9928248-600008240/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6A9928248N600008240

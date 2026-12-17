import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row666898220N224000220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x666898220 0x224000220) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x666898220 0x224000220
  (include_str "../../../research/six-species-classification/four-gain/666898220-224000220/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/666898220-224000220/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/666898220-224000220/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row666898220N224000220

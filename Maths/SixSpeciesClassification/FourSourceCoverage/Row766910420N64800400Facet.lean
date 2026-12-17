import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row766910420N64800400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x766910420 0x64800400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x766910420 0x64800400
  (include_str "../../../research/six-species-classification/four-gain/766910420-64800400/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/766910420-64800400/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/766910420-64800400/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row766910420N64800400

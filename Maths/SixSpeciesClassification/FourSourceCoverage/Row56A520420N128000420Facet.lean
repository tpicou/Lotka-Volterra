import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56A520420N128000420

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56a520420 0x128000420) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56a520420 0x128000420
  (include_str "../../../research/six-species-classification/four-gain/56a520420-128000420/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56a520420-128000420/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56a520420-128000420/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56A520420N128000420

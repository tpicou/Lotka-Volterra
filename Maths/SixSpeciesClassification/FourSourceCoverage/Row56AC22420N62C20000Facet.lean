import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N62C20000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56ac22420 0x62c20000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56ac22420 0x62c20000
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-62c20000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-62c20000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ac22420-62c20000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC22420N62C20000

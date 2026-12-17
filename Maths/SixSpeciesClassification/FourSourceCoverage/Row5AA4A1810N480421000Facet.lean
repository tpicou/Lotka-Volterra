import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5AA4A1810N480421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5aa4a1810 0x480421000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5aa4a1810 0x480421000
  (include_str "../../../research/six-species-classification/four-gain/5aa4a1810-480421000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5aa4a1810-480421000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5aa4a1810-480421000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5AA4A1810N480421000

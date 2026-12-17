import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6E6950810N4C0850000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e6950810 0x4c0850000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e6950810 0x4c0850000
  (include_str "../../../research/six-species-classification/four-gain/6e6950810-4c0850000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6e6950810-4c0850000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6e6950810-4c0850000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6E6950810N4C0850000

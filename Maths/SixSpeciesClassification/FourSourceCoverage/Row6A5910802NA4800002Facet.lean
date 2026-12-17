import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6A5910802NA4800002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6a5910802 0xa4800002) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6a5910802 0xa4800002
  (include_str "../../../research/six-species-classification/four-gain/6a5910802-a4800002/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6a5910802-a4800002/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6a5910802-a4800002/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6A5910802NA4800002

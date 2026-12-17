import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7269A1104N326000004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7269a1104 0x326000004) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7269a1104 0x326000004
  (include_str "../../../research/six-species-classification/four-gain/7269a1104-326000004/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7269a1104-326000004/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7269a1104-326000004/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7269A1104N326000004

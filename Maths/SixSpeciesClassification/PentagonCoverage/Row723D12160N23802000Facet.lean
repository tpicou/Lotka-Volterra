import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.PentagonCoverage.Row723D12160N23802000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x723d12160 0x23802000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x723d12160 0x23802000
  (include_str "../../../research/six-species-classification/pentagon-rows/723d12160-23802000/facet.cnf")
  (include_str "../../../research/six-species-classification/pentagon-rows/723d12160-23802000/facet.lrat")
  (include_str "../../../research/six-species-classification/pentagon-rows/723d12160-23802000/facet.rules")

end Maths.SixSpeciesClassification.PentagonCoverage.Row723D12160N23802000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.PentagonCoverage.Row663D12160N63802000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x663d12160 0x63802000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x663d12160 0x63802000
  (include_str "../../../research/six-species-classification/pentagon-rows/663d12160-63802000/facet.cnf")
  (include_str "../../../research/six-species-classification/pentagon-rows/663d12160-63802000/facet.lrat")
  (include_str "../../../research/six-species-classification/pentagon-rows/663d12160-63802000/facet.rules")

end Maths.SixSpeciesClassification.PentagonCoverage.Row663D12160N63802000

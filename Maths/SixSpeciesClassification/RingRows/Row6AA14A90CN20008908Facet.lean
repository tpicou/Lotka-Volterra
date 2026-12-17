import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row6AA14A90CN20008908

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6aa14a90c 0x20008908) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6aa14a90c 0x20008908
  (include_str "../../../research/six-species-classification/ring-rows/6aa14a90c-20008908/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/6aa14a90c-20008908/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/6aa14a90c-20008908/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row6AA14A90CN20008908

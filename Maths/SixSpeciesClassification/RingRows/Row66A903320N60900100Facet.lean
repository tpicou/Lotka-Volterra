import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row66A903320N60900100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x66a903320 0x60900100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x66a903320 0x60900100
  (include_str "../../../research/six-species-classification/ring-rows/66a903320-60900100/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/66a903320-60900100/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/66a903320-60900100/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row66A903320N60900100

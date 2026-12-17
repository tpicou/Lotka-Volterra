import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row56C198328N54C008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56c198328 0x54c008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56c198328 0x54c008200
  (include_str "../../../research/six-species-classification/ring-rows/56c198328-54c008200/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/56c198328-54c008200/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/56c198328-54c008200/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row56C198328N54C008200

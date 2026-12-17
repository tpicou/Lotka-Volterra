import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row66C198328N64C008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x66c198328 0x64c008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x66c198328 0x64c008200
  (include_str "../../../research/six-species-classification/ring-rows/66c198328-64c008200/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/66c198328-64c008200/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/66c198328-64c008200/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row66C198328N64C008200

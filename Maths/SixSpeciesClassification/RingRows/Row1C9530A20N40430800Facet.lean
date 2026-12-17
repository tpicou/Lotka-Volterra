import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row1C9530A20N40430800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x1c9530a20 0x40430800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x1c9530a20 0x40430800
  (include_str "../../../research/six-species-classification/ring-rows/1c9530a20-40430800/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/1c9530a20-40430800/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/1c9530a20-40430800/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row1C9530A20N40430800

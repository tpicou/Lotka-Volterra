import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row34E4B0220N140490000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x34e4b0220 0x140490000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x34e4b0220 0x140490000
  (include_str "../../../research/six-species-classification/ring-rows/34e4b0220-140490000/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/34e4b0220-140490000/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/34e4b0220-140490000/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row34E4B0220N140490000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row589528C10N580408010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x589528c10 0x580408010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x589528c10 0x580408010
  (include_str "../../../research/six-species-classification/ring-rows/589528c10-580408010/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/589528c10-580408010/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/589528c10-580408010/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row589528C10N580408010

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row1C9528C10N180408010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x1c9528c10 0x180408010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x1c9528c10 0x180408010
  (include_str "../../../research/six-species-classification/ring-rows/1c9528c10-180408010/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/1c9528c10-180408010/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/1c9528c10-180408010/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row1C9528C10N180408010

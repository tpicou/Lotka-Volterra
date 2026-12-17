import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row7C9528C10N780408010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7c9528c10 0x780408010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7c9528c10 0x780408010
  (include_str "../../../research/six-species-classification/ring-rows/7c9528c10-780408010/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/7c9528c10-780408010/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/7c9528c10-780408010/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row7C9528C10N780408010

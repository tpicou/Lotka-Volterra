import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row3058B0A10N205020200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3058b0a10 0x205020200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3058b0a10 0x205020200
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-205020200/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-205020200/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/3058b0a10-205020200/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row3058B0A10N205020200

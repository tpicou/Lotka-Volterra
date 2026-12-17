import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row74EC52120N640412000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x74ec52120 0x640412000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x74ec52120 0x640412000
  (include_str "../../../research/six-species-classification/ring-rows/74ec52120-640412000/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/74ec52120-640412000/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/74ec52120-640412000/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row74EC52120N640412000

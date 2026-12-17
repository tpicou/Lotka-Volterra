import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row4E5198220N444008200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4e5198220 0x444008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4e5198220 0x444008200
  (include_str "../../../research/six-species-classification/ring-rows/4e5198220-444008200/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/4e5198220-444008200/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/4e5198220-444008200/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row4E5198220N444008200

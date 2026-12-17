import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row5CC4A8810

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5cc4a8810 0x18c000000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5cc4a8810 0x18c000000
  (include_str "../../../research/six-species-classification/condensed-facets/5cc4a8810-18c000000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/5cc4a8810-18c000000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/5cc4a8810-18c000000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row5CC4A8810

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row589528C10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x589528c10 0x428810) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x589528c10 0x428810
  (include_str "../../../research/six-species-classification/condensed-facets/589528c10-428810/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/589528c10-428810/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/589528c10-428810/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row589528C10

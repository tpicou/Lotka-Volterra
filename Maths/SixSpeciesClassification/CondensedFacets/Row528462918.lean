import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row528462918

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x528462918 0x128000108) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x528462918 0x128000108
  (include_str "../../../research/six-species-classification/condensed-facets/528462918-128000108/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/528462918-128000108/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/528462918-128000108/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row528462918

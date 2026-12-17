import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row7A6158808N784008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a6158808 0x784008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a6158808 0x784008008
  (include_str "../../../research/six-species-classification/condensed-facets/7a6158808-784008008/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/7a6158808-784008008/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/7a6158808-784008008/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row7A6158808N784008008

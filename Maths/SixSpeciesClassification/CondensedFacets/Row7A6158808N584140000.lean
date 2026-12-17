import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row7A6158808N584140000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a6158808 0x584140000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a6158808 0x584140000
  (include_str "../../../research/six-species-classification/condensed-facets/7a6158808-584140000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/7a6158808-584140000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/7a6158808-584140000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row7A6158808N584140000

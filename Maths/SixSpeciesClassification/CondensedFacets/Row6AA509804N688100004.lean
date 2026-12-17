import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row6AA509804N688100004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6aa509804 0x688100004) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6aa509804 0x688100004
  (include_str "../../../research/six-species-classification/condensed-facets/6aa509804-688100004/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/6aa509804-688100004/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/6aa509804-688100004/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row6AA509804N688100004

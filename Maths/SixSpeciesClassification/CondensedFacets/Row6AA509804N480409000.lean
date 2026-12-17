import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row6AA509804N480409000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6aa509804 0x480409000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6aa509804 0x480409000
  (include_str "../../../research/six-species-classification/condensed-facets/6aa509804-480409000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/6aa509804-480409000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/6aa509804-480409000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row6AA509804N480409000

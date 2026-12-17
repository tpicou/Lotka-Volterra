import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row76C198220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x76c198220 0x74c008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x76c198220 0x74c008200
  (include_str "../../../research/six-species-classification/condensed-facets/76c198220-74c008200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/76c198220-74c008200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/76c198220-74c008200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row76C198220

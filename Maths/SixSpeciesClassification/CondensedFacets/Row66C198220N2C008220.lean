import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row66C198220N2C008220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x66c198220 0x2c008220) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x66c198220 0x2c008220
  (include_str "../../../research/six-species-classification/condensed-facets/66c198220-2c008220/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/66c198220-2c008220/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/66c198220-2c008220/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row66C198220N2C008220

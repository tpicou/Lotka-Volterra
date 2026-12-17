import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row72A168C08

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x72a168c08 0x700008408) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x72a168c08 0x700008408
  (include_str "../../../research/six-species-classification/condensed-facets/72a168c08-700008408/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/72a168c08-700008408/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/72a168c08-700008408/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row72A168C08

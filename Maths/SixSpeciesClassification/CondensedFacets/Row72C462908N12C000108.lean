import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row72C462908N12C000108

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x72c462908 0x12c000108) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x72c462908 0x12c000108
  (include_str "../../../research/six-species-classification/condensed-facets/72c462908-12c000108/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/72c462908-12c000108/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/72c462908-12c000108/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row72C462908N12C000108

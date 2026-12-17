import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row7AA168408

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7aa168408 0x32a008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7aa168408 0x32a008008
  (include_str "../../../research/six-species-classification/condensed-facets/7aa168408-32a008008/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/7aa168408-32a008008/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/7aa168408-32a008008/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row7AA168408

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row5AA168408N12A008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5aa168408 0x12a008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5aa168408 0x12a008008
  (include_str "../../../research/six-species-classification/condensed-facets/5aa168408-12a008008/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/5aa168408-12a008008/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/5aa168408-12a008008/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row5AA168408N12A008008

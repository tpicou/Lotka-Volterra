import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row5AA168408N122140000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5aa168408 0x122140000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5aa168408 0x122140000
  (include_str "../../../research/six-species-classification/condensed-facets/5aa168408-122140000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/5aa168408-122140000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/5aa168408-122140000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row5AA168408N122140000

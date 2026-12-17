import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row464198A30

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x464198a30 0x20018220) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x464198a30 0x20018220
  (include_str "../../../research/six-species-classification/condensed-facets/464198a30-20018220/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/464198a30-20018220/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/464198a30-20018220/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row464198A30

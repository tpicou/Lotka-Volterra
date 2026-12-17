import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3A5992C24

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3a5992c24 0x810c00) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3a5992c24 0x810c00
  (include_str "../../../research/six-species-classification/condensed-facets/3a5992c24-810c00/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3a5992c24-810c00/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3a5992c24-810c00/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3A5992C24

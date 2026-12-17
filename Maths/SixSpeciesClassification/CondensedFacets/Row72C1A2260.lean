import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row72C1A2260

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x72c1a2260 0x200a2000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x72c1a2260 0x200a2000
  (include_str "../../../research/six-species-classification/condensed-facets/72c1a2260-200a2000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/72c1a2260-200a2000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/72c1a2260-200a2000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row72C1A2260

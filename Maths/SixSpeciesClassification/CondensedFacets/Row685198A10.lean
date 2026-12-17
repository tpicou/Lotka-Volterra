import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row685198A10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x685198a10 0x80190010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x685198a10 0x80190010
  (include_str "../../../research/six-species-classification/condensed-facets/685198a10-80190010/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/685198a10-80190010/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/685198a10-80190010/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row685198A10

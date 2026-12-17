import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row36ACA1404N20A021000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x36aca1404 0x20a021000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x36aca1404 0x20a021000
  (include_str "../../../research/six-species-classification/condensed-facets/36aca1404-20a021000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/36aca1404-20a021000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/36aca1404-20a021000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row36ACA1404N20A021000

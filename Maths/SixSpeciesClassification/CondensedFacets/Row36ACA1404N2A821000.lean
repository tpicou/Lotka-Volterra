import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row36ACA1404N2A821000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x36aca1404 0x2a821000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x36aca1404 0x2a821000
  (include_str "../../../research/six-species-classification/condensed-facets/36aca1404-2a821000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/36aca1404-2a821000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/36aca1404-2a821000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row36ACA1404N2A821000

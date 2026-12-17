import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row1CB530808

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x1cb530808 0x180500000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x1cb530808 0x180500000
  (include_str "../../../research/six-species-classification/condensed-facets/1cb530808-180500000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/1cb530808-180500000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/1cb530808-180500000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row1CB530808

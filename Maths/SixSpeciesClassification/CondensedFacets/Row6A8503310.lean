import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row6A8503310

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6a8503310 0x400500100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6a8503310 0x400500100
  (include_str "../../../research/six-species-classification/condensed-facets/6a8503310-400500100/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/6a8503310-400500100/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/6a8503310-400500100/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row6A8503310

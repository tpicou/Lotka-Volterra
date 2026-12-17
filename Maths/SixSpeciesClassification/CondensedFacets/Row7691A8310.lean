import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row7691A8310

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7691a8310 0x329008200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7691a8310 0x329008200
  (include_str "../../../research/six-species-classification/condensed-facets/7691a8310-329008200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/7691a8310-329008200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/7691a8310-329008200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row7691A8310

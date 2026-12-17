import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3AA168C0C

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3aa168c0c 0x382008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3aa168c0c 0x382008008
  (include_str "../../../research/six-species-classification/condensed-facets/3aa168c0c-382008008/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3aa168c0c-382008008/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3aa168c0c-382008008/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3AA168C0C

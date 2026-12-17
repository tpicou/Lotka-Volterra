import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3A59B0210N105980000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3a59b0210 0x105980000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3a59b0210 0x105980000
  (include_str "../../../research/six-species-classification/condensed-facets/3a59b0210-105980000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3a59b0210-105980000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3a59b0210-105980000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3A59B0210N105980000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row2E6C98804

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x2e6c98804 0x280018000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x2e6c98804 0x280018000
  (include_str "../../../research/six-species-classification/condensed-facets/2e6c98804-280018000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/2e6c98804-280018000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/2e6c98804-280018000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row2E6C98804

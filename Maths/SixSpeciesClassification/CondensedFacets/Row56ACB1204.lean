import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row56ACB1204

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56acb1204 0x20ca1000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56acb1204 0x20ca1000
  (include_str "../../../research/six-species-classification/condensed-facets/56acb1204-20ca1000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/56acb1204-20ca1000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/56acb1204-20ca1000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row56ACB1204

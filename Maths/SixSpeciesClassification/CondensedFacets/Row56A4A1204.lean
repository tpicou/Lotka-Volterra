import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row56A4A1204

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56a4a1204 0x204a1000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56a4a1204 0x204a1000
  (include_str "../../../research/six-species-classification/condensed-facets/56a4a1204-204a1000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/56a4a1204-204a1000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/56a4a1204-204a1000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row56A4A1204

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row6AC158A08

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6ac158a08 0x2c008808) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6ac158a08 0x2c008808
  (include_str "../../../research/six-species-classification/condensed-facets/6ac158a08-2c008808/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/6ac158a08-2c008808/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/6ac158a08-2c008808/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row6AC158A08

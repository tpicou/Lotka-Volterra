import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row54C4B0220N548010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x54c4b0220 0x548010200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x54c4b0220 0x548010200
  (include_str "../../../research/six-species-classification/condensed-facets/54c4b0220-548010200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/54c4b0220-548010200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/54c4b0220-548010200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row54C4B0220N548010200

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row54AC28510

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x54ac28510 0xc20400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x54ac28510 0xc20400
  (include_str "../../../research/six-species-classification/condensed-facets/54ac28510-c20400/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/54ac28510-c20400/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/54ac28510-c20400/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row54AC28510

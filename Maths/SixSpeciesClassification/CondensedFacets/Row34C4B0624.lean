import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row34C4B0624

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x34c4b0624 0x8030220) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x34c4b0624 0x8030220
  (include_str "../../../research/six-species-classification/condensed-facets/34c4b0624-8030220/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/34c4b0624-8030220/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/34c4b0624-8030220/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row34C4B0624

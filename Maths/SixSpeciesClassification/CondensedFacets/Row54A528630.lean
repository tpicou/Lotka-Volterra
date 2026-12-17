import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row54A528630

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x54a528630 0x428420) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x54a528630 0x428420
  (include_str "../../../research/six-species-classification/condensed-facets/54a528630-428420/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/54a528630-428420/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/54a528630-428420/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row54A528630

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3A39B0520

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3a39b0520 0x830400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3a39b0520 0x830400
  (include_str "../../../research/six-species-classification/condensed-facets/3a39b0520-830400/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3a39b0520-830400/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3a39b0520-830400/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3A39B0520

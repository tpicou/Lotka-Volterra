import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row76950A320

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x76950a320 0x748100100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x76950a320 0x748100100
  (include_str "../../../research/six-species-classification/condensed-facets/76950a320-748100100/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/76950a320-748100100/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/76950a320-748100100/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row76950A320

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row66950A320N648100100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x66950a320 0x648100100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x66950a320 0x648100100
  (include_str "../../../research/six-species-classification/condensed-facets/66950a320-648100100/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/66950a320-648100100/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/66950a320-648100100/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row66950A320N648100100

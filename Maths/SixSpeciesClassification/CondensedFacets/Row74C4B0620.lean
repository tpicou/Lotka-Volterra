import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row74C4B0620

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x74c4b0620 0x748010200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x74c4b0620 0x748010200
  (include_str "../../../research/six-species-classification/condensed-facets/74c4b0620-748010200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/74c4b0620-748010200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/74c4b0620-748010200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row74C4B0620

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row56C198220N440018200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56c198220 0x440018200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56c198220 0x440018200
  (include_str "../../../research/six-species-classification/condensed-facets/56c198220-440018200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/56c198220-440018200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/56c198220-440018200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row56C198220N440018200

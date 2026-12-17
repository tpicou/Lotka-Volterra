import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row70AC21604N600421400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x70ac21604 0x600421400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x70ac21604 0x600421400
  (include_str "../../../research/six-species-classification/condensed-facets/70ac21604-600421400/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/70ac21604-600421400/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/70ac21604-600421400/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row70AC21604N600421400

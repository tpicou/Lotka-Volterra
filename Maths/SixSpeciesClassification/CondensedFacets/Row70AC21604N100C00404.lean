import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row70AC21604N100C00404

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x70ac21604 0x100c00404) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x70ac21604 0x100c00404
  (include_str "../../../research/six-species-classification/condensed-facets/70ac21604-100c00404/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/70ac21604-100c00404/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/70ac21604-100c00404/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row70AC21604N100C00404

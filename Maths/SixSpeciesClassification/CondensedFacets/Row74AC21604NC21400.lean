import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row74AC21604NC21400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x74ac21604 0xc21400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x74ac21604 0xc21400
  (include_str "../../../research/six-species-classification/condensed-facets/74ac21604-c21400/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/74ac21604-c21400/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/74ac21604-c21400/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row74AC21604NC21400

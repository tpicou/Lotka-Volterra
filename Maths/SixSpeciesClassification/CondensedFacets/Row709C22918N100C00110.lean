import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row709C22918N100C00110

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x709c22918 0x100c00110) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x709c22918 0x100c00110
  (include_str "../../../research/six-species-classification/condensed-facets/709c22918-100c00110/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/709c22918-100c00110/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/709c22918-100c00110/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row709C22918N100C00110

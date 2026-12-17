import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row5684A1604N408021200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5684a1604 0x408021200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5684a1604 0x408021200
  (include_str "../../../research/six-species-classification/condensed-facets/5684a1604-408021200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/5684a1604-408021200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/5684a1604-408021200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row5684A1604N408021200

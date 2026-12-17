import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row14A528C20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x14a528c20 0x520420) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x14a528c20 0x520420
  (include_str "../../../research/six-species-classification/condensed-facets/14a528c20-520420/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/14a528c20-520420/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/14a528c20-520420/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row14A528C20

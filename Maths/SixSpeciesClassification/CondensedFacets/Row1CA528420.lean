import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row1CA528420

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x1ca528420 0x14a008000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x1ca528420 0x14a008000
  (include_str "../../../research/six-species-classification/condensed-facets/1ca528420-14a008000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/1ca528420-14a008000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/1ca528420-14a008000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row1CA528420

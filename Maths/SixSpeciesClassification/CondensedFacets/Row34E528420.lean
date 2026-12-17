import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row34E528420

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x34e528420 0x14e100000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x34e528420 0x14e100000
  (include_str "../../../research/six-species-classification/condensed-facets/34e528420-14e100000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/34e528420-14e100000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/34e528420-14e100000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row34E528420

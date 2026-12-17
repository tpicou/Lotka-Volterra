import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row74A528420N740408400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x74a528420 0x740408400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x74a528420 0x740408400
  (include_str "../../../research/six-species-classification/condensed-facets/74a528420-740408400/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/74a528420-740408400/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/74a528420-740408400/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row74A528420N740408400

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row2CEC52120

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x2cec52120 0x240412000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x2cec52120 0x240412000
  (include_str "../../../research/six-species-classification/condensed-facets/2cec52120-240412000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/2cec52120-240412000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/2cec52120-240412000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row2CEC52120

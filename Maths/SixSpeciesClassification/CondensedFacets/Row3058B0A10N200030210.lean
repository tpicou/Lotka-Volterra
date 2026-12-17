import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3058B0A10N200030210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3058b0a10 0x200030210) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3058b0a10 0x200030210
  (include_str "../../../research/six-species-classification/condensed-facets/3058b0a10-200030210/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3058b0a10-200030210/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3058b0a10-200030210/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3058B0A10N200030210

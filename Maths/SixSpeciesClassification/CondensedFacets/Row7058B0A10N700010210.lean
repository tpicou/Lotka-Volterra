import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row7058B0A10N700010210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7058b0a10 0x700010210) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7058b0a10 0x700010210
  (include_str "../../../research/six-species-classification/condensed-facets/7058b0a10-700010210/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/7058b0a10-700010210/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/7058b0a10-700010210/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row7058B0A10N700010210

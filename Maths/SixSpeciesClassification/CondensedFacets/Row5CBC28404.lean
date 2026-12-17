import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row5CBC28404

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5cbc28404 0xa028000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5cbc28404 0xa028000
  (include_str "../../../research/six-species-classification/condensed-facets/5cbc28404-a028000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/5cbc28404-a028000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/5cbc28404-a028000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row5CBC28404

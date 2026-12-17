import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row58C468C30

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x58c468c30 0x8028800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x58c468c30 0x8028800
  (include_str "../../../research/six-species-classification/condensed-facets/58c468c30-8028800/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/58c468c30-8028800/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/58c468c30-8028800/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row58C468C30

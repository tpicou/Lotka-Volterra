import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row38C452918

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x38c452918 0x88012008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x38c452918 0x88012008
  (include_str "../../../research/six-species-classification/condensed-facets/38c452918-88012008/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/38c452918-88012008/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/38c452918-88012008/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row38C452918

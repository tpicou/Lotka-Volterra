import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row685918A10

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x685918a10 0x910810) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x685918a10 0x910810
  (include_str "../../../research/six-species-classification/condensed-facets/685918a10-910810/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/685918a10-910810/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/685918a10-910810/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row685918A10

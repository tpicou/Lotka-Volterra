import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row34C4B0620N348010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x34c4b0620 0x348010200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x34c4b0620 0x348010200
  (include_str "../../../research/six-species-classification/condensed-facets/34c4b0620-348010200/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/34c4b0620-348010200/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/34c4b0620-348010200/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row34C4B0620N348010200

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row1CE4B0220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x1ce4b0220 0x140490000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x1ce4b0220 0x140490000
  (include_str "../../../research/six-species-classification/condensed-facets/1ce4b0220-140490000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/1ce4b0220-140490000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/1ce4b0220-140490000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row1CE4B0220

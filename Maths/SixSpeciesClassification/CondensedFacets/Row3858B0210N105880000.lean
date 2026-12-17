import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3858B0210N105880000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3858b0210 0x105880000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3858b0210 0x105880000
  (include_str "../../../research/six-species-classification/condensed-facets/3858b0210-105880000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3858b0210-105880000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3858b0210-105880000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3858B0210N105880000

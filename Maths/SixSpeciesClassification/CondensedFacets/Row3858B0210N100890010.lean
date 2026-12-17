import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row3858B0210N100890010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3858b0210 0x100890010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3858b0210 0x100890010
  (include_str "../../../research/six-species-classification/condensed-facets/3858b0210-100890010/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/3858b0210-100890010/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/3858b0210-100890010/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row3858B0210N100890010

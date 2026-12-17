import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row6E950A120

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e950a120 0x64800a000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e950a120 0x64800a000
  (include_str "../../../research/six-species-classification/condensed-facets/6e950a120-64800a000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/6e950a120-64800a000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/6e950a120-64800a000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row6E950A120

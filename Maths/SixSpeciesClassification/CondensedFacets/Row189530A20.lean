import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row189530A20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x189530a20 0x430800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x189530a20 0x430800
  (include_str "../../../research/six-species-classification/condensed-facets/189530a20-430800/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/189530a20-430800/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/189530a20-430800/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row189530A20

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row7291A8330

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7291a8330 0x700008210) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7291a8330 0x700008210
  (include_str "../../../research/six-species-classification/condensed-facets/7291a8330-700008210/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/7291a8330-700008210/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/7291a8330-700008210/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row7291A8330

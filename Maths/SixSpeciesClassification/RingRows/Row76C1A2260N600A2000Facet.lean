import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row76C1A2260N600A2000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x76c1a2260 0x600a2000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x76c1a2260 0x600a2000
  (include_str "../../../research/six-species-classification/ring-rows/76c1a2260-600a2000/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/76c1a2260-600a2000/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/76c1a2260-600a2000/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row76C1A2260N600A2000

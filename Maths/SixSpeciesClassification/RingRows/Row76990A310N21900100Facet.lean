import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row76990A310N21900100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x76990a310 0x21900100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x76990a310 0x21900100
  (include_str "../../../research/six-species-classification/ring-rows/76990a310-21900100/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/76990a310-21900100/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/76990a310-21900100/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row76990A310N21900100

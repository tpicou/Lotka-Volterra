import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row6E950A120N648100100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e950a120 0x648100100) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e950a120 0x648100100
  (include_str "../../../research/six-species-classification/ring-rows/6e950a120-648100100/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/6e950a120-648100100/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/6e950a120-648100100/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row6E950A120N648100100

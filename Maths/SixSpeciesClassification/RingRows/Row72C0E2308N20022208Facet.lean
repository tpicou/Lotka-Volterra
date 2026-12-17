import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row72C0E2308N20022208

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x72c0e2308 0x20022208) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x72c0e2308 0x20022208
  (include_str "../../../research/six-species-classification/ring-rows/72c0e2308-20022208/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/72c0e2308-20022208/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/72c0e2308-20022208/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row72C0E2308N20022208

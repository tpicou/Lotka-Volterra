import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row7EC158A08N78C008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7ec158a08 0x78c008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7ec158a08 0x78c008008
  (include_str "../../../research/six-species-classification/ring-rows/7ec158a08-78c008008/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/7ec158a08-78c008008/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/7ec158a08-78c008008/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row7EC158A08N78C008008

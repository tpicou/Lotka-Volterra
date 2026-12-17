import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row6EC158A08N68C008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6ec158a08 0x68c008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6ec158a08 0x68c008008
  (include_str "../../../research/six-species-classification/ring-rows/6ec158a08-68c008008/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/6ec158a08-68c008008/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/6ec158a08-68c008008/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row6EC158A08N68C008008

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row5EC158A08N58C008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ec158a08 0x58c008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ec158a08 0x58c008008
  (include_str "../../../research/six-species-classification/ring-rows/5ec158a08-58c008008/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/5ec158a08-58c008008/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/5ec158a08-58c008008/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row5EC158A08N58C008008

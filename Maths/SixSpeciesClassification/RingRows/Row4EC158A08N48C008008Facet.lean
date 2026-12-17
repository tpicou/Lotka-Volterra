import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row4EC158A08N48C008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec158a08 0x48c008008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec158a08 0x48c008008
  (include_str "../../../research/six-species-classification/ring-rows/4ec158a08-48c008008/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/4ec158a08-48c008008/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/4ec158a08-48c008008/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row4EC158A08N48C008008

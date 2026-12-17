import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row5CC468C20N48028800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5cc468c20 0x48028800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5cc468c20 0x48028800
  (include_str "../../../research/six-species-classification/ring-rows/5cc468c20-48028800/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/5cc468c20-48028800/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/5cc468c20-48028800/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row5CC468C20N48028800

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.PentagonCoverage.Row6A5509A20N25100800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6a5509a20 0x25100800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6a5509a20 0x25100800
  (include_str "../../../research/six-species-classification/pentagon-rows/6a5509a20-25100800/facet.cnf")
  (include_str "../../../research/six-species-classification/pentagon-rows/6a5509a20-25100800/facet.lrat")
  (include_str "../../../research/six-species-classification/pentagon-rows/6a5509a20-25100800/facet.rules")

end Maths.SixSpeciesClassification.PentagonCoverage.Row6A5509A20N25100800

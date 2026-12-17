import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.PentagonCoverage.Row6E5509A20N65100800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6e5509a20 0x65100800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6e5509a20 0x65100800
  (include_str "../../../research/six-species-classification/pentagon-rows/6e5509a20-65100800/facet.cnf")
  (include_str "../../../research/six-species-classification/pentagon-rows/6e5509a20-65100800/facet.lrat")
  (include_str "../../../research/six-species-classification/pentagon-rows/6e5509a20-65100800/facet.rules")

end Maths.SixSpeciesClassification.PentagonCoverage.Row6E5509A20N65100800

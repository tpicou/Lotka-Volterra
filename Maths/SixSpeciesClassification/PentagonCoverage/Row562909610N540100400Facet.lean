import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.PentagonCoverage.Row562909610N540100400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x562909610 0x540100400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x562909610 0x540100400
  (include_str "../../../research/six-species-classification/pentagon-rows/562909610-540100400/facet.cnf")
  (include_str "../../../research/six-species-classification/pentagon-rows/562909610-540100400/facet.lrat")
  (include_str "../../../research/six-species-classification/pentagon-rows/562909610-540100400/facet.rules")

end Maths.SixSpeciesClassification.PentagonCoverage.Row562909610N540100400

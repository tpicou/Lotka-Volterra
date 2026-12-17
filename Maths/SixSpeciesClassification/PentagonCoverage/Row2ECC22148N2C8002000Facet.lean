import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.PentagonCoverage.Row2ECC22148N2C8002000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x2ecc22148 0x2c8002000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x2ecc22148 0x2c8002000
  (include_str "../../../research/six-species-classification/pentagon-rows/2ecc22148-2c8002000/facet.cnf")
  (include_str "../../../research/six-species-classification/pentagon-rows/2ecc22148-2c8002000/facet.lrat")
  (include_str "../../../research/six-species-classification/pentagon-rows/2ecc22148-2c8002000/facet.rules")

end Maths.SixSpeciesClassification.PentagonCoverage.Row2ECC22148N2C8002000

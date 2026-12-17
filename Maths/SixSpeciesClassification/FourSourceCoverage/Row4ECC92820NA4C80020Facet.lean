import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4ECC92820NA4C80020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ecc92820 0xa4c80020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ecc92820 0xa4c80020
  (include_str "../../../research/six-species-classification/four-gain/4ecc92820-a4c80020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ecc92820-a4c80020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ecc92820-a4c80020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4ECC92820NA4C80020

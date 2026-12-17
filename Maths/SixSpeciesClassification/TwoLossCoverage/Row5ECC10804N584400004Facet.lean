import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5ECC10804N584400004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ecc10804 0x584400004) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ecc10804 0x584400004
  (include_str "../../../research/six-species-classification/two-loss/5ecc10804-584400004/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5ecc10804-584400004/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5ecc10804-584400004/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5ECC10804N584400004

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC4B0220N648010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6ec4b0220 0x648010200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6ec4b0220 0x648010200
  (include_str "../../../research/six-species-classification/two-loss/6ec4b0220-648010200/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6ec4b0220-648010200/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6ec4b0220-648010200/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6EC4B0220N648010200

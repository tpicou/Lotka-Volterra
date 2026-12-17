import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row766590420N544500400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x766590420 0x544500400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x766590420 0x544500400
  (include_str "../../../research/six-species-classification/two-loss/766590420-544500400/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/766590420-544500400/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/766590420-544500400/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row766590420N544500400

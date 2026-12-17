import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row766990420N544900400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x766990420 0x544900400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x766990420 0x544900400
  (include_str "../../../research/six-species-classification/two-loss/766990420-544900400/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/766990420-544900400/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/766990420-544900400/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row766990420N544900400

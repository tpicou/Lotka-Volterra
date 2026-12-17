import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row766190420N544100400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x766190420 0x544100400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x766190420 0x544100400
  (include_str "../../../research/six-species-classification/two-loss/766190420-544100400/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/766190420-544100400/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/766190420-544100400/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row766190420N544100400

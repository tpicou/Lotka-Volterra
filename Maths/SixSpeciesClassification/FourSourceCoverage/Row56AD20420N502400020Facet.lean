import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AD20420N502400020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x56ad20420 0x502400020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x56ad20420 0x502400020
  (include_str "../../../research/six-species-classification/four-gain/56ad20420-502400020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ad20420-502400020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ad20420-502400020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AD20420N502400020

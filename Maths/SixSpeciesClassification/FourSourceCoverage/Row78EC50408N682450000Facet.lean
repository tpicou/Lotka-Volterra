import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row78EC50408N682450000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x78ec50408 0x682450000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x78ec50408 0x682450000
  (include_str "../../../research/six-species-classification/four-gain/78ec50408-682450000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/78ec50408-682450000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/78ec50408-682450000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row78EC50408N682450000

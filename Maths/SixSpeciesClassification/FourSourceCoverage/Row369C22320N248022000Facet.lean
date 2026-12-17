import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row369C22320N248022000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x369c22320 0x248022000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x369c22320 0x248022000
  (include_str "../../../research/six-species-classification/four-gain/369c22320-248022000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/369c22320-248022000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/369c22320-248022000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row369C22320N248022000

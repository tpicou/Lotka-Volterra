import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N122500020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ea520420 0x122500020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ea520420 0x122500020
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-122500020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-122500020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-122500020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N122500020

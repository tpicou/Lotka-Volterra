import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA462420N62460000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ea462420 0x62460000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ea462420 0x62460000
  (include_str "../../../research/six-species-classification/four-gain/5ea462420-62460000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea462420-62460000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea462420-62460000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA462420N62460000

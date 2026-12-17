import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6668A1420N62821000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x6668a1420 0x62821000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x6668a1420 0x62821000
  (include_str "../../../research/six-species-classification/four-gain/6668a1420-62821000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6668a1420-62821000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6668a1420-62821000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6668A1420N62821000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row3A6970804N184940000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3a6970804 0x184940000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3a6970804 0x184940000
  (include_str "../../../research/six-species-classification/four-gain/3a6970804-184940000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/3a6970804-184940000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/3a6970804-184940000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row3A6970804N184940000

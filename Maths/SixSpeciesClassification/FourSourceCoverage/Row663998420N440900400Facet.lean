import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row663998420N440900400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x663998420 0x440900400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x663998420 0x440900400
  (include_str "../../../research/six-species-classification/four-gain/663998420-440900400/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/663998420-440900400/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/663998420-440900400/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row663998420N440900400

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row66A928620N26A008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x66a928620 0x26a008000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x66a928620 0x26a008000
  (include_str "../../../research/six-species-classification/four-gain/66a928620-26a008000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/66a928620-26a008000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/66a928620-26a008000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row66A928620N26A008000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7A3862408N222020008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7a3862408 0x222020008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7a3862408 0x222020008
  (include_str "../../../research/six-species-classification/four-gain/7a3862408-222020008/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7a3862408-222020008/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7a3862408-222020008/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7A3862408N222020008

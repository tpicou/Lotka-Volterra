import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row666908420N222008020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x666908420 0x222008020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x666908420 0x222008020
  (include_str "../../../research/six-species-classification/four-gain/666908420-222008020/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/666908420-222008020/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/666908420-222008020/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row666908420N222008020

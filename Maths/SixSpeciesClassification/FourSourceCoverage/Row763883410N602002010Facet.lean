import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row763883410N602002010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x763883410 0x602002010) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x763883410 0x602002010
  (include_str "../../../research/six-species-classification/four-gain/763883410-602002010/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/763883410-602002010/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/763883410-602002010/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row763883410N602002010

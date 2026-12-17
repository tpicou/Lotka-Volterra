import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC470C20N68030800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x4ec470c20 0x68030800) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x4ec470c20 0x68030800
  (include_str "../../../research/six-species-classification/four-gain/4ec470c20-68030800/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec470c20-68030800/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec470c20-68030800/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC470C20N68030800

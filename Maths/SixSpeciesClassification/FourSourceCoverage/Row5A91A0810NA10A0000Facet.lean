import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5A91A0810NA10A0000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5a91a0810 0xa10a0000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5a91a0810 0xa10a0000
  (include_str "../../../research/six-species-classification/four-gain/5a91a0810-a10a0000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5a91a0810-a10a0000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5a91a0810-a10a0000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5A91A0810NA10A0000

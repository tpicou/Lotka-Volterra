import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7AB862208N3AA000008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7ab862208 0x3aa000008) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7ab862208 0x3aa000008
  (include_str "../../../research/six-species-classification/four-gain/7ab862208-3aa000008/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7ab862208-3aa000008/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7ab862208-3aa000008/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7AB862208N3AA000008

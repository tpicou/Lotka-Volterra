import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row569C62520N440422000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x569c62520 0x440422000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x569c62520 0x440422000
  (include_str "../../../research/six-species-classification/four-gain/569c62520-440422000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/569c62520-440422000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/569c62520-440422000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row569C62520N440422000

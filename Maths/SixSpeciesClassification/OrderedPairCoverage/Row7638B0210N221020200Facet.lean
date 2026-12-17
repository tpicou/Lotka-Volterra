import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.OrderedPairCoverage.Row7638B0210N221020200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7638b0210 0x221020200) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7638b0210 0x221020200
  (include_str "../../../research/six-species-classification/ordered-pair/7638b0210-221020200/facet.cnf")
  (include_str "../../../research/six-species-classification/ordered-pair/7638b0210-221020200/facet.lrat")
  (include_str "../../../research/six-species-classification/ordered-pair/7638b0210-221020200/facet.rules")

end Maths.SixSpeciesClassification.OrderedPairCoverage.Row7638B0210N221020200

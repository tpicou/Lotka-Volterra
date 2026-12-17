import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row76A508420N648008400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x76a508420 0x648008400) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x76a508420 0x648008400
  (include_str "../../../research/six-species-classification/two-loss/76a508420-648008400/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/76a508420-648008400/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/76a508420-648008400/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row76A508420N648008400

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21850N4C1421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5e9c21850 0x4c1421000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5e9c21850 0x4c1421000
  (include_str "../../../research/six-species-classification/two-loss/5e9c21850-4c1421000/facet.cnf")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21850-4c1421000/facet.lrat")
  (include_str "../../../research/six-species-classification/two-loss/5e9c21850-4c1421000/facet.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row5E9C21850N4C1421000

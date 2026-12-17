import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5A9C21850N481421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5a9c21850 0x481421000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5a9c21850 0x481421000
  (include_str "../../../research/six-species-classification/four-gain/5a9c21850-481421000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5a9c21850-481421000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5a9c21850-481421000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5A9C21850N481421000

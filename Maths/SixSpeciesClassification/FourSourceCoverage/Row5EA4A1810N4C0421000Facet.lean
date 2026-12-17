import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA4A1810N4C0421000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x5ea4a1810 0x4c0421000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x5ea4a1810 0x4c0421000
  (include_str "../../../research/six-species-classification/four-gain/5ea4a1810-4c0421000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea4a1810-4c0421000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea4a1810-4c0421000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA4A1810N4C0421000

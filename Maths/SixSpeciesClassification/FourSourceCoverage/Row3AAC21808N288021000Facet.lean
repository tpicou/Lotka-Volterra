import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row3AAC21808N288021000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x3aac21808 0x288021000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x3aac21808 0x288021000
  (include_str "../../../research/six-species-classification/four-gain/3aac21808-288021000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/3aac21808-288021000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/3aac21808-288021000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row3AAC21808N288021000

import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.GroupedRows.Row14A528C20NA120020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x14a528c20 0xa120020) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x14a528c20 0xa120020
  (include_str "../../../research/six-species-classification/grouped-rows/14a528c20-a120020/facet.cnf")
  (include_str "../../../research/six-species-classification/grouped-rows/14a528c20-a120020/facet.lrat")
  (include_str "../../../research/six-species-classification/grouped-rows/14a528c20-a120020/facet.rules")

end Maths.SixSpeciesClassification.GroupedRows.Row14A528C20NA120020

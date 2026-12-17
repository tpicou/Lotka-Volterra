import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.RingRows.Row7CE4B0220N540490000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x7ce4b0220 0x540490000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x7ce4b0220 0x540490000
  (include_str "../../../research/six-species-classification/ring-rows/7ce4b0220-540490000/facet.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/7ce4b0220-540490000/facet.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/7ce4b0220-540490000/facet.rules")

end Maths.SixSpeciesClassification.RingRows.Row7CE4B0220N540490000

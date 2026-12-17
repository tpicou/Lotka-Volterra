import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.CondensedFacets.Row724192258

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x724192258 0x400092000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x724192258 0x400092000
  (include_str "../../../research/six-species-classification/condensed-facets/724192258-400092000/facet.cnf")
  (include_str "../../../research/six-species-classification/condensed-facets/724192258-400092000/facet.lrat")
  (include_str "../../../research/six-species-classification/condensed-facets/724192258-400092000/facet.rules")

end Maths.SixSpeciesClassification.CondensedFacets.Row724192258

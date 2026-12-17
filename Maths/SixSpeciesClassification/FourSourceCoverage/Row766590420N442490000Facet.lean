import Maths.SixSpeciesClassification.CondensedFacetTransport

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row766590420N442490000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed 0x766590420 0x442490000) = true := by
  decide +kernel

condensed_facet_refutation excludes_cycle 0x766590420 0x442490000
  (include_str "../../../research/six-species-classification/four-gain/766590420-442490000/facet.cnf")
  (include_str "../../../research/six-species-classification/four-gain/766590420-442490000/facet.lrat")
  (include_str "../../../research/six-species-classification/four-gain/766590420-442490000/facet.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row766590420N442490000

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row72A862208N600022008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100140002000200,0xff0055000000f3ff0000ffff00ff00ff00ff00ff0f0005000000000023332333333333334000550055005500,0xffffffff0000020fffff0400ffff0000ff00ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩,
    ⟨0x100160000000000,0xff00ff000000f3ff0000ffff00ff00ff00ff00ff0f0005000000000023332333333333334000550055005500,0xffffffff00000000ffff0400ffff0000ff00ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩,
    ⟨0x5140002000200,0xffff55000000f3ff0000ffff00cc00ff00ff00ff0f0f05000000000023332333333333334000550055005500,0xffffffff0000020fffff0400ffff0000ff01ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩,
    ⟨0x5160000000000,0xffffff000000f3ff0000ffff00cc00ff00ff00ff0f0f05000000000023332333333333334000550055005500,0xffffffff00000000ffff0400ffff0000ff01ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩ ]

condensed_return_refutation covered 0x72a862208 0x600022008 records
  (include_str "../../../research/six-species-classification/four-gain/72a862208-600022008/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/72a862208-600022008/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/72a862208-600022008/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row72A862208N600022008

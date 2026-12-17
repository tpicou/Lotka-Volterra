import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row7AA862208N680022008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100140002000200,0xff0055000000f3ff0000ffff00ff003f00ff00ff0f0005000000000021330303333333334000150055005500,0xffffffff0000020fffff0400ffff0000ff00ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩,
    ⟨0x100160000000000,0xff00ff000000f3ff0000ffff00ff003f00ff00ff0f0005000000000021330303333333334000150055005500,0xffffffff00000000ffff0400ffff0000ff00ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩,
    ⟨0x5140002000200,0xffff55000000f3ff0000ffff00cc003f00ff00ff0f0f05000000000021330303333333334000150055005500,0xffffffff0000020fffff0400ffff0000ff01ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩,
    ⟨0x5160000000000,0xffffff000000f3ff0000ffff00cc003f00ff00ff0f0f05000000000021330303333333334000150055005500,0xffffffff00000000ffff0400ffff0000ff01ff00ff00ff00f0f0f2ffffffffffccccdcccccccccccabffaaffaaffaaff⟩ ]

condensed_return_refutation covered 0x7aa862208 0x680022008 records
  (include_str "../../../research/six-species-classification/four-gain/7aa862208-680022008/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/7aa862208-680022008/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/7aa862208-680022008/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row7AA862208N680022008

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6A9928848N2A9008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100020c00005000,0xcf0ccf0c00008f0c0000000000bb00bb00ff00ff0b0003000f000f0033331133333333335055555555555555,0xffffffff00001033ffff1033ffffffffff00ff04ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x100060000005000,0xcf00cf0000008f000000000000bb00ff00ff00ff0b0003000f000f0033331133333333335055555555555555,0xffffffff00001033ffff1033ffffffffff00ff00ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x100120c00000000,0xff0cff0c00008f0c0000000000bb00bb00ff00ff0b0003000f000f0033331133333333335055555555555555,0xffffffff00000000ffff1033ffffffffff00ff04ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xff00ff0000008f000000000000bb00ff00ff00ff0b0003000f000f0033331133333333335055555555555555,0xffffffff00000000ffff1033ffffffffff00ff00ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6a9928848 0x2a9008000 records
  (include_str "../../../research/six-species-classification/four-gain/6a9928848-2a9008000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6a9928848-2a9008000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6a9928848-2a9008000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6A9928848N2A9008000

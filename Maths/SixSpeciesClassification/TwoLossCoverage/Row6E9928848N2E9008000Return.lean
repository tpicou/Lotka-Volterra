import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928848N2E9008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100020c00005000,0xcf0ccf0c00008f0c00000000009900bb00ff00ff090003000f000f0033331133333333334044155555555555,0xffffffff00001033ffff1033ffffffffff00ff04ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x100060000005000,0xcf00cf0000008f0000000000009900ff00ff00ff090003000f000f0033331133333333334044155555555555,0xffffffff00001033ffff1033ffffffffff00ff00ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x100120c00000000,0xff0cff0c00008f0c00000000009900bb00ff00ff090003000f000f0033331133333333334044055555555555,0xffffffff00000000ffff1033ffffffffff00ff04ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xff00ff0000008f0000000000009900ff00ff00ff090003000f000f0033331133333333334044055555555555,0xffffffff00000000ffff1033ffffffffff00ff00ff00ff00f0fff4fff0fff0ffccccceccccccccccabaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6e9928848 0x2e9008000 records
  (include_str "../../../research/six-species-classification/two-loss/6e9928848-2e9008000/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e9928848-2e9008000/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e9928848-2e9008000/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928848N2E9008000

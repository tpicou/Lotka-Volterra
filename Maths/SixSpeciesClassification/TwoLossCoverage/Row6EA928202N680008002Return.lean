import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6EA928202N680008002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100060010001000,0xff000f000000bbff0000ffff00ff00ff00ff00ff0c000f000f000f0033333133333333334500050000000000,0xffffffff000030ffffff0400ffff0000ff00ff00ff00ff00f3fff0fff0fff0ffccccceccccccccccaaaabaffffffffff⟩,
    ⟨0x100160000000000,0xff00ff000000bbff0000ffff00ff00ff00ff00ff0c0007000f000f0033330133333333334500050000000000,0xffffffff00000000ffff0400ffff0000ff00ff00ff00ff00f3fff0fff0fff0ffccccceccccccccccaaaabaffffffffff⟩,
    ⟨0x5060010001000,0xff0f0f000000bbff0000ffff00cc00ff00ff00ff0c000f000f000f0033333133333333334505050000000000,0xffffffff000030ffffff0400ffff0000ff03ff00ff00ff00f3fff0fff0fff0ffccccceccccccccccaaaabaffffffffff⟩,
    ⟨0x5160000000000,0xff0fff000000bbff0000ffff00cc00ff00ff00ff0c0007000f000f0033330133333333334505050000000000,0xffffffff00000000ffff0400ffff0000ff03ff00ff00ff00f3fff0fff0fff0ffccccceccccccccccaaaabaffffffffff⟩ ]

condensed_return_refutation covered 0x6ea928202 0x680008002 records
  (include_str "../../../research/six-species-classification/two-loss/6ea928202-680008002/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6ea928202-680008002/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6ea928202-680008002/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6EA928202N680008002

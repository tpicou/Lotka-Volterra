import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928248N640008240

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100060010001000,0xff000f000000ddff0000ffff00bb00ff00ff00ff0a000f000f000f0023000300000000004155115555555555,0xffffffff000010ffffff0200ffff0000ff00ff00ff00ff00f5fff0fff0fff0ffccccdcffffffffffaaaaaeaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xff00ff000000ddff0000ffff00bb00ff00ff00ff0a0007000f000f0023000300000000004155015555555555,0xffffffff00000000ffff0200ffff0000ff00ff00ff00ff00f5fff0fff0fff0ffccccdcffffffffffaaaaaeaaaaaaaaaa⟩,
    ⟨0x3060010001000,0xff0f0f000000ddff0000ffff00aa00ff00ff00ff0a000f000f000f0023030300000000004555115555555555,0xffffffff000010ffffff0200ffff0000ff05ff00ff00ff00f5fff0fff0fff0ffccccdcffffffffffaaaaaeaaaaaaaaaa⟩,
    ⟨0x3160000000000,0xff0fff000000ddff0000ffff00aa00ff00ff00ff0a0007000f000f0023030300000000004555015555555555,0xffffffff00000000ffff0200ffff0000ff05ff00ff00ff00f5fff0fff0fff0ffccccdcffffffffffaaaaaeaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6e9928248 0x640008240 records
  (include_str "../../../research/six-species-classification/two-loss/6e9928248-640008240/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e9928248-640008240/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e9928248-640008240/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E9928248N640008240

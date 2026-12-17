import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row369C22320N248022000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100140a00000000,0xbf003f2a0000fd000000ff0000fd00fd00ff00ff0a000f0a0000000033330333333333335100115555005555,0xffffffff00000000ffff02ffffff00ffff00ff02ff00ff00f1f1f0f1f3f3f3f3ccccfcccccccccccaaaaaeaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xbf003f000000fd000000ff0000ff00ff00ff00ff0a000f000000000033330333333333335100115555005555,0xffffffff00000000ffff02ffffff00ffff00ff00ff00ff00f1f1f0f1f3f3f3f3ccccfcccccccccccaaaaaeaaaaaaaaaa⟩,
    ⟨0x140a03000000,0xaa003f2a0000fd000000ff0000fd00fd00ff00ff0a000f0a0000000033330333333333335100115555005555,0xffffffff01050005ffff02ffffff00ffff00ff02ff00ff00f1f1f0f1f3f3f3f3ccccfcccccccccccaaaaaeaaaaaaaaaa⟩,
    ⟨0x160003000000,0xaa003f000000fd000000ff0000ff00ff00ff00ff0a000f000000000033330333333333335100115555005555,0xffffffff01050005ffff02ffffff00ffff00ff00ff00ff00f1f1f0f1f3f3f3f3ccccfcccccccccccaaaaaeaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x369c22320 0x248022000 records
  (include_str "../../../research/six-species-classification/four-gain/369c22320-248022000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/369c22320-248022000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/369c22320-248022000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row369C22320N248022000

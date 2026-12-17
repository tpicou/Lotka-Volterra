import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row66C198220N2C008220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1400280000000000,0xffffffff0000f5050000000000ff00ff000000000b000f000000000033000300000000004555555500000000,0xffffffff00000000ffff0a0affff0f0fff00ff00ff00ff00f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩,
    ⟨0x1420082000000000,0xffffffff0000f5f50000000000ff000f000000000b0a0f0f000f000f33000300000000004555555500000000,0xffffffff00000000ffff0a0affff0f0fff00ff20ff00ff30f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩,
    ⟨0x400280050000000,0xcfffffff0000f5050000f00000ff00ff00ff000f0b000f000f000f0033000300330003004555555500000000,0xffffffff10000000ffff0a0affff0f0fff00ff00ff00ff00f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩,
    ⟨0x420082050000000,0xcfffffff0000f5f50000f0f000ff000f00ff000f0b0a0f0f0f0f0f0f33000300330003004555555500000000,0xffffffff10000000ffff0a0affff0f0fff00ff20ff00ff30f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x66c198220 0x2c008220 records
  (include_str "../../../research/six-species-classification/condensed-returns/66c198220-2c008220/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/66c198220-2c008220/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/66c198220-2c008220/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row66C198220N2C008220

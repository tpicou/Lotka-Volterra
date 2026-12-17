import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row66C198328N2C008220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1400280000000000,0xffffffff0000b5050000000000ff00af000000000b000b000000000033000300000000004555555500000000,0xffffffff00000000ffff0a0affff0f0fff00ff00ff00ff00f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩,
    ⟨0x1420082000000000,0xffffffff0000f5350000000000ff000f000000000b020f030003000333000300000000004555555500000000,0xffffffff00000000ffff0a0affff0f0fff00ff20ff00ff30f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩,
    ⟨0x400280050000000,0xcfffffff0000f5050000500000ff00af005500050b000f000500050033000300110001004555555500000000,0xffffffff10000000ffff0a0affff0f0fff00ff00ff00ff00f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩,
    ⟨0x420082050000000,0xcfffffff0000f5350000503000ff000f005500050b020f030503050333000300110001004555555500000000,0xffffffff10000000ffff0a0affff0f0fff00ff20ff00ff30f4f5f0f0f0f0f0f0ccffecffccfffcffbaaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x66c198328 0x2c008220 records
  (include_str "../../../research/six-species-classification/condensed-returns/66c198328-2c008220/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/66c198328-2c008220/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/66c198328-2c008220/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row66C198328N2C008220

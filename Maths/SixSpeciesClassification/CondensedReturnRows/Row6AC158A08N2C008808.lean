import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6AC158A08N2C008808

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1200480000000000,0xffffffff0000d3030000000000ff00cf000000000d000d000000000023333333000000005500050000000000,0xffffffff00000000ffff0c0cffff0f0fff00ff00ff00ff00f2f3f0f0f0f0f0f0dcccccccffffffffaaffeaffaafffaff⟩,
    ⟨0x1240084000000000,0xffffffff0000f3f30000000000ff000f000000000d0c0f0f000f000f23333333000000005500050000000000,0xffffffff00000000ffff0c0cffff0f0fff00ff40ff00ff50f2f3f0f0f0f0f0f0dcccccccffffffffaaffeaffaafffaff⟩,
    ⟨0x200480030000000,0xafffffff0000f3030000300000ff00cf003300030d000f000300030023333333000000005500050011000100,0xffffffff10000000ffff0c0cffff0f0fff00ff00ff00ff00f2f3f0f0f0f0f0f0dcccccccffffffffaaffeaffaafffaff⟩,
    ⟨0x240084030000000,0xafffffff0000f3f3000030f000ff000f003300030d0c0f0f030f030f23333333000000005500050011000100,0xffffffff10000000ffff0c0cffff0f0fff00ff40ff00ff50f2f3f0f0f0f0f0f0dcccccccffffffffaaffeaffaafffaff⟩ ]

condensed_return_refutation covered 0x6ac158a08 0x2c008808 records
  (include_str "../../../research/six-species-classification/condensed-returns/6ac158a08-2c008808/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6ac158a08-2c008808/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6ac158a08-2c008808/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6AC158A08N2C008808

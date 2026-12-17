import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row54C4B0628N548010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x102208000000c000,0xba2aaaaa0000bf2300003f0300f000ff00f000ff0f0305050f030f0f30003300300033004555555555555555,0xffffffff45555555ffff0000ffff40f0ff03ff00ff01ff00f0f0fafaf0f0f0f0cfffccffcdffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1022480000000000,0xba2afafa0000bb2300000f0300f000ff000000ff0b0305050f030f0f30003300000033004555555555555555,0xffffffff00000000ffff4050ffff0000ff03ff00ff01ff00f0f0fafaf0f0f0f0cfffccffcdffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x120008000000c000,0xba0aaaaa0000bb0000003b0000fa00ff00f000ff0b0005050b000f0f30003300300033004555555555555555,0xffffffff45555555ffff0000ffff40f0ff00ff00ff00ff00f0f0fafaf0f0f0f0cfffccffcdffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200480000000000,0xba0afafa0000bb0000000b0000fa00ff000000ff0b0005050b000f0f30003300000033004555555555555555,0xffffffff00000000ffff4050ffff0000ff00ff00ff00ff00f0f0fafaf0f0f0f0cfffccffcdffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x54c4b0628 0x548010200 records
  (include_str "../../../research/six-species-classification/ring-rows/54c4b0628-548010200/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/54c4b0628-548010200/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/54c4b0628-548010200/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row54C4B0628N548010200

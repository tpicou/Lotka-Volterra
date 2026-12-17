import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row34C4B0620N348010200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x102208000000c000,0xba2aaaaa0000bf2300003f0300f000ff00f000ff0f0305050f030f0f30003300300033004555555555555555,0xffffffff45555555ffff0050ffffc0f0ff02ff00ff00ff00f0f0fafaf0f0f0f0ceffccffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1022480000000000,0xba2afafa0000bf2300000f0300f000ff00f000ff0f0305050f030f0f30003300300033004555555555555555,0xffffffff00000000ffff4050ffff00f0ff02ff00ff00ff00f0f0fafaf0f0f0f0ceffccffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x120008000000c000,0xba0aaaaa0000bf0000003f0000ff00ff00ff00ff0f0005050f000f0f30003300300033004555555555555555,0xffffffff45555555ffff0050ffffc0f0ff00ff00ff00ff00f0f0fafaf0f0f0f0ceffccffccffccffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200480000000000,0xba0afafa0000bf0000000f0000ff00ff00ff00ff0f0005050f000f0f30003300300033004555555555555555,0xffffffff00000000ffff4050ffff00f0ff00ff00ff00ff00f0f0fafaf0f0f0f0ceffccffccffccffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x34c4b0620 0x348010200 records
  (include_str "../../../research/six-species-classification/condensed-returns/34c4b0620-348010200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/34c4b0620-348010200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/34c4b0620-348010200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row34C4B0620N348010200

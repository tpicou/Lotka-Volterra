import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row72C462908N708000108

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000200040008000,0xf00030300000df000000ff0000f000ff00ff00ff0f000f0f0f000f0f20003030300030305000550000005500,0xffffffff0000cfcfffff2030ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaffffffaaff⟩,
    ⟨0x1040200000408000,0xf0f030300000dfcf0000ffff00f000ff000000ff0f0f0f0f0f0f0f0f20303030303030305000550000005500,0xffffffff0000cfcfffff2030ffff0000ff00ff00ff55ff00f0f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaffffffaaff⟩,
    ⟨0x300200040008000,0xf30030300000df000000ff0000f300ff00ff00ff0a000f0f0f000f0f20003030300030305100550000005500,0xffffffff0000cfcfffff2030ffff0000ff00ff00ff00ff00f1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaffffffaaff⟩,
    ⟨0x340200000408000,0xf3f330300000dfcf0000ffff00f300ff000000ff0a0f0f0f0f0f0f0f20303030303030305100550000005500,0xffffffff0000cfcfffff2030ffff0000ff00ff00ff55ff00f1f0f0f0f0f0f0f0dfcfcfcfcfcfcfcfaaffaaffffffaaff⟩ ]

condensed_return_refutation covered 0x72c462908 0x708000108 records
  (include_str "../../../research/six-species-classification/condensed-returns/72c462908-708000108/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/72c462908-708000108/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/72c462908-708000108/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row72C462908N708000108

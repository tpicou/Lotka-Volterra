import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3A59B0210N258A0000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x120000000800c000,0xbfff0f0f0000ba0a00008a0a00df000f00cc00cc0f000f0004000c0030330003333333334505555555555555,0xffffffff0000c000ffff4505ffff5555ff00ff00ff00ff00f0f0f0f0fafaf0f0ceccccccccccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200000048000000,0xbfff0f0f0000ba0a0000ca0a00df000f00cc00cc0f000f0004000c0030330003333333334505555555555555,0xffffffff40000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0fafaf0f0ceccccccccccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x25000000800c000,0xbfff0f0f0000aafa00008a0a00cf000f00cc00cc0f0f0f0f04000c0030330003333333334505555555555555,0xffffffff0000c000ffff4505ffff5555ff10ff00ff33ff33f0f0f0f0fafaf0f0ceccccccccccccccaafaaaaaaaaaaaaa⟩,
    ⟨0x250000048000000,0xbfff0f0f0000aafa0000ca0a00cf000f00cc00cc0f0f0f0f04000c0030330003333333334505555555555555,0xffffffff40000000ffff0000ffff0000ff10ff00ff33ff33f0f0f0f0fafaf0f0ceccccccccccccccaafaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x3a59b0210 0x258a0000 records
  (include_str "../../../research/six-species-classification/condensed-returns/3a59b0210-258a0000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3a59b0210-258a0000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3a59b0210-258a0000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3A59B0210N258A0000

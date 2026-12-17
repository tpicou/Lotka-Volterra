import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6910420N4C2810000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104000a00300000,0xafafaaaa0000dddd0000ffff00af00aa000000000d0d0000000f000020333333000033335511555555555555,0xffffffff00100055ffff0002ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x106000000300000,0xafaf00000000dfff0000ffff00af0000000000000d0d0000000f000020333333000033335511555555555555,0xffffffff00100055ffff0000ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x114000a00000000,0xffffaaaa0000dddd0000ffff00af00aa000000000d0d0000000f000020333333000033335511555555555555,0xffffffff00000000ffff0002ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000dfff0000ffff00af0000000000000d0d0000000f000020333333000033335511555555555555,0xffffffff00000000ffff0000ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6e6910420 0x4c2810000 records
  (include_str "../../../research/six-species-classification/two-loss/6e6910420-4c2810000/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/6e6910420-4c2810000/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/6e6910420-4c2810000/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row6E6910420N4C2810000

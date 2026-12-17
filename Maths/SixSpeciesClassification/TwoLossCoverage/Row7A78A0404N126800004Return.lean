import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A78A0404N126800004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x112000000440000,0xf3f3ffff0000ffff000000cc00f300ff000000000f0d00000f0f0f0f23233333003300334055000000440000,0xffffffff000c0000ffff0000ffff0000ff0cff00fffffffff0f2f0f0f0f0f0f0ccdcccccccccccccabaaffffbbbbffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000f300ff000000000f0d00000f0f0f0f23233333000000004055000000000000,0xffffffff00000000ffff0000ffff0000ff0cff00fffffffff0f2f0f0f0f0f0f0ccdcccccccccccccabaaffffbbbbffff⟩,
    ⟨0x12050000440000,0xf3f3ffff0000ccff000000cc00f300ff000000000f0d00000f0f0f0f23233333003300334055000000440000,0xffffffff000c0000ffff0300ffff3333ff0cff00fffffffff0f2f0f0f0f0f0f0ccdcccccccccccccabaaffffbbbbffff⟩,
    ⟨0x16050000000000,0xffffffff0000ccff0000000000f300ff000000000f0d00000f0f0f0f23233333000000004055000000000000,0xffffffff00000000ffff0300ffff3333ff0cff00fffffffff0f2f0f0f0f0f0f0ccdcccccccccccccabaaffffbbbbffff⟩ ]

condensed_return_refutation covered 0x7a78a0404 0x126800004 records
  (include_str "../../../research/six-species-classification/two-loss/7a78a0404-126800004/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a78a0404-126800004/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a78a0404-126800004/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A78A0404N126800004

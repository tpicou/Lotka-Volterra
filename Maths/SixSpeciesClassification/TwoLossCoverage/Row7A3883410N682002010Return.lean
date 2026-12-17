import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3883410N682002010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114000002020000,0xff5500000000dfff0000ffff00f300ff00ff00ff0f0500000000000021033333000033334015000005050000,0xffffffff000200ffffff0000ffff0000ff04ff00ff00ff00f0f2f0ffffffffffccdcccccccccccccabaaafffaaaaffff⟩,
    ⟨0x116000000000000,0xffff00000000dfff0000ffff00f300ff00ff00ff0f0500000000000021033333000033334015000005050000,0xffffffff00000000ffff0000ffff0000ff04ff00ff00ff00f0f2f0ffffffffffccdcccccccccccccabaaafffaaaaffff⟩,
    ⟨0x14050002020000,0xff55ff000000ccff0000ffff00f300ff00ff00ff0f050f000000000031033333000033334015000005050000,0xffffffff000200ffffff1100ffff0000ff04ff00ff00ff00f0f2f0ffffffffffccdcccccccccccccabaaafffaaaaffff⟩,
    ⟨0x16050000000000,0xffffff000000ccff0000ffff00f300ff00ff00ff0f050f000000000031033333000033334015000005050000,0xffffffff00000000ffff1100ffff0000ff04ff00ff00ff00f0f2f0ffffffffffccdcccccccccccccabaaafffaaaaffff⟩ ]

condensed_return_refutation covered 0x7a3883410 0x682002010 records
  (include_str "../../../research/six-species-classification/two-loss/7a3883410-682002010/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/7a3883410-682002010/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/7a3883410-682002010/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row7A3883410N682002010

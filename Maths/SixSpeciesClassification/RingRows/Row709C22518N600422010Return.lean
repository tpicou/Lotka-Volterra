import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row709C22518N600422010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100a000040800000,0xdd3f003f0000ffff0000ccff00d5000000dd00000d0c000c0c0c0c0c23333333333333335555000000550000,0xffffffff00c000c0ffff0000ffff0000ff22ff3fff00ff00f2f3f3f3f3f3f3f3dcccccccccccccccaaaafffffbaaffff⟩,
    ⟨0x100a400000804000,0xff3f553f0000ffff000000ff00d5004000ff00550d0c040c0c0c0c0c23333333333333335555000000550000,0xffffffff00c000c0ffff0000ffff5100ff22ff3fff00ff00f2f3f3f3f3f3f3f3dcccccccccccccccaaaafffffbaaffff⟩,
    ⟨0x1020000040800000,0xdd3f003f0000f0f00000ccff00d0000000dd00000d0f000f0c0c0c0c23333333333333335050000000550000,0xffffffff00c000c0ffff0000ffff0000ff22ff3fff00ff00f0f0f0f0f0f0f0f0dcccccccccccccccaaaafffffbaaffff⟩,
    ⟨0x1020400000804000,0xff3f553f0000f0f0000000ff00d0004000ff00550d0f040f0c0c0c0c23333333333333335050000000550000,0xffffffff00c000c0ffff0000ffff5100ff22ff3fff00ff00f0f0f0f0f0f0f0f0dcccccccccccccccaaaafffffbaaffff⟩ ]

condensed_return_refutation covered 0x709c22518 0x600422010 records
  (include_str "../../../research/six-species-classification/ring-rows/709c22518-600422010/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/709c22518-600422010/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/709c22518-600422010/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row709C22518N600422010

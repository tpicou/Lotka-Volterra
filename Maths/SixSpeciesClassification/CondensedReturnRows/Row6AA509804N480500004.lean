import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N480500004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1020408000000000,0xdfffcccc0000bfff0000ffff00f00040000000000f0f0f0f000f0f0f30003333333333334050505000505050,0xffffffff00000000ffff4000ffff0000ff00ffafff00ffaff0f0f0f0f0f0f0f0ccffccccccccccccbfafafafafafafaf⟩,
    ⟨0x20408050000000,0xccffcccc0000bfff0000ffff00f0004000f000000c0f0f0f0f0f0f0f30003333333333334050505000505050,0xffffffff30003333ffff4000ffff0000ff00ffafff00ffaff0f0f0f0f0f0f0f0ccffccccccccccccafafafafffafafaf⟩,
    ⟨0x420408005000000,0xccffcccc0000bfff0000ffff00ff004000ff00000c0f0f0f000f0f0f23003333333333334050505000505050,0xffffffff03003333ffff4000ffff0000ff00ffafff00ffaff0f0f0f0f5f0f0f0ccffccccccccccccafafafafffafafaf⟩,
    ⟨0x520408000000000,0xdfffcccc0000bfff0000ffff00ff0040000000000c0f0f0f000f0f0f23003333333333334050505000505050,0xffffffff00000000ffff4000ffff0000ff00ffafff00ffaff1f0f0f0f0f0f0f0ccffccccccccccccbfafafafafafafaf⟩ ]

condensed_return_refutation covered 0x6aa509804 0x480500004 records
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-480500004/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-480500004/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-480500004/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N480500004

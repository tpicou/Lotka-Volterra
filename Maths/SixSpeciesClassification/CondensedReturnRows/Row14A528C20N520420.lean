import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row14A528C20N520420

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1208000040400000,0xff0f03030000ffff0000ffff00f3000000f300000d0f03030c0f0f0f23330000333300005505010100000000,0xffffffff00500050ffff0000ffff0000ff0cff0fff0cff0ff2f0f0f0f3f0f0f0dcccffffccccffffaafaaafaffffffff⟩,
    ⟨0x1248000000000000,0xffcf03030000ffff0000ffff00f30000000300000d0f03030000000023330000333300005505010100000000,0xffffffff00000000ffff0000ffff0000ff0cff0fff0cff0ff2f0f0f0f3f0f0f0dcccffffccccffffaafaaafaffffffff⟩,
    ⟨0x208300040400000,0xff0f33030000afff0000ffff00f3003000f300f00d0f03030c0f0f0f23330000333300005505110100000000,0xffffffff00500050ffff1000ffff0000ff0cff0fff0cff0ff2f0f0f0f3f0f0f0dcccffffccccffffaafaaafaffffffff⟩,
    ⟨0x248300000000000,0xffcf33030000afff0000ffff00f30030000300000d0f03030000000023330000333300005505110100000000,0xffffffff00000000ffff1000ffff0000ff0cff0fff0cff0ff2f0f0f0f3f0f0f0dcccffffccccffffaafaaafaffffffff⟩ ]

condensed_return_refutation covered 0x14a528c20 0x520420 records
  (include_str "../../../research/six-species-classification/condensed-returns/14a528c20-520420/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/14a528c20-520420/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/14a528c20-520420/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row14A528C20N520420

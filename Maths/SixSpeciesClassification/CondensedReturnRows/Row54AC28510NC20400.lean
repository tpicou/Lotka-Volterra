import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row54AC28510NC20400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1208000040400000,0xff3fffff0000ffff0000555500f20000004000000d0f03030404000023330000111100005515555500000000,0xffffffff00400000ffff0000ffff0000ff0cff0fff0cfffff2f0f0f0f3f3ffffdcccffffccccffffaaeaaaaaffffffff⟩,
    ⟨0x1248000000000000,0xffffffff0000ffff0000000000f20000000000000d0f03030000000023330000000000005515555500000000,0xffffffff00000000ffff0000ffff0000ff0cff0fff0cfffff2f0f0f0f3f3ffffdcccffffccccffffaaeaaaaaffffffff⟩,
    ⟨0x208300040400000,0xff3fffff0000afff0000555500f20030004000000d0f03030404000023330000111100005515555500000000,0xffffffff00400000ffff1000ffff0000ff0cff0fff0cfffff2f0f0f0f3f3ffffdcccffffccccffffaaeaaaaaffffffff⟩,
    ⟨0x248300000000000,0xffffffff0000afff0000000000f20030000000000d0f03030000000023330000000000005515555500000000,0xffffffff00000000ffff1000ffff0000ff0cff0fff0cfffff2f0f0f0f3f3ffffdcccffffccccffffaaeaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x54ac28510 0xc20400 records
  (include_str "../../../research/six-species-classification/condensed-returns/54ac28510-c20400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/54ac28510-c20400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/54ac28510-c20400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row54AC28510NC20400

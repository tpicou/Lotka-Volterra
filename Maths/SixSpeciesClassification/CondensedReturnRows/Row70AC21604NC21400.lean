import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row70AC21604NC21400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1040000020800000,0xdfffffff0000f0ff0000ffff00ff0000003300000b0f0f0f0a0a0a0a20330000333300005505050555555555,0xffffffff20000000ffff0000ffff0000ff00ff00ffccfffff0f0f0f0f0f0f0f0dcccffffccccffffaafaaafaaaaaaaaa⟩,
    ⟨0x340000020800000,0xdfffffff0000afff0000ffff00ff0000003300000a0f0a0f0a0a0a0a20330000333300005505050555555555,0xffffffff20000000ffff0000ffff0000ff00ff00ffccfffff1f0f0f0f5f5f5f5cfccffffccccffffaafaaafaaaaaaaaa⟩,
    ⟨0x40230020800000,0xdfffffff0000a0ff0000ffff00ff0033003300000a0f0a0f0a0a0a0a20330000333300005505150555555555,0xffffffff20000000ffff0300ffff0000ff00ff00ffccfffff0f0f1f0f5f5f5f5cfccffffccccffffaafaaafaaaaaaaaa⟩,
    ⟨0x40300020800000,0xdfffffff0000a0ff0000ffff00ff0033003300000b0f0f0f0a0a0a0a20330000333300005505150555555555,0xffffffff20000000ffff1000ffff0000ff00ff00ffccfffff0f0f0f0f0f0f0f0dcccffffccccffffaafaaafaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x70ac21604 0xc21400 records
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-c21400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-c21400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-c21400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row70AC21604NC21400

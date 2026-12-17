import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row70AC21604N700400404

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1040000020800000,0xf05000500000f0ff0000ffff00bf000000ff00000f0f0f0f0f0f0f0f30330000003300004050505050505050,0xffffffff00af00afffff0000ffff0000ff40ff50ff00ff00f0f0f0f0f0f0f0f0ccccffffffccffffbfafafafafafafaf⟩,
    ⟨0x1040200000802000,0xf05030500000f0ff000000ff00bf002300ff00330f0f0f0f0f0f0f0f30330000003300004050505050505050,0xffffffff00af00afffff0000ffff3300ff40ff50ff00ff00f0f0f0f0f0f0f0f0ccccffffffccffffbfafafafafafafaf⟩,
    ⟨0x540000020800000,0xff5000500000ffff0000ffff00bf000000ff00000c0f0f0f0f0f0f0f33330000003300004050505050505050,0xffffffff00af00afffff0000ffff0000ff40ff50ff00ff00f1f0f0f0f0f0f0f0ccccffffffccffffbfafafafafafafaf⟩,
    ⟨0x540200000802000,0xff5033500000ffff000000ff00bf002300ff00330c0f0f0f0f0f0f0f33330000003300004050505050505050,0xffffffff00af00afffff0000ffff3300ff40ff50ff00ff00f1f0f0f0f0f0f0f0ccccffffffccffffbfafafafafafafaf⟩ ]

condensed_return_refutation covered 0x70ac21604 0x700400404 records
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-700400404/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-700400404/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-700400404/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row70AC21604N700400404

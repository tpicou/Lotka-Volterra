import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row70AC21604N100C00404

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1040000020800000,0xd0f0f0f00000f0f00000ffff00f00000003300000f0f000f0f0f0f0f20300000333300005000000050505050,0xffffffff23000000ffff0000ffff0000ff00ff00ffccfffff0f0f0f0f0f0f0f0dcccffffccccffffafffafffafafafaf⟩,
    ⟨0x1404000020800000,0xdcffffff0000ffff0000ffff00ff0000003300000f0000000f0f0f0f23330000333300005000000050505050,0xffffffff23000000ffff0000ffff0000ff00ff00ffccfffff0f5f0f5f0f0f0f0dcccffffccccffffafffafffafafafaf⟩,
    ⟨0x40300020800000,0xd0f0f0f00000a0f00000ffff00f00030003300000f0f030f0f0f0f0f20300000333300005000100050505050,0xffffffff23000000ffff1000ffff0000ff00ff00ffccfffff0f0f0f0f0f0f0f0dcccffffccccffffafffafffafafafaf⟩,
    ⟨0x404300020800000,0xdcffffff0000afff0000ffff00ff0033003300000f0003000f0f0f0f23330000333300005000100050505050,0xffffffff23000000ffff1000ffff0000ff00ff00ffccfffff0f5f0f5f0f0f0f0dcccffffccccffffafffafffafafafaf⟩ ]

condensed_return_refutation covered 0x70ac21604 0x100c00404 records
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-100c00404/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-100c00404/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/70ac21604-100c00404/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row70AC21604N100C00404

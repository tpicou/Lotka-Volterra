import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row74AC21604N600421400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100c000020800000,0xff5f005f0000ffff0000ffff00b3000000ff00000b0a000a0a0a0a0a33330000003300004555005555555555,0xffffffff00a000a0ffff0000ffff0000ff4cff5fff00ff00f4f5f5f5f5f5f5f5ccccffffffccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x100c200000802000,0xff5f335f0000ffff000000ff00b3002000ff00330b0a020a0a0a0a0a33330000003300004555115555555555,0xffffffff00a000a0ffff0000ffff3300ff4cff5fff00ff00f4f5f5f5f5f5f5f5ccccffffffccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040000020800000,0xff5f005f0000f0f00000ffff00b0000000ff00000b0f000f0a0a0a0a30300000003300004555005555555555,0xffffffff00a000a0ffff0000ffff0000ff4cff5fff00ff00f0f0f0f0f0f0f0f0ccccffffffccffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040200000802000,0xff5f335f0000f0f0000000ff00b0002000ff00330b0f020f0a0a0a0a30300000003300004555115555555555,0xffffffff00a000a0ffff0000ffff3300ff4cff5fff00ff00f0f0f0f0f0f0f0f0ccccffffffccffffbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x74ac21604 0x600421400 records
  (include_str "../../../research/six-species-classification/condensed-returns/74ac21604-600421400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/74ac21604-600421400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/74ac21604-600421400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row74AC21604N600421400

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3858B0210N100890010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100a000048000000,0xf3ff030f0000ffff0000ffff00dc000c00cc00cc0d0500000f0f000023330303333333335555000005050000,0xffffffff0c000c00ffff0000ffff0000ff23ff33ff33ff33f2faf3fff0f0f0f0dcccccccccccccccaaaafffffafaffff⟩,
    ⟨0x100a400008004000,0xf3fff3ff0000ffff00000f0f00dc00cc00cc00cc0d050c000f0f0f0f23333333333333335555000005050000,0xffffffff0c000c00ffff0000ffff5050ff23ff33ff33ff33f2faf3fff0f0f0f0dcccccccccccccccaaaafffffafaffff⟩,
    ⟨0x1200000048000000,0xf3ff030f0000ffff0000ffff00df000f00cc00cc0d0000000f0f000023330303333333335555000005050000,0xffffffff0c000c00ffff0000ffff0000ff00ff00ff00ff00f2faf3fff0f0f0f0dcccccccccccccccaaaafffffafaffff⟩,
    ⟨0x1200400008004000,0xf3fff3ff0000ffff00000f0f00df00cf00cc00cc0d000c000f0f0f0f23333333333333335555000005050000,0xffffffff0c000c00ffff0000ffff5050ff00ff00ff00ff00f2faf3fff0f0f0f0dcccccccccccccccaaaafffffafaffff⟩ ]

condensed_return_refutation covered 0x3858b0210 0x100890010 records
  (include_str "../../../research/six-species-classification/condensed-returns/3858b0210-100890010/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3858b0210-100890010/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3858b0210-100890010/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3858B0210N100890010

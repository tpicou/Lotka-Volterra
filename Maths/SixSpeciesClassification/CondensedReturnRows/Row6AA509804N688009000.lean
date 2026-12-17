import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N688009000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000408000a00000,0xdfcccccc0000ff330000ffff00df00ff000f00ff0b0a0f0a0a0a0f0a20333333333333335555055555550555,0xffffffff20333333ffff00ccffff0000ff00ff00ffa0ff00f0f0f0f0f0f0f0f0dcccccccccccccccaaaafaaaaaaafaaa⟩,
    ⟨0x1020408000000000,0xdfffcccc0000ff330000ffff00df00ff000000ff0b0a0f0a000a0f0a20333333333333335555055505550555,0xffffffff00000000ffff00ccffff0000ff20ff00ff00ff00f0f0f0f0f0f0f0f0dcccccccccccccccaaaafaaaaaaafaaa⟩,
    ⟨0x300408000a00000,0xdfcccccc0000ff330000ffff00df00ff005f00ff0a0a0f0a0a0a0f0a20333333333333335555055555550555,0xffffffff20333333ffff00ccffff0000ff00ff00ffa0ff00f1f5f0f5f0f5f0f5cfccccccccccccccaaaafaaaaaaafaaa⟩,
    ⟨0x320408000000000,0xdfffcccc0000ff330000ffff00df00ff000000ff0a0a0f0a000a0f0a20333333333333335555055505550555,0xffffffff00000000ffff00ccffff0000ff20ff00ff00ff00f1f5f0f5f0f5f0f5cfccccccccccccccaaaafaaaaaaafaaa⟩ ]

condensed_return_refutation covered 0x6aa509804 0x688009000 records
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-688009000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-688009000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-688009000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N688009000

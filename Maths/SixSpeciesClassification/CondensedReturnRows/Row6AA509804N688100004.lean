import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N688100004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000408000a00000,0xd0cccccc0000f0330000f0ff00d000f0005000f00f0f0c0f0f0f000f20333333303333335050005050500050,0xffffffff23333333ffff00ccffff0000ff00ff00ffafff00f0f0f0f0f0f0f0f0dcccccccccccccccafafffafafafffaf⟩,
    ⟨0x1020408000000000,0xd0ffcccc0000f0330000f0ff00d000f0000000f00f0f0c0f000f000f20333333303333335050005000500050,0xffffffff00000000ffff00ccffff0000ff23ff00ff00ff00f0f0f0f0f0f0f0f0dcccccccccccccccafafffafafafffaf⟩,
    ⟨0x1400048000a00000,0xdccccccc0000ff330000ffff00dc00ff005000ff0f0f000f0f0f000f23333333333333335050005050500050,0xffffffff23333333ffff00ccffff0000ff00ff00ffafff00f0f0f5f0f0f0f5f0dcccccccccccccccafafffafafafffaf⟩,
    ⟨0x1420048000000000,0xdcffcccc0000ff330000ffff00dc00ff000000ff0f0f000f000f000f23333333333333335050005000500050,0xffffffff00000000ffff00ccffff0000ff23ff00ff00ff00f0f0f5f0f0f0f5f0dcccccccccccccccafafffafafafffaf⟩ ]

condensed_return_refutation covered 0x6aa509804 0x688100004 records
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-688100004/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-688100004/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-688100004/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N688100004

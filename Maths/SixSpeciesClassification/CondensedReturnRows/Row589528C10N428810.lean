import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row589528C10N428810

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1028440000000000,0xffffffff0000f0ff0000000000df00cf000000ff0f030f030000000023333333000000005055000000000000,0xffffffff00000000ffff0400ffff0500ff20ff30ff00ff00f0fcf0fcf0fff0ffdcccccccffffffffaeaaffffafaaffff⟩,
    ⟨0x1428000000000000,0xffffffff0000fcff0000000000dd0000000000000d0300030000000023333333000000005055000000000000,0xffffffff00000000ffff0000ffff0000ff20ff30ff00ff00f0fcf0fcf0fff0ffdcccccccffffffffaeaaffffafaaffff⟩,
    ⟨0x28440030000000,0xafffffff0000f0ff0000303300df00cf003300ff0f030f0303000f0023333333000000005055000010110000,0xffffffff10000000ffff0400ffff0500ff20ff30ff00ff00f0fcf0fcf0fff0ffdcccccccffffffffaeaaffffafaaffff⟩,
    ⟨0x428000030000000,0xafffffff0000fcff0000303300df0000003300000f0300030300000023333333000000005055000010110000,0xffffffff10000000ffff0000ffff0000ff20ff30ff00ff00f0fcf0fcf0fff0ffdcccccccffffffffaeaaffffafaaffff⟩ ]

condensed_return_refutation covered 0x589528c10 0x428810 records
  (include_str "../../../research/six-species-classification/condensed-returns/589528c10-428810/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/589528c10-428810/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/589528c10-428810/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row589528C10N428810

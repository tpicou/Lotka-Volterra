import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row5684A1604N28021200

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000400020008000,0xdfffffff0000ff000000330000f000ff00ff00ff0b0f0f0f0a0a0a0a20003300330033005505050555555555,0xffffffff20000000ffff0000ffffccffff00ff00ff00ff00f0f0f0f0f0f0f0f0dfffccffccffccffaaaafafaaaaaaaaa⟩,
    ⟨0x23400020008000,0xdfffffff0000ff330000330000a000ff00ff00ff0a0a0f0f0a0a0a0a20003300330033004515050555555555,0xffffffff20000000ffff0000ffffccffff13ff00ff00ff00f0f1f0f0f5f5f5f5dfffccffccffccffaaaafafaaaaaaaaa⟩,
    ⟨0x300400020008000,0xdfffffff0000ff000000330000af00ff00ff00ff0a0a0f0f0a0a0a0a20003300330033005505050555555555,0xffffffff20000000ffff0000ffffccffff00ff00ff00ff00f1f0f0f0f5f5f5f5dfffccffccffccffaaaafafaaaaaaaaa⟩,
    ⟨0x30400020008000,0xdfffffff0000ff330000330000a000ff00ff00ff0b0f0f0f0a0a0a0a20003300330033004515050555555555,0xffffffff20000000ffff0000ffffccffff13ff00ff00ff00f0f0f0f0f0f0f0f0dfffccffccffccffaaaafafaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5684a1604 0x28021200 records
  (include_str "../../../research/six-species-classification/condensed-returns/5684a1604-28021200/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/5684a1604-28021200/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/5684a1604-28021200/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row5684A1604N28021200

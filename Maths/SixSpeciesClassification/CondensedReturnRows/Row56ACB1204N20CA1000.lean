import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row56ACB1204N20CA1000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000400000a08000,0xdf00ffff0000f0f0000020a000d000cc008000cc0b000f0f0a0a0a0a20303333202033335500050555555555,0xffffffff00a00000ffff0000ffffcc00ff20ff33ff33ff33f0f0f0f0f0f0f0f0dcccccccccccccccaaaaeaaaaaaaaaaa⟩,
    ⟨0x1000400020008000,0xdf00ffff0000f0f0000020a000d000cc00a000cc0b000f0f0a0a0a0a20303333202033335500050555555555,0xffffffff20000000ffff0000ffffcc00ff00ff00ff00ff00f0f0f0f0f0f0f0f0dcccccccccccccccaaaaeaaaaaaaaaaa⟩,
    ⟨0x300400000a08000,0xdf00ffff0000ffff000020a000cf00cc008000cc0a000f0f0a0a0a0a20333333202033335500050555555555,0xffffffff00a00000ffff0000ffffcc00ff20ff33ff33ff33f1f0f0f0f5f5f5f5cfccccccccccccccaaaaeaaaaaaaaaaa⟩,
    ⟨0x300400020008000,0xdf00ffff0000ffff000020a000cf00cc00a000cc0a000f0f0a0a0a0a20333333202033335500050555555555,0xffffffff20000000ffff0000ffffcc00ff00ff00ff00ff00f1f0f0f0f5f5f5f5cfccccccccccccccaaaaeaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x56acb1204 0x20ca1000 records
  (include_str "../../../research/six-species-classification/condensed-returns/56acb1204-20ca1000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/56acb1204-20ca1000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/56acb1204-20ca1000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row56ACB1204N20CA1000

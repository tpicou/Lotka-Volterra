import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row56A4A1204N204A1000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000400000a08000,0xdf5fffff0000ffff000033ff00df00cc00cc00cc0b0a0f0f0a0a0a0a20333333333333335505050555555555,0xffffffff20a00000ffff0000ffffcc00ff20ff33ff33ff33f0f0f0f0f0f0f0f0dcccccccccccccccaaaafafaaaaaaaaa⟩,
    ⟨0x1000400020008000,0xdf00ffff0000ffff000033ff00df00cc00ff00cc0b000f0f0a0a0a0a20333333333333335500050555555555,0xffffffff20a00000ffff0000ffffcc00ff00ff00ff00ff00f0f0f0f0f0f0f0f0dcccccccccccccccaaaafafaaaaaaaaa⟩,
    ⟨0x300400000a08000,0xdf5fffff0000ffff000033ff00df00cc00cc00cc0a0a0f0f0a0a0a0a20333333333333335555050555555555,0xffffffff20a00000ffff0000ffffcc00ff20ff33ff33ff33f5f5f0f0f5f5f5f5cfccccccccccccccaaaafafaaaaaaaaa⟩,
    ⟨0x300400020008000,0xdf00ffff0000ffff000033ff00df00cc00ff00cc0a000f0f0a0a0a0a20333333333333335500050555555555,0xffffffff20a00000ffff0000ffffcc00ff00ff00ff00ff00f5f5f0f0f5f5f5f5cfccccccccccccccaaaafafaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x56a4a1204 0x204a1000 records
  (include_str "../../../research/six-species-classification/condensed-returns/56a4a1204-204a1000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/56a4a1204-204a1000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/56a4a1204-204a1000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row56A4A1204N204A1000

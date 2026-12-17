import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row3AAC21808N288021000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100120c00000000,0xff00ffcc0000fb000000ff0000fb00fb00ff00ff0c000f0c0000000031003133330033335555055555555555,0xffffffff00000000ffff04ffffff00ffff00ff04ff00ff00f1f3f0f3ffffffffccccceccccccccccaaaafaaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xff00ff000000fb000000ff0000ff00ff00ff00ff0c000f000000000031003133330033335555055555555555,0xffffffff00000000ffff04ffffff00ffff00ff00ff00ff00f1f3f0f3ffffffffccccceccccccccccaaaafaaaaaaaaaaa⟩,
    ⟨0x120c05000000,0xcc00ffcc0000fb000000ff0000fb00fb00ff00ff0c000f0c0000000031003133330033335555055555555555,0xffffffff01030003ffff04ffffff00ffff00ff04ff00ff00f1f3f0f3ffffffffccccceccccccccccaaaafaaaaaaaaaaa⟩,
    ⟨0x160005000000,0xcc00ff000000fb000000ff0000ff00ff00ff00ff0c000f000000000031003133330033335555055555555555,0xffffffff01030003ffff04ffffff00ffff00ff00ff00ff00f1f3f0f3ffffffffccccceccccccccccaaaafaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x3aac21808 0x288021000 records
  (include_str "../../../research/six-species-classification/four-gain/3aac21808-288021000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/3aac21808-288021000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/3aac21808-288021000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row3AAC21808N288021000

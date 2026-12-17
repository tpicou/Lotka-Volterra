import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row78EC50408N682450000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100000004300a00,0xaf00aa000000ddff0000ddff00af00aa00af00aa090000000d0f000020003333333033335555555511555555,0xffffffff10ff55ffffff0000ffff0200ff00ff00ff10ff55f0f0f5fff2f0ffffcdccccccccccccccaaaaaaaaaeaaaaaa⟩,
    ⟨0x100000006300000,0xaf0000000000ddff0000ffff00af000000af0000090000000d0f000020003333333033335555555511555555,0xffffffff10ff55ffffff0000ffff0000ff00ff00ff10ff55f0f0f5fff2f0ffffcdccccccccccccccaaaaaaaaaeaaaaaa⟩,
    ⟨0x100000014000a00,0xaf00aa000000ddff0000ddff00ff00aa00ff00aa090000000d0f000020003333330033335555555511555555,0xffffffff10ff55ffffff0000ffff0200ff00ff00ff00ff00f0f0f5fff2f0ffffcdccccccccccccccaaaaaaaaaeaaaaaa⟩,
    ⟨0x100000016000000,0xaf0000000000ddff0000ffff00ff000000ff0000090000000d0f000020003333330033335555555511555555,0xffffffff10ff55ffffff0000ffff0000ff00ff00ff00ff00f0f0f5fff2f0ffffcdccccccccccccccaaaaaaaaaeaaaaaa⟩ ]

condensed_return_refutation covered 0x78ec50408 0x682450000 records
  (include_str "../../../research/six-species-classification/four-gain/78ec50408-682450000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/78ec50408-682450000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/78ec50408-682450000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row78EC50408N682450000

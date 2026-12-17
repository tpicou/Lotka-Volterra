import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row34C4B0620N8030220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1022480000000000,0xffffffff0000bf230000003300f000ff000000000f0305050000000030003300000000004555555500000000,0xffffffff00000000ffff4050ffff0000ff02ff00ff03ff00f0f0fafaf0f0ffffceffccffcfffccffbaaaaaaaffffffff⟩,
    ⟨0x1200480000000000,0xffffffff0000bf000000000000ff00ff000000000f0005050000000030003300000000004555555500000000,0xffffffff00000000ffff4050ffff0000ff00ff00ff00ff00f0f0fafaf0f0ffffceffccffcfffccffbaaaaaaaffffffff⟩,
    ⟨0x200480050000000,0xcfffffff0000bf000000ff0000ff00ff00f000ff0f0005050f00000030003300300033004555555500000000,0xffffffff10000000ffff4050ffff0000ff00ff00ff00ff00f0f0fafaf0f0ffffceffccffcfffccffbaaaaaaaffffffff⟩,
    ⟨0x22480050000000,0xcfffffff0000bf230000ff3300f000ff00f000ff0f0305050f03000030003300300033004555555500000000,0xffffffff10000000ffff4050ffff0000ff02ff00ff03ff00f0f0fafaf0f0ffffceffccffcfffccffbaaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x34c4b0620 0x8030220 records
  (include_str "../../../research/six-species-classification/condensed-returns/34c4b0620-8030220/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/34c4b0620-8030220/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/34c4b0620-8030220/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row34C4B0620N8030220

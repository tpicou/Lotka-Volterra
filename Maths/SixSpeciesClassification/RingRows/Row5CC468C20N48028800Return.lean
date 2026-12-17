import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.RingRows.Row5CC468C20N48028800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1044280000000000,0xff55ff550000df440000000000f000ff00ff00ff0f0402000000000023113311000000005000540055005500,0xffffffff00000000ffff2030ffff00ffff04ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaebfaaffaaaaaaaa⟩,
    ⟨0x1400280000000000,0xff55ff550000df000000000000fc00ff00ff00ff0f0002000000000023113311000000005000540055005500,0xffffffff00000000ffff2030ffff00ffff00ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaebfaaffaaaaaaaa⟩,
    ⟨0x400280030000000,0xaf55ff550000cf000000330000fc00ff00ff00ff0f0002000300000023113311000000005000540055005500,0xffffffff10000000ffff2030ffff00ffff00ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaebfaaffaaaaaaaa⟩,
    ⟨0x44280030000000,0xaf55ff550000cf440000330000f000ff00ff00ff0f0402000300000023113311000000005000540055005500,0xffffffff10000000ffff2030ffff00ffff04ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaebfaaffaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5cc468c20 0x48028800 records
  (include_str "../../../research/six-species-classification/ring-rows/5cc468c20-48028800/cover.cnf")
  (include_str "../../../research/six-species-classification/ring-rows/5cc468c20-48028800/cover.lrat")
  (include_str "../../../research/six-species-classification/ring-rows/5cc468c20-48028800/cover.rules")

end Maths.SixSpeciesClassification.RingRows.Row5CC468C20N48028800

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row58C468C30N8028800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1044280000000000,0xff55ff550000df440000000000f000ff00ff00ff0f0402000000000023113311000000005000550055005500,0xffffffff00000000ffff2030ffff00ffff04ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaeffaaffaaffaaff⟩,
    ⟨0x1400280000000000,0xff55ff550000df000000000000fc00ff00ff00ff0f0002000000000023113311000000005000550055005500,0xffffffff00000000ffff2030ffff00ffff00ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaeffaaffaaffaaff⟩,
    ⟨0x400280030000000,0xaf55ff550000cf000000330000fc00ff00ff00ff0f0002000300000023113311000000005000550055005500,0xffffffff10000000ffff2030ffff00ffff00ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaeffaaffaaffaaff⟩,
    ⟨0x44280030000000,0xaf55ff550000cf440000330000f000ff00ff00ff0f0402000300000023113311000000005000550055005500,0xffffffff10000000ffff2030ffff00ffff04ff00ff00ff00f0f0fcfcf0ffffffdcccccccffffffffaeffaaffaaffaaff⟩ ]

condensed_return_refutation covered 0x58c468c30 0x8028800 records
  (include_str "../../../research/six-species-classification/condensed-returns/58c468c30-8028800/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/58c468c30-8028800/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/58c468c30-8028800/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row58C468C30N8028800

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row2CE528908N8028800

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x20020c044000000,0xf3ffffff0000bf000000550000bf00bf005500550c000e0c0400000033001333110000005155555500000000,0xffffffff04000000ffff40ffffff00ffff00ff40ff00ff00f3f3f0f3f3fff0ffccccecccccffffffaeaaaaaaffffffff⟩,
    ⟨0x200600044000000,0xf3ffffff0000bf000000550000ff00ff005500550c000e000400000033001333110000005155555500000000,0xffffffff04000000ffff40ffffff00ffff00ff00ff00ff00f3f3f0f3f3fff0ffccccecccccffffffaeaaaaaaffffffff⟩,
    ⟨0x60020c000000000,0xffffffff0000bf000000000000bf00bf000000000c000e0c0000000033001333000000005155555500000000,0xffffffff00000000ffff40ffffff00ffff00ff40ff00ff00f3f3f0f3f3fff0ffccccecccccffffffaeaaaaaaffffffff⟩,
    ⟨0x600600000000000,0xffffffff0000bf000000000000ff00ff000000000c000e000000000033001333000000005155555500000000,0xffffffff00000000ffff40ffffff00ffff00ff00ff00ff00f3f3f0f3f3fff0ffccccecccccffffffaeaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x2ce528908 0x8028800 records
  (include_str "../../../research/six-species-classification/condensed-returns/2ce528908-8028800/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/2ce528908-8028800/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/2ce528908-8028800/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row2CE528908N8028800

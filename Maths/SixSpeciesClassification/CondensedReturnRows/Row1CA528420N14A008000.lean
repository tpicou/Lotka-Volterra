import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row1CA528420N14A008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1208000000c00000,0xbaaafaaa0000db880000cfcc00bf00ff003f00ff0f050f050f0f0f0f30223222303333334555055555555555,0xffffffff45550555ffff0000ffff0000ff00ff00ffc0ff00f0faf0faf0f0f0f0cfcccccccfccccccbaaafaaaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xbafafafa0000dbc80000030000bf00ff000f000f0f050f050f0f0f0f30323232000000004555055555555555,0xffffffff00000000ffff0000ffff0000ff40ff00ff00ff00f0faf0faf0f0f0f0cfcccccccfccccccbaaafaaaaaaaaaaa⟩,
    ⟨0x208500000c00000,0xbaaafaaa0000cb880000cfcc00bf00ff003f00ff0f050f050f0f0f0f30223222303333334555055555555555,0xffffffff45550555ffff3033ffff3033ff00ff00ffc0ff00f0faf0faf0f0f0f0cfcccccccfccccccbaaafaaaaaaaaaaa⟩,
    ⟨0x248500000000000,0xbafafafa0000cbc80000030000bf00ff000f000f0f050f050f0f0f0f30323232000000004555055555555555,0xffffffff00000000ffff3033ffff3033ff40ff00ff00ff00f0faf0faf0f0f0f0cfcccccccfccccccbaaafaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x1ca528420 0x14a008000 records
  (include_str "../../../research/six-species-classification/condensed-returns/1ca528420-14a008000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/1ca528420-14a008000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/1ca528420-14a008000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row1CA528420N14A008000

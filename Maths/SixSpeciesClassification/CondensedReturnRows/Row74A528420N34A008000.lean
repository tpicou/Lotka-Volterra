import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row74A528420N34A008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1208000000c00000,0xbaaafaaa0000da880000cccc00bf00ff000f00ff0f050f050f0f0f0f30333333303333334555055555555555,0xffffffff45550555ffff0000ffff0000ff00ff00ffc0ff00f0faf0faf0f0f0f0ceccccccccccccccbaaafaaaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xbafafafa0000dac80000000000bf00ff000f000f0f050f050f0f0f0f30333333003333334555055555555555,0xffffffff00000000ffff0000ffff0000ff40ff00ff00ff00f0faf0faf0f0f0f0ceccccccccccccccbaaafaaaaaaaaaaa⟩,
    ⟨0x208500000c00000,0xbaaafaaa0000ca880000cccc00bf00ff003f00ff0f050f050f0f0f0f30333333303333334555055555555555,0xffffffff45550555ffff1033ffff0033ff00ff00ffc0ff00f0faf0faf0f0f0f0ceccccccccccccccbaaafaaaaaaaaaaa⟩,
    ⟨0x248500000000000,0xbafafafa0000cac80000000000bf00ff000f000f0f050f050f0f0f0f30333333003333334555055555555555,0xffffffff00000000ffff1033ffff0033ff40ff00ff00ff00f0faf0faf0f0f0f0ceccccccccccccccbaaafaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x74a528420 0x34a008000 records
  (include_str "../../../research/six-species-classification/condensed-returns/74a528420-34a008000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/74a528420-34a008000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/74a528420-34a008000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row74A528420N34A008000

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N480409000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10200c8000000000,0xdcffcccc0000b3ff0000ffff00ff004c000000000b0a080a000a000a30003333333333334555555505555555,0xffffffff00000000ffff4c00ffff0000ff00ffa0ff00ffa0f4f5f5f5f0f5f5f5ccffccccccccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x1020408000000000,0xd0ffcccc0000b0ff0000f0ff00ff004c000000000b0a0c0a000a000a30003333303333334555555505555555,0xffffffff00000000ffff4c00ffff0000ff00ffa0ff00ffa0f0f0f0f0f0f0f0f0ccffccccccccccccbaaaaaaaaaaaaaaa⟩,
    ⟨0x200c8050000000,0xccffcccc0000b3ff0000ffff00ff004c00ff00000a0a080a0f0a000a33003333333333334555555505555555,0xffffffff33003333ffff4c00ffff0000ff00ffa0ff00ffa0f4f5f5f5f0f5f5f5ccffccccccccccccaaaaaaaafaaaaaaa⟩,
    ⟨0x20408050000000,0xc0ffcccc0000b0ff0000f0ff00ff004c00ff00000a0a0c0a0f0a000a30003333303333334555555505555555,0xffffffff33003333ffff4c00ffff0000ff00ffa0ff00ffa0f0f0f0f0f0f0f0f0ccffccccccccccccaaaaaaaafaaaaaaa⟩ ]

condensed_return_refutation covered 0x6aa509804 0x480409000 records
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-480409000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-480409000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6aa509804-480409000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6AA509804N480409000

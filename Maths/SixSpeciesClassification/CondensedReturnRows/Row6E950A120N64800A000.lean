import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6E950A120N64800A000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000208000c00000,0xbfaaaaaa0000ff550000ffff00bf00ff000f00ff0d080b080c0c0f0c33220222333303334055555555555555,0xffffffff40555555ffff00aaffff0000ff00ff00ffc0ff00f0f0f0f0f0f0f0f0ccccfcccccccfcccbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040208000000000,0xbfffaaaa0000ff550000ffff00bf00ff000000ff0d0c0b080000030033330222000000004055555555555555,0xffffffff00000000ffff00aaffff0000ff40ff00ff00ff00f0f0f0f0f0f0f0f0ccccfcccccccfcccbaaaaaaaaaaaaaaa⟩,
    ⟨0x500208000c00000,0xbfaaaaaa0000ff550000ffff00bf00ff003f00ff0c080b080c0c0f0c33220222333303334055555555555555,0xffffffff40555555ffff00aaffff0000ff00ff00ffc0ff00f1f3f0f3f0f3f0f3ccccfcccccccfcccafaaaaaaaaaaaaaa⟩,
    ⟨0x540208000000000,0xbfffaaaa0000ff550000ffff00bf00ff000000ff0c0c0b080000030033330222000000004055555555555555,0xffffffff00000000ffff00aaffff0000ff40ff00ff00ff00f1f3f0f3f0f3f0f3ccccfcccccccfcccafaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6e950a120 0x64800a000 records
  (include_str "../../../research/six-species-classification/condensed-returns/6e950a120-64800a000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6e950a120-64800a000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6e950a120-64800a000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6E950A120N64800A000

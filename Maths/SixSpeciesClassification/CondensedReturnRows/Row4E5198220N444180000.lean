import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row4E5198220N444180000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100028000c000000,0xbafaaaaa0000f5f50000ffff00d800b800cc00fc0b0f0f0f030f0f0f32320222333303334505555555555555,0xffffffff45055555ffff0a0affff0000ff00ff00ff00ff00f0f0f0f0fcf0f0f0ccccfcccccccfcccbaaaaaaaaaaaaaaa⟩,
    ⟨0x1400280000000000,0xbfffaaaa0000f5f50000ffff00dc00b8000000300b0f0f0f00000f0f33330222000000004505555555555555,0xffffffff00000000ffff0a0affff0000ff00ff00ff00ff00f4f0f0f0f0f0f0f0ccccfcccccccfcccbaaaaaaaaaaaaaaa⟩,
    ⟨0x450280000000000,0xbfffaaaa0000f5f50000ffff00cc00b8000000300b0f0f0f00000f0f33330222000000004505555555555555,0xffffffff00000000ffff0a0affff0000ff33ff03ff33ff03f4f0f0f0f0f0f0f0ccccfcccccccfcccaafaaaaaaaaaaaaa⟩,
    ⟨0x5028000c000000,0xbafaaaaa0000f5f50000ffff00c800b800cc00fc0b0f0f0f030f0f0f32320222333303334505555555555555,0xffffffff45055555ffff0a0affff0000ff33ff03ff33ff03f0f0f0f0fcf0f0f0ccccfcccccccfcccaafaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x4e5198220 0x444180000 records
  (include_str "../../../research/six-species-classification/condensed-returns/4e5198220-444180000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/4e5198220-444180000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/4e5198220-444180000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row4E5198220N444180000

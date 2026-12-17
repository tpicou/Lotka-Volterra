import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row766590420N442490000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x104000a00300000,0xafafaaaa0000dddd0000ffff00af00aa0000000009050000000f000022333333003033335511555555555555,0xffffffff00105555ffff0202ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x106000000300000,0xafaf00000000ddff0000ffff00af00000000000009050000000f000020333333003033335511555555555555,0xffffffff00105555ffff0000ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x114000a00000000,0xffffaaaa0000dddd0000ffff00af00aa00000000090500000000000022333333000033335511555555555555,0xffffffff00000000ffff0202ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000ddff0000ffff00af000000000000090500000000000020333333000033335511555555555555,0xffffffff00000000ffff0000ffff0000ff10ff55fffffffff0f2f5fff0f0ffffcdccccccccccccccaaaeaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x766590420 0x442490000 records
  (include_str "../../../research/six-species-classification/four-gain/766590420-442490000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/766590420-442490000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/766590420-442490000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row766590420N442490000

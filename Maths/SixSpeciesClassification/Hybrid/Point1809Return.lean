import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.Hybrid.Point1809Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x4500810400000,0xf0bff0aa0000cfff0000ffff00f0007000f000f00f0f07070f0f0f0f30333022003000004040455555555555,0xffffffff00400555ffff1000ffff0000ff0fff8fff0fff0ff0f0f0f8f0f0f0f0cccccdcdffcfffcfaaaeaaaaaaaaaaaa⟩,
    ⟨0x4500820400000,0xf0bff0aa0000cfff0000ffff00f0007000f000f00f0f07070f0f0f0f30333022003000004040455555555555,0xffffffff00400555ffff1000ffff0000ff0fff8fff0fff0ff0f0f0f8f0f0f0f0cccccdcdffcfffcfaaaebaaaaaaaaaaa⟩,
    ⟨0x4500820c00000,0xf0bff0aa0000cfff0000ffff00f0007000f000f00f0f07070f0f0f0f30333022003000004040455555555555,0xffffffff00400555ffff1000ffff0000ff0fff8fff0fff0ff0f0f0f8f0f0f0f0cccccdcdffcfffcfaaaebaaaaaaaaaaa⟩,
    ⟨0x4500830400000,0xf0bff0aa0000cfff0000ffff00f0007000f000f00f0f07070f0f0f0f30333022003000004040455555555555,0xffffffff00400555ffff1000ffff0000ff0fff8fff0fff0ff0f0f0f8f0f0f0f0cccccdcdffcfffcfaaaebaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x4e598a520 0x440100500 records
  (include_str "../../../research/six-species-classification/joint30/4e598a520-440100500/cover.cnf")
  (include_str "../../../research/six-species-classification/joint30/4e598a520-440100500/cover.lrat")
  (include_str "../../../research/six-species-classification/joint30/4e598a520-440100500/cover.rules")

end Maths.SixSpeciesClassification.Hybrid.Point1809Rows

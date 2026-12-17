import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row66C50A320N64C100100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000208000c00000,0xb0aaaaaa0000f0550000f0ff00b000f0003000f00f0f0a0f0f0f000f30300030303000304555555555555555,0xffffffff45555555ffff00aaffff0000ff00ff00ffcfff00f0f0f0f0f0f0f0f0cfcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1040208000000000,0xb0ffaaaa0000f0550000f0ff00b000f0000000f00f0f0a0f0000000f30300030000000304555555555555555,0xffffffff00000000ffff00aaffff0000ff45ff00ff00ff00f0f0f0f0f0f0f0f0cfcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1200028000c00000,0xb2aaaaaa0000f3550000f3ff00b200f3003000f30f0f000f0f0f000f30300030303000304555555555555555,0xffffffff45555555ffff00aaffff0000ff00ff00ffcfff00f0f0f3f0f0f0f3f0cfcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩,
    ⟨0x1240028000000000,0xb2ffaaaa0000f3550000f3ff00b200f3000000f30f0f000f0000000f30300030000000304555555555555555,0xffffffff00000000ffff00aaffff0000ff45ff00ff00ff00f0f0f3f0f0f0f3f0cfcfffcfcfcfffcfbaaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x66c50a320 0x64c100100 records
  (include_str "../../../research/six-species-classification/condensed-returns/66c50a320-64c100100/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/66c50a320-64c100100/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/66c50a320-64c100100/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row66C50A320N64C100100

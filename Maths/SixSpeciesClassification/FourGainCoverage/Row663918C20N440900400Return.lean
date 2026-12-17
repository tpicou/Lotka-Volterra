import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourGainCoverage.Row663918C20N440900400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1100022000c0000,0x8bbb02220000fff50000ffff00bb0022000000000c0f0f0f0f0f0f0f33310000333300004505555555555555,0xffffffff00040055ffff0002ffff0000ff04ff05ff0fff0ff3f0f0f0f0f0f0f0ccceffffccccffffaabaaaaaaaaaaaaa⟩,
    ⟨0x1120000000c0000,0x8bbb00000000ffff0000ffff00bb0000000000000c0f0f0f0f0f0f0f33310000333300004505000055550000,0xffffffff00040055ffff0000ffff0000ff04ff05ff0fff0ff3f0f0f0f0f0f0f0ccceffffccccffffaabaaaaaaaaaaaaa⟩,
    ⟨0x114002200000000,0x8fff02220000fff50000ffff00bb0022000000000c0f0f0f0f0f0f0f33310000333300004505555555555555,0xffffffff00000000ffff0002ffff0000ff04ff05ff0fff0ff3f0f0f0f0f0f0f0ccceffffccccffffaabaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0x8fff00000000ffff0000ffff00bb0000000000000c0f0f0f0f0f0f0f33310000333300004505000055550000,0xffffffff00000000ffff0000ffff0000ff04ff05ff0fff0ff3f0f0f0f0f0f0f0ccceffffccccffffaabaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x663918c20 0x440900400 records
  (include_str "../../../research/six-species-classification/four-gain-pair/663918c20-440900400/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain-pair/663918c20-440900400/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain-pair/663918c20-440900400/cover.rules")

end Maths.SixSpeciesClassification.FourGainCoverage.Row663918C20N440900400

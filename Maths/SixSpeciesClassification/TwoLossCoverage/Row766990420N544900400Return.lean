import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.TwoLossCoverage.Row766990420N544900400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1100022000c0000,0xbbbbaaaa0000f5f50000ffff00bb00aa00000000080f0f0f00000f0f21310000003300005505555555555555,0xffffffff00040055ffff0002ffff0000ff04ff55fffffffff1f0f0f0f0f0f0f0ccceddffccccffffaabaaaaaaaaaaaaa⟩,
    ⟨0x1120000000c0000,0xbbbb00000000f7ff0000ffff00bb000000000000080f0f0f00000f0f21310000003300005505555555555555,0xffffffff00040055ffff0000ffff0000ff04ff55fffffffff1f0f0f0f0f0f0f0ccceddffccccffffaabaaaaaaaaaaaaa⟩,
    ⟨0x114002200000000,0xffffaaaa0000f5f50000ffff00bb00aa00000000080f0f0f00000f0f21310000003300005505555555555555,0xffffffff00000000ffff0002ffff0000ff04ff55fffffffff1f0f0f0f0f0f0f0ccceddffccccffffaabaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffff00000000f7ff0000ffff00bb000000000000080f0f0f00000f0f21310000003300005505555555555555,0xffffffff00000000ffff0000ffff0000ff04ff55fffffffff1f0f0f0f0f0f0f0ccceddffccccffffaabaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x766990420 0x544900400 records
  (include_str "../../../research/six-species-classification/two-loss/766990420-544900400/cover.cnf")
  (include_str "../../../research/six-species-classification/two-loss/766990420-544900400/cover.lrat")
  (include_str "../../../research/six-species-classification/two-loss/766990420-544900400/cover.rules")

end Maths.SixSpeciesClassification.TwoLossCoverage.Row766990420N544900400

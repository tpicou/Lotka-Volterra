import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row646930618N830400

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1028000044000000,0xf3ffffff0000ffff0000555500df0033004400000f0200000400000023330000111100005155555500000000,0xffffffff04000000ffff0000ffff0000ff20ff00ff33fffff0fcf0fff0fcffffdcccffffccccffffaeaaaaaaffffffff⟩,
    ⟨0x1428000000000000,0xffffffff0000ffff0000000000df0033000000000f0200000000000023330000000000005155555500000000,0xffffffff00000000ffff0000ffff0000ff20ff00ff33fffff0fcf0fff0fcffffdcccffffccccffffaeaaaaaaffffffff⟩,
    ⟨0x28300044000000,0xf3ffffff0000afff0000555500df0033004400000f0203000400000023330000111100005155555500000000,0xffffffff04000000ffff1000ffff0000ff20ff00ff33fffff0fcf0fff0fcffffdcccffffccccffffaeaaaaaaffffffff⟩,
    ⟨0x428300000000000,0xffffffff0000afff0000000000df0033000000000f0203000000000023330000000000005155555500000000,0xffffffff00000000ffff1000ffff0000ff20ff00ff33fffff0fcf0fff0fcffffdcccffffccccffffaeaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x646930618 0x830400 records
  (include_str "../../../research/six-species-classification/condensed-returns/646930618-830400/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/646930618-830400/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/646930618-830400/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row646930618N830400

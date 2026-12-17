import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3AA168C0CN382008008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x380048000000,0xc000fc0c00008ccc0000cccc00cc00ff00cc000f0c0007000c000f0023332333333333334400550004000500,0xffffffff0f0f0303ffff7333ffff3333ff00ff00ff00ff00f0f0f8fcf0f0f0f0ccccdcccccccccccaaffaafffafffaff⟩,
    ⟨0x40380008400000,0xc040fc5c00008ccc0000cccc00cc00ff000c000f0c0507010c050f0523332333333333334400550004000500,0xffffffff0f0f0303ffff7333ffff3333ff00ff00ff50ff50f0f0f8fcf0f0f0f0ccccdcccccccccccaaffaafffafffaff⟩,
    ⟨0x40480008400000,0xc040cc4c00008ccc0000cccc00cc00cf000c000f0c0507010c050f0533333333333333334400450004000500,0xffffffff0f0f0303ffff7333ffff3333ff00ff00ff50ff50f0f0f8fcf0f0f0f0ccccccccccccccccaaffaafffafffaff⟩,
    ⟨0x480048000000,0xc0004c0c00008ccc0000cccc00cc00cf00cc000f0c0005000c00050033333333333333334400450004000500,0xffffffff0f0f0303ffff7333ffff3333ff00ff00ff00ff00f0f0f8fcf0f0f0f0ccccccccccccccccaaffaafffafffaff⟩ ]

condensed_return_refutation covered 0x3aa168c0c 0x382008008 records
  (include_str "../../../research/six-species-classification/condensed-returns/3aa168c0c-382008008/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3aa168c0c-382008008/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3aa168c0c-382008008/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3AA168C0CN382008008

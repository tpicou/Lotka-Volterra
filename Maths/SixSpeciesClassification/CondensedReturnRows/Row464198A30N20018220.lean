import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row464198A30N20018220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1000280044000000,0xf000ff330000df330000455500ff00ff00ff00ff0f0003000500030023003300330033005000551100000000,0xffffffff05050000ffff2000ffff3000ff00ff00ff00ff00f0f0fcfff0f0fcffdcffccffccffccffafafaaaaffffffff⟩,
    ⟨0x1400280000000000,0xfc00ff330000dd110000000000ff00ff00ff00ff0d0003000000030023003300330033005000551100000000,0xffffffff00000000ffff2000ffff3000ff00ff00ff00ff00f0f0fcfff0f0fcffdcffccffccffccffafafaaaaffffffff⟩,
    ⟨0x30280044000000,0xf030ff330000df330000455500af00ff00ff00ff0f0303000505030023003300330033005010551100000000,0xffffffff05050000ffff2000ffff3000ff10ff00ff00ff00f0f0fcfff0f0fcffdcffccffccffccffafafaaaaffffffff⟩,
    ⟨0x430280000000000,0xfc30ff330000df330000000000af00ff00ff00ff0f0303000000030023003300330033005010551100000000,0xffffffff00000000ffff2000ffff3000ff10ff00ff00ff00f0f0fcfff0f0fcffdcffccffccffccffafafaaaaffffffff⟩ ]

condensed_return_refutation covered 0x464198a30 0x20018220 records
  (include_str "../../../research/six-species-classification/condensed-returns/464198a30-20018220/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/464198a30-20018220/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/464198a30-20018220/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row464198A30N20018220

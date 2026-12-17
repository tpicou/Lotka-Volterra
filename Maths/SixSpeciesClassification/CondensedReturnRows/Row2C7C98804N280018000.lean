import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row2C7C98804N280018000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100c208000000000,0xffccffcc0000ff7f0000ffff00b300ff00ff00ff0b080a080500000033330033333333334544554400000000,0xffffffff00000000ffff0080ffff0000ff0cff00ff00ff00f4f7f5f7f0ffffffccccecccccccccccbabbaabbaaffffff⟩,
    ⟨0x1040208000000000,0xffccffcc0000ff7f0000ffff00b300ff00ff00ff0b0d0a080505000030330033333333334544554400000000,0xffffffff00000000ffff0080ffff0000ff40ff00ff00ff00f0f0f0f0f0f0f0f0ccccecccccccccccbabaaabbaafaffff⟩,
    ⟨0x40208050000000,0xcfccffcc0000ff7f0000ffff00b300ff00ff00ff0b0d0a080505000030330033333333334544554400000000,0xffffffff10330033ffff0080ffff0000ff40ff00ff00ff00f0f0f0f0f0f0f0f0ccccecccccccccccaabaaabbfafaffff⟩,
    ⟨0xc208050000000,0xcfccffcc0000ff7f0000ffff00b300ff00ff00ff0b080a080500000033330033333333334544554400000000,0xffffffff10330033ffff0080ffff0000ff0cff00ff00ff00f4f7f5f7f0ffffffccccecccccccccccaabbaabbfaffffff⟩ ]

condensed_return_refutation covered 0x2c7c98804 0x280018000 records
  (include_str "../../../research/six-species-classification/condensed-returns/2c7c98804-280018000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/2c7c98804-280018000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/2c7c98804-280018000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row2C7C98804N280018000

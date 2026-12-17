import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row6E650A808N480500000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x120008c000000000,0xffffcccc0000bf3f0000ffff00ba0088000000000f0f070f0f0f0f0f30303333333333334555444400000000,0xffffffff00000000ffff00c0ffff0000ff45ff77ff0ffffff0f0f8f0f0f0f0f0ceccccccccccccccbaaabbbbffffffff⟩,
    ⟨0x1200480000000000,0xffffcccc0000bf3f0000ffff00ba00c8000000000f0f070f0f0f0f0f30003333333333334555444400000000,0xffffffff00000000ffff4000ffff0000ff00ff00ff00ff00f0f0f8f0f0f0f0f0ceccccccccccccccbaaabbbbffffffff⟩,
    ⟨0x20008c050000000,0xcfffcccc0000bf3f0000ffff00ba0088005000000f0f070f0f0f0f0f30303333333333334555444400000000,0xffffffff10003333ffff00c0ffff0000ff45ff77ff0ffffff0f0f8f0f0f0f0f0ceccccccccccccccbaaabbbbffffffff⟩,
    ⟨0x200480050000000,0xcfffcccc0000bf3f0000ffff00ba00c8005000000f0f070f0f0f0f0f30003333333333334555444400000000,0xffffffff10003333ffff4000ffff0000ff00ff00ff00ff00f0f0f8f0f0f0f0f0ceccccccccccccccbaaabbbbffffffff⟩ ]

condensed_return_refutation covered 0x6e650a808 0x480500000 records
  (include_str "../../../research/six-species-classification/condensed-returns/6e650a808-480500000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/6e650a808-480500000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/6e650a808-480500000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row6E650A808N480500000

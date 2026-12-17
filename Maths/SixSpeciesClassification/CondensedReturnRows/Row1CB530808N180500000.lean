import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row1CB530808N180500000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100c280000000000,0xfcfcfcfc0000f7ff0000ffff00b800a8005000000b030f0f0f0f0f0f33330303333333334454545400000000,0xffffffff00000000ffff0800ffff0000ff47ff57ff0ffffff0fcf0f0f0f0f0f0ccccfcfcccccccccbbabababafafffff⟩,
    ⟨0x1400280000000000,0xfcfcfcfc0000f7ff0000ffff00bd00a8005500000b030f0f0f0f0f0f33030303333333334454545400000000,0xffffffff00000000ffff0800ffff0000ff00ff00ff00ff00f4f0f0f0f0f0f0f0ccccfcfcccccccccbbaaababafaaffff⟩,
    ⟨0x400280050000000,0xccfcfcfc0000f7ff0000ffff00bd00a8005500000b030f0f0f0f0f0f33030303333333334454545400000000,0xffffffff13030303ffff0800ffff0000ff00ff00ff00ff00f4f0f0f0f0f0f0f0ccccfcfcccccccccabaaababffaaffff⟩,
    ⟨0xc280050000000,0xccfcfcfc0000f7ff0000ffff00b800a8005000000b030f0f0f0f0f0f33330303333333334454545400000000,0xffffffff13030303ffff0800ffff0000ff47ff57ff0ffffff0fcf0f0f0f0f0f0ccccfcfcccccccccababababffafffff⟩ ]

condensed_return_refutation covered 0x1cb530808 0x180500000 records
  (include_str "../../../research/six-species-classification/condensed-returns/1cb530808-180500000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/1cb530808-180500000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/1cb530808-180500000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row1CB530808N180500000

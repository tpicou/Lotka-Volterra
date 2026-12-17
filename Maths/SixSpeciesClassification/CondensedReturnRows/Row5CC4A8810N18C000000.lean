import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row5CC4A8810N18C000000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x10280c0000000000,0xfcfcfcfc0000b8a80000000000f700ff00ff00ff0b0f030f0f0f0f0f33033303333333334454545400000000,0xffffffff00000000ffff4757ffff0fffff08ff00ff00ff00f0f0fcf0f0f0f0f0ccfcccfcccccccccbbabababffffffff⟩,
    ⟨0x1428000000000000,0xfcfcfcfc0000bca80000000000f700ff00ff00ff0b0f030f0f0f0f0f33030303333333334454545400000000,0xffffffff00000000ffff0000ffff0000ff08ff00ff00ff00f4f0f0f0f0f0f0f0ccfcccfcccccccccbbabababffffffff⟩,
    ⟨0x280c0050000000,0xccfcfcfc0000b8a80000500000f700ff00ff00ff0b0f030f0f0f0f0f33033303333333334454545400000000,0xffffffff13030303ffff4757ffff0fffff08ff00ff00ff00f0f0fcf0f0f0f0f0ccfcccfcccccccccbbabababffffffff⟩,
    ⟨0x428000050000000,0xccfcfcfc0000bca80000500000f700ff00ff00ff0b0f030f0f0f0f0f33030303333333334454545400000000,0xffffffff13030303ffff0000ffff0000ff08ff00ff00ff00f4f0f0f0f0f0f0f0ccfcccfcccccccccbbabababffffffff⟩ ]

condensed_return_refutation covered 0x5cc4a8810 0x18c000000 records
  (include_str "../../../research/six-species-classification/condensed-returns/5cc4a8810-18c000000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/5cc4a8810-18c000000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/5cc4a8810-18c000000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row5CC4A8810N18C000000

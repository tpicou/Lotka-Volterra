import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row54A528630N428420

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x1048220000000000,0xffffffff0000f0ff0000000000bf0023000000330f0503050000000030330000000000004555555500000000,0xffffffff00000000ffff0200ffff0300ff40ff50ff00ff00f0faf0faf0fff0ffceccffffcfccffffbaaaaaaaffffffff⟩,
    ⟨0x1248000000000000,0xffffffff0000faff0000000000bb0000000000000b0500050000000030330000000000004555555500000000,0xffffffff00000000ffff0000ffff0000ff40ff50ff00ff00f0faf0faf0fff0ffceccffffcfccffffbaaaaaaaffffffff⟩,
    ⟨0x248000050000000,0xcfffffff0000faff0000505500bf0000005500000f0500050500000030330000101100004555555500000000,0xffffffff10000000ffff0000ffff0000ff40ff50ff00ff00f0faf0faf0fff0ffceccffffcfccffffbaaaaaaaffffffff⟩,
    ⟨0x48220050000000,0xcfffffff0000f0ff0000505500bf0023005500330f0503050500030030330000101100004555555500000000,0xffffffff10000000ffff0200ffff0300ff40ff50ff00ff00f0faf0faf0fff0ffceccffffcfccffffbaaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x54a528630 0x428420 records
  (include_str "../../../research/six-species-classification/condensed-returns/54a528630-428420/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/54a528630-428420/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/54a528630-428420/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row54A528630N428420

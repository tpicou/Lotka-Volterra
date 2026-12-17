import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC483820NA8002020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114020200000000,0xdfffffff0000ff550000000000f300ff00ff00ff0f0500000000000023030202333333334015050500000000,0xffffffff00000000ffff0002ffff00ffff04ff00ff00ff00f0f2fffff0ffffffccdcccccccccccccabaaaaaaafffffff⟩,
    ⟨0x116000000000000,0xdfffffff0000ffff0000000000f300ff00ff00ff0f0500000000000023030000333333334015050500000000,0xffffffff00000000ffff0000ffff0000ff04ff00ff00ff00f0f2fffff0ffffffccdcccccccccccccabaaaaaaafffffff⟩,
    ⟨0x14020205000000,0xccffffff0000ff550000ff0000f300ff00ff00ff0f0500000f00000033030202333333334015050500000000,0xffffffff11000000ffff0002ffff00ffff04ff00ff00ff00f0f2fffff0ffffffccdcccccccccccccabaaaaaaafffffff⟩,
    ⟨0x16000005000000,0xccffffff0000ffff0000ff0000f300ff00ff00ff0f0500000f00000033030000333333334015050500000000,0xffffffff11000000ffff0000ffff0000ff04ff00ff00ff00f0f2fffff0ffffffccdcccccccccccccabaaaaaaafffffff⟩ ]

condensed_return_refutation covered 0x4ec483820 0xa8002020 records
  (include_str "../../../research/six-species-classification/four-gain/4ec483820-a8002020/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/4ec483820-a8002020/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/4ec483820-a8002020/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row4EC483820NA8002020

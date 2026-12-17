import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row723862408N222020008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x102005004040000,0xff33ffff0000cdcf00000c0c00fd00f000ff00ff0f030f0f0000000022333333030303034505000004040000,0xffffffff000c0000ffff0030ffff3333ff02ff00ff00ff00f0fcf0f0ffffffffcdccccccccccccccaabaaaffaabbaaff⟩,
    ⟨0x106005000000000,0xffffffff0000cdcf0000000000fd00f000ff00ff0f030f0f0000000022333333030303034505000000000000,0xffffffff00000000ffff0030ffff3333ff02ff00ff00ff00f0fcf0f0ffffffffcdccccccccccccccaabaaaffaabbaaff⟩,
    ⟨0x112000004040000,0xff33ffff0000ffff00000c0c00fd000000ff00ff0f030f0f0000000022333333030303034505000004040000,0xffffffff000c0000ffff0000ffff0000ff02ff00ff00ff00f0fcf0f0ffffffffcdccccccccccccccaabaaaffaabbaaff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000fd000000ff00ff0f030f0f0000000022333333030303034505000000000000,0xffffffff00000000ffff0000ffff0000ff02ff00ff00ff00f0fcf0f0ffffffffcdccccccccccccccaabaaaffaabbaaff⟩ ]

condensed_return_refutation covered 0x723862408 0x222020008 records
  (include_str "../../../research/six-species-classification/four-gain/723862408-222020008/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/723862408-222020008/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/723862408-222020008/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row723862408N222020008

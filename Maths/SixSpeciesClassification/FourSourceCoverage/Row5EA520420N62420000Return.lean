import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N62420000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1020050000c0000,0xbbbbffff0000cfcf0000cccc00cf000000cc00000b0b000f0000000021113333333333334055005055555555,0xffffffff00040000ffff0010ffff0033ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩,
    ⟨0x106005000000000,0xbfffffff0000cfcf0000000000cf0000000000000b0b000f0000000021113333000000004055005055555555,0xffffffff00000000ffff0010ffff0033ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩,
    ⟨0x1120000000c0000,0xbbbbffff0000ffff0000cccc00cf000000cc00000b0b000f0000000021113333333333334055000055555555,0xffffffff00040000ffff0000ffff0000ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩,
    ⟨0x116000000000000,0xbfffffff0000ffff0000000000cf0000000000000b0b000f0000000021113333000000004055000055555555,0xffffffff00000000ffff0000ffff0000ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5ea520420 0x62420000 records
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-62420000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-62420000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea520420-62420000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA520420N62420000

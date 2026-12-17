import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA462420N62460000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1020050000c0000,0xbbbbffff0000cfcf00000c0c008f0000000c00000b0b0f0f0000000021113333030303035055505055555555,0xffffffff00040000ffff0010ffff0033ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x106005000000000,0xffffffff0000cfcf00000000008f0000000000000b0b0f0f0000000021113333000000005055505055555555,0xffffffff00000000ffff0010ffff0033ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x1120000000c0000,0xbbbbffff0000ffff00000c0c008f0000000c00000b0b0f0f0000000021113333030303035055000055555555,0xffffffff00040000ffff0000ffff0000ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xffffffff0000ffff00000000008f0000000000000b0b0f0f0000000021113333000000005055000055555555,0xffffffff00000000ffff0000ffff0000ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x5ea462420 0x62460000 records
  (include_str "../../../research/six-species-classification/four-gain/5ea462420-62460000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/5ea462420-62460000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/5ea462420-62460000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row5EA462420N62460000

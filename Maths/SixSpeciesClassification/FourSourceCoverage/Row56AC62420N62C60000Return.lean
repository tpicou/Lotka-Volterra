import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N62C60000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1020050000c0000,0xbbbbffff0000cfcf00000c0c008f0000000c00000b0b0f0f0000000033113333030303034055005055555555,0xffffffff00040000ffff0010ffff0033ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x106005000000000,0xbbffffff0000cfcf00000000008f0000000000000b0b0f0f0000000033113333030303034055005055555555,0xffffffff00000000ffff0010ffff0033ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x1120000000c0000,0xbbbbffff0000ffff00000c0c008f0000000c00000b0b0f0f0000000033113333030303034055000055555555,0xffffffff00040000ffff0000ffff0000ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xbbffffff0000ffff00000000008f0000000000000b0b0f0f0000000033113333030303034055000055555555,0xffffffff00000000ffff0000ffff0000ff10ffffff33fffff0f4f0f0ffffffffccceccccccccccccabaaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x56ac62420 0x62c60000 records
  (include_str "../../../research/six-species-classification/four-gain/56ac62420-62c60000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ac62420-62c60000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ac62420-62c60000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AC62420N62C60000

import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56AD20420N62C20000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1020050000c0000,0xbbbbffff0000cfcf0000cccc00cf000000cc0000090b000f0000000033113333333333334055005055555555,0xffffffff00040000ffff0010ffff0033ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩,
    ⟨0x106005000000000,0xbbffffff0000cfcf0000000000cf000000000000090b000f0000000033113333333333334055005055555555,0xffffffff00000000ffff0010ffff0033ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩,
    ⟨0x1120000000c0000,0xbbbbffff0000ffff0000cccc00cf000000cc0000090b000f0000000033113333333333334055000055555555,0xffffffff00040000ffff0000ffff0000ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩,
    ⟨0x116000000000000,0xbbffffff0000ffff0000000000cf000000000000090b000f0000000033113333333333334055000055555555,0xffffffff00000000ffff0000ffff0000ff10ffffff33fffff0f4f0f0f3ffffffccceccccccccccccabaaafafaaaaaaaa⟩ ]

condensed_return_refutation covered 0x56ad20420 0x62c20000 records
  (include_str "../../../research/six-species-classification/four-gain/56ad20420-62c20000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56ad20420-62c20000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56ad20420-62c20000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56AD20420N62C20000

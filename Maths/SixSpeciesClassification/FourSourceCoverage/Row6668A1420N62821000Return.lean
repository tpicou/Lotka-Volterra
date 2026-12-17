import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6668A1420N62821000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x1120000000c0000,0xbbbbffff0000ffff000000cc00bb00ff00000000080f0000000c000031313333003300334545000055555555,0xffffffff00440000ffff0000ffff0000ff44ff00fffffffff1f0fffff3f3ffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x116000000000000,0xbfbfffff0000ffff0000000000bb00ff00000000080f00000000000031313333003300334505000055555555,0xffffffff00000000ffff0000ffff0000ff44ff00fffffffff1f0fffff3f3ffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x120500000c0000,0xbbbbffff0000ccff000000cc00bb00ff00000000080f0000000c000031313333003300334545050055555555,0xffffffff00440000ffff0100ffff3333ff44ff00fffffffff1f0fffff3f3ffffccceccccccccccccaabaaaaaaaaaaaaa⟩,
    ⟨0x16050000000000,0xbfbfffff0000ccff0000000000bb00ff00000000080f00000000000031313333003300334505050055555555,0xffffffff00000000ffff0100ffff3333ff44ff00fffffffff1f0fffff3f3ffffccceccccccccccccaabaaaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x6668a1420 0x62821000 records
  (include_str "../../../research/six-species-classification/four-gain/6668a1420-62821000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6668a1420-62821000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6668a1420-62821000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6668A1420N62821000

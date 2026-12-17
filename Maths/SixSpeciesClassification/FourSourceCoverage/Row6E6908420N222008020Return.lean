import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row6E6908420N222008020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x110000a04040000,0xff33ffff0000cddd0000cccc00ef00aa00ff00ff0d0d00000c0c000030333333333333335511555500000000,0xffffffff00440000ffff0022ffff3333ff10ff00ff00ff00f0f2f0fff0f3f0ffcdccccccccccccccaaeeaaaaffffffff⟩,
    ⟨0x112000004040000,0xff33ffff0000ffff0000cccc00ef000000ff00ff0d0d00000c0c000030333333333333335511555500000000,0xffffffff00440000ffff0000ffff0000ff10ff00ff00ff00f0f2f0fff0f3f0ffcdccccccccccccccaaeeaaaaffffffff⟩,
    ⟨0x114000a00000000,0xffffffff0000cddd0000000000ef00aa00ff00ff0d0d00000000000030333333000000005511555500000000,0xffffffff00000000ffff0022ffff3333ff10ff00ff00ff00f0f2f0fff0f3f0ffcdccccccccccccccaaeeaaaaffffffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000ef000000ff00ff0d0d00000000000030333333000000005511555500000000,0xffffffff00000000ffff0000ffff0000ff10ff00ff00ff00f0f2f0fff0f3f0ffcdccccccccccccccaaeeaaaaffffffff⟩ ]

condensed_return_refutation covered 0x6e6908420 0x222008020 records
  (include_str "../../../research/six-species-classification/four-gain/6e6908420-222008020/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/6e6908420-222008020/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/6e6908420-222008020/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row6E6908420N222008020

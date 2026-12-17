import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row66A909620N26A008000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x100040a00003000,0xa302af0a00008f0a0000000000dd00dd00ff00ff0d000d000f000f0030333333333333335105110555055505,0xffffffff00001055ffff1011ffff3333ff00ff02ff00ff00f0fff2fff0fff0ffcfccccccccccccccaaaaaeaaaaaaaaaa⟩,
    ⟨0x100060000003000,0xa300af0000008f000000000000dd00ff00ff00ff0d000d000f000f0030333333333333335105110555055505,0xffffffff00001055ffff1011ffff3333ff00ff00ff00ff00f0fff2fff0fff0ffcfccccccccccccccaaaaaeaaaaaaaaaa⟩,
    ⟨0x100140a00000000,0xb302ff0a00008f0a0000000000dd00dd00ff00ff0d000d000f000f0030333333333333335105110555055505,0xffffffff00000000ffff1011ffff3333ff00ff02ff00ff00f0fff2fff0fff0ffcfccccccccccccccaaaaaeaaaaaaaaaa⟩,
    ⟨0x100160000000000,0xb300ff0000008f000000000000dd00ff00ff00ff0d000d000f000f0030333333333333335105110555055505,0xffffffff00000000ffff1011ffff3333ff00ff00ff00ff00f0fff2fff0fff0ffcfccccccccccccccaaaaaeaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x66a909620 0x26a008000 records
  (include_str "../../../research/six-species-classification/four-gain/66a909620-26a008000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/66a909620-26a008000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/66a909620-26a008000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row66A909620N26A008000

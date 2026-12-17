import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row566968520N166100000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x10004a00003000,0xa032a0fa000080fa0000000000d000d000f000f00d0d0d0d0f0f0f0f33033333333333334015101550555055,0xffffffff00001505ffff1101ffff3333ff0fff2fff0fff0ff0f0f0f2f0f0f0f0ccfcccccccccccccaaaaaaeaaaaaaaaa⟩,
    ⟨0x10006000003000,0xa030a0f0000080f00000000000d000d000f000f00d0d0f0f0f0f0f0f33033333333333334015101550555055,0xffffffff00001505ffff1101ffff3333ff0fff2fff0fff0ff0f0f0f0f0f0f0f0ccfcccccccccccccaaaaaaeaaaaaaaaa⟩,
    ⟨0x10104a00000000,0xb032f0fa000080fa0000000000d000d000f000f00d0d0d0d0f0f0f0f33033333333333334015101550555055,0xffffffff00000000ffff1101ffff3333ff0fff2fff0fff0ff0f0f0f2f0f0f0f0ccfcccccccccccccaaaaaaeaaaaaaaaa⟩,
    ⟨0x10106000000000,0xb030f0f0000080f00000000000d000d000f000f00d0d0f0f0f0f0f0f33033333333333334015101550555055,0xffffffff00000000ffff1101ffff3333ff0fff2fff0fff0ff0f0f0f0f0f0f0f0ccfcccccccccccccaaaaaaeaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x566968520 0x166100000 records
  (include_str "../../../research/six-species-classification/four-gain/566968520-166100000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/566968520-166100000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/566968520-166100000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row566968520N166100000

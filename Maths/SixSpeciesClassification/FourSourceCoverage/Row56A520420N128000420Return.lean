import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row56A520420N128000420

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x114020200000000,0xffffffff0000ff550000000000cf00ff00ff00ff0b0b0a0a0f0f0f0f33110000000000004055555500000000,0xffffffff00000000ffff0002ffff0033ff10ff00ff00ff00f0f4f0f5f0f0f0f0ccceffffccffffffabaaaaaaffffffff⟩,
    ⟨0x116000000000000,0xffffffff0000ffff0000000000cf00ff00ff00ff0b0b00000f0f0f0f33110000000000004055555500000000,0xffffffff00000000ffff0000ffff0000ff10ff00ff00ff00f0f4f0f5f0f0f0f0ccceffffccffffffabaaaaaaffffffff⟩,
    ⟨0x14020211000000,0xf0ffffff0000ff550000ff0000cf00ff00ff00ff0b0b0a0a0f0f0f0f33110000330000004055555500000000,0xffffffff01000000ffff0002ffff0033ff10ff00ff00ff00f0f4f0f5f0f0f0f0ccceffffccffffffabaaaaaaffffffff⟩,
    ⟨0x16000011000000,0xf0ffffff0000ffff0000ff0000cf00ff00ff00ff0b0b00000f0f0f0f33110000330000004055555500000000,0xffffffff01000000ffff0000ffff0000ff10ff00ff00ff00f0f4f0f5f0f0f0f0ccceffffccffffffabaaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x56a520420 0x128000420 records
  (include_str "../../../research/six-species-classification/four-gain/56a520420-128000420/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/56a520420-128000420/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/56a520420-128000420/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row56A520420N128000420

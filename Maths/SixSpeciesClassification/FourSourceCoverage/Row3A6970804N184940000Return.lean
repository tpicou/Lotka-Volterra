import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.FourSourceCoverage.Row3A6970804N184940000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List CondensedReturns.Record :=
  [ ⟨0x10102c00000000,0xf0f0fcfc0000f0b00000f0f000c000fc000000000f0b0f0b0f0f0f0f30103313303033335555055555555555,0xffffffff00000000ffff0f4fffff0f0fff13ff03fffffffff0f0f0f4f0f0f0f0ccccccecccccccccaaaafaaaaaaaaaaa⟩,
    ⟨0x10106000000000,0xf0f0f0f00000f0b00000f0f000c000f0000000000f0f0f0f0f0f0f0f30103313303033335555055555555555,0xffffffff00000000ffff0f4fffff0f0fff13ff03fffffffff0f0f0f0f0f0f0f0ccccccecccccccccaaaafaaaaaaaaaaa⟩,
    ⟨0x102c00500000,0xc0c0fcfc0000f0b00000f0f000c000fc000000000f0b0f0b0f0f0f0f30103313303033335555055555555555,0xffffffff00130003ffff0f4fffff0f0fff13ff03fffffffff0f0f0f4f0f0f0f0ccccccecccccccccaaaafaaaaaaaaaaa⟩,
    ⟨0x106000500000,0xc0c0f0f00000f0b00000f0f000c000f0000000000f0f0f0f0f0f0f0f30103313303033335555055555555555,0xffffffff00130003ffff0f4fffff0f0fff13ff03fffffffff0f0f0f0f0f0f0f0ccccccecccccccccaaaafaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x3a6970804 0x184940000 records
  (include_str "../../../research/six-species-classification/four-gain/3a6970804-184940000/cover.cnf")
  (include_str "../../../research/six-species-classification/four-gain/3a6970804-184940000/cover.lrat")
  (include_str "../../../research/six-species-classification/four-gain/3a6970804-184940000/cover.rules")

end Maths.SixSpeciesClassification.FourSourceCoverage.Row3A6970804N184940000

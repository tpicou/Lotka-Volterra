import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row7A6158808N584140000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100048000a000000,0xdcfccccc0000f3f30000ffff00b800c800aa00aa0d0f0f0f000f0f0f23033333333333335555055555550555,0xffffffff23033333ffff0c0cffff0000ff00ff00ff00ff00f0f0f0f0faf0f0f0dcccccccccccccccaaaaeaaaaaaaaaaa⟩,
    ⟨0x1200480000000000,0xdfffcccc0000f3f30000ffff00ba00c8000000000d0f0f0f00000f0f23033333333333335555055505550555,0xffffffff00000000ffff0c0cffff0000ff00ff00ff00ff00f2f0f0f0f0f0f0f0dcccccccccccccccaaaaeaaaaaaaaaaa⟩,
    ⟨0x230480000000000,0xdfffcccc0000f3f30000ffff00aa00c8000000000d0f0f0f00000f0f23033333333333335555055505550555,0xffffffff00000000ffff0c0cffff0000ff15ff05ff05ff05f2f0f0f0f0f0f0f0ccfcccccccccccccaaaaeaaaaaaaaaaa⟩,
    ⟨0x3048000a000000,0xdcfccccc0000f3f30000ffff00a800c800aa00aa0d0f0f0f050f0f0f23033333333333335555055555550555,0xffffffff23033333ffff0c0cffff0000ff15ff05ff05ff05f0f0f0f0faf0f0f0ccfcccccccccccccaaaaeaaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x7a6158808 0x584140000 records
  (include_str "../../../research/six-species-classification/condensed-returns/7a6158808-584140000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/7a6158808-584140000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/7a6158808-584140000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row7A6158808N584140000

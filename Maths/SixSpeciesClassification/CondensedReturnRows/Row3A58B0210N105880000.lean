import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3A58B0210N105880000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100a000048000000,0xf2fa00000000baaa0000fafa00d8000000cc00cc0d050f0f0f0f0f0f22320000333333335555555505055555,0xffffffff0c000c00ffff0000ffff0000ff23ff03ff33ff33f2faf0f0f0f0f0f0dcccccccccccccccaaaaaaaafafaaaaa⟩,
    ⟨0x1200000048000000,0xf2fa00000000ba0a0000fafa00da000000cc00cc0d000f000f0f0f0f22320000333333335555555505055555,0xffffffff0c000c00ffff0000ffff0000ff00ff00ff00ff00f2faf0f0f0f0f0f0dcccccccccccccccaaaaaaaafafaaaaa⟩,
    ⟨0x200300048000000,0xf2faf0f00000aa0a0000fafa00ca00f000cc00cc0d000f000f0f0f0f22320030333333335555555505055555,0xffffffff0c000c00ffff5555ffff0505ff00ff00ff00ff00f2faf0f0f0f0f0f0ccccfcccccccccccaaaaaaaafafaaaaa⟩,
    ⟨0xa300048000000,0xf2faf0f00000aaaa0000fafa00c800f000cc00cc0d050f0f0f0f0f0f22320030333333335555555505055555,0xffffffff0c000c00ffff5555ffff0505ff23ff03ff33ff33f2faf0f0f0f0f0f0ccccfcccccccccccaaaaaaaafafaaaaa⟩ ]

condensed_return_refutation covered 0x3a58b0210 0x105880000 records
  (include_str "../../../research/six-species-classification/condensed-returns/3a58b0210-105880000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3a58b0210-105880000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3a58b0210-105880000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3A58B0210N105880000

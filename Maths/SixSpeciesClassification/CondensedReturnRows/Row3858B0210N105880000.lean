import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row3858B0210N105880000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x100a000048000000,0xf3fff3ff0000baaa0000fafa00dc00fc00cc00cc0d050f0f0f0f0f0f23330333333333335555555505055555,0xffffffff0c000c00ffff0000ffff0000ff23ff03ff33ff33f2faf0f0f0f0f0f0dcccccccccccccccaaaaaaaafafaaaaa⟩,
    ⟨0x1200000048000000,0xf3fff3ff0000ba0a0000fafa00df00ff00cc00cc0d000f000f0f0f0f23330333333333335555555505055555,0xffffffff0c000c00ffff0000ffff0000ff00ff00ff00ff00f2faf0f0f0f0f0f0dcccccccccccccccaaaaaaaafafaaaaa⟩,
    ⟨0x200300048000000,0xf3fff3ff0000aa0a0000fafa00df00ff00cc00cc0d000f000f0f0f0f23330333333333335555555505055555,0xffffffff0c000c00ffff5555ffff0505ff00ff00ff00ff00f2faf0f0f0f0f0f0ccccfcccccccccccaaaaaaaafafaaaaa⟩,
    ⟨0xa300048000000,0xf3fff3ff0000aaaa0000fafa00dc00fc00cc00cc0d050f0f0f0f0f0f23330333333333335555555505055555,0xffffffff0c000c00ffff5555ffff0505ff23ff03ff33ff33f2faf0f0f0f0f0f0ccccfcccccccccccaaaaaaaafafaaaaa⟩ ]

condensed_return_refutation covered 0x3858b0210 0x105880000 records
  (include_str "../../../research/six-species-classification/condensed-returns/3858b0210-105880000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/3858b0210-105880000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/3858b0210-105880000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row3858B0210N105880000

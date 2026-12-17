import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row724192258N400092000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x110800000080c000,0x9ddd000000009ddd00009ddd00dd0000004c00cc0d0000000c080c0030333333333333334044444444444444,0xffffffff4000ffffffff0000ffff4000ff00ff33ffb3ff33f0fff3fff0f0f3ffcdccccccccccccccbfbbbbbbbbbbbbbb⟩,
    ⟨0x1108000040800000,0x9ddd00000000dddd0000dddd00dd0000004c00cc0d0000000c08000030333333333333334044444444444444,0xffffffff4000ffffffff0000ffff0000ff00ff33ffb3ff33f0fff3fff0f0f3ffcdccccccccccccccbfbbbbbbbbbbbbbb⟩,
    ⟨0x40800000080c000,0x9ddd000000009ddd00009ddd00cc0000004c00cc0c0000000c080c0033333333333333334044444444444444,0xffffffff4000ffffffff0000ffff4000ff00ff33ffb3ff33f0fff3fff0f0f3ffccccccccccccccccbfbbbbbbbbbbbbbb⟩,
    ⟨0x408000040800000,0x9ddd00000000dddd0000dddd00cc0000004c00cc0c0000000c08000033333333333333334044444444444444,0xffffffff4000ffffffff0000ffff0000ff00ff33ffb3ff33f0fff3fff0f0f3ffccccccccccccccccbfbbbbbbbbbbbbbb⟩ ]

condensed_return_refutation covered 0x724192258 0x400092000 records
  (include_str "../../../research/six-species-classification/condensed-returns/724192258-400092000/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/724192258-400092000/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/724192258-400092000/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row724192258N400092000

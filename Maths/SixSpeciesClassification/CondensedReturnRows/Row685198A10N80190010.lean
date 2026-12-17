import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns.Row685198A10N80190010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def records : List Record :=
  [ ⟨0x48000038000000,0x8ccccccc0000cccc0000ff0f00c0000000fc000c0c0c0000070f000023333333233333334404000055050000,0xffffffff73333333ffff0000ffff0000ff0fff0fff03ff03f0f0f0f0f8f0fcf0ccccccccdcccccccaafaffffaafaffff⟩,
    ⟨0x48000048000000,0x8ccccccc0000cccc0000cf0f00c0000000cc000c0c0c0000070f000033333333333333334404000045050000,0xffffffff73333333ffff0000ffff0000ff0fff0fff03ff03f0f0f0f0f8f0fcf0ccccccccccccccccaafaffffaafaffff⟩,
    ⟨0x8404038000000,0x8ccccccc0000cc0c0000ff0f00c000c000fc00fc0c0c0f0f070f030f23333333233333334404000055050000,0xffffffff73333333ffff0050ffff0050ff0fff0fff03ff03f0f0f0f0f8f0fcf0ccccccccdcccccccaafaffffaafaffff⟩,
    ⟨0x8404048000000,0x8ccccccc0000cc0c0000cf0f00c000c000cc00cc0c0c0f0f070f030f33333333333333334404000045050000,0xffffffff73333333ffff0050ffff0050ff0fff0fff03ff03f0f0f0f0f8f0fcf0ccccccccccccccccaafaffffaafaffff⟩ ]

condensed_return_refutation covered 0x685198a10 0x80190010 records
  (include_str "../../../research/six-species-classification/condensed-returns/685198a10-80190010/cover.cnf")
  (include_str "../../../research/six-species-classification/condensed-returns/685198a10-80190010/cover.lrat")
  (include_str "../../../research/six-species-classification/condensed-returns/685198a10-80190010/cover.rules")

end Maths.SixSpeciesClassification.CondensedReturns.Row685198A10N80190010

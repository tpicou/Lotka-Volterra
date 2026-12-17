import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point871Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x10080a0040400000,0xff3fffff00009dcc0000cccc00f200ff00ff00ff0d0c00000c0c000022022333333333335515555500000000,0xffffffff00400000ffff0202ffff0333ff0cff00ff00ff00f0f2fafaf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x100a000040400000,0xff3fffff0000ffff0000cccc00f000ff00ff00ff0d0d00000c0c000020123333303333335515555500000000,0xffffffff00400000ffff0000ffff0000ff0fff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x10480a0000000000,0xffffffff0000ddcc0000000000f200ff00ff00ff0d0c00000000000022123333000000005515555500000000,0xffffffff00000000ffff0202ffff0333ff0cff00ff00ff00f0f2fafaf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x1208000040400000,0xff0fffff0000bfcc0000cccc00f200ff00ff00ff0d0c00000c0c000022022333303333335505555500000000,0xffffffff00400000ffff0000ffff0000ff0cff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x1248000000000000,0xffffffff0000ffcc0000000000f200ff00ff00ff0d0c00000000000022123333000000005505555500000000,0xffffffff00000000ffff0000ffff0000ff0cff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x208120010400000,0xff3fffff0000efcc0000ffcc00f200ff00ff00ff0f0c05000f0c000032023333003333335505555500000000,0xffffffff00400000ffff1030ffff0033ff0cff00ff00ff00f0f0fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x8120010400000,0xff3fffff0000efcc0000ffcc00f000ff00ff00ff0f0c05000f0c000030023333003333335505555500000000,0xffffffff00400000ffff1030ffff0033ff0cff00ff00ff00f0f0fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x8180010400000,0xff3fffff0000efcc0000ffcc00f000ff00ff00ff0f0c05000f0c000030023333003333335505555500000000,0xffffffff00400000ffff1030ffff0033ff0cff00ff00ff00f0f0fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x81a0010400000,0xff3fffff0000efcc0000ffcc00f000ff00ff00ff0f0c05000f0c000030023333003333335505555500000000,0xffffffff00400000ffff1030ffff0033ff0cff00ff00ff00f0f0fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x8580010400000,0xff3fffff0000efcc0000ffcc00f000ff00ff00ff0f0c05000f0c000030023333003333335505555500000000,0xffffffff00400000ffff1030ffff0033ff0cff00ff00ff00f0f0fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x5ceca8420 0xa028020 records
  (include_str "../../../research/six-species-classification/extensions23/5ceca8420-a028020/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/5ceca8420-a028020/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/5ceca8420-a028020/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point871Rows

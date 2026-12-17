import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point869Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x1208000040400000,0xff0fffff0000bfcc0000ffcc00f300ff00ff00ff0d0c00000c0c000023032333333333335505555500000000,0xffffffff00400000ffff0000ffff0000ff0cff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x1248000000000000,0xffffffff0000ffcc0000330000f300ff00ff00ff0d0c00000000000023333333000000005505555500000000,0xffffffff00000000ffff0000ffff0000ff0cff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
    ⟨0x208120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x8120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x8180010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x81a0010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
    ⟨0x8580010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x1ceca8420 0xa028020 records
  (include_str "../../../research/six-species-classification/joint60/1ceca8420-a028020/cover.cnf")
  (include_str "../../../research/six-species-classification/joint60/1ceca8420-a028020/cover.lrat")
  (include_str "../../../research/six-species-classification/joint60/1ceca8420-a028020/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point869Rows

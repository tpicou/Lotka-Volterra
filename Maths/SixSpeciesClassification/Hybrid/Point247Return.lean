import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point247Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x208120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
    ⟨0x8120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
    ⟨0x8180010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
    ⟨0x81a0010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩,
    ⟨0x8580010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccffccccccaaeaaaaaffffffff⟩ ]

condensed_return_refutation covered 0x1cec28420 0xa028020 records
  (include_str "../../../research/six-species-classification/extensions23/1cec28420-a028020/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/1cec28420-a028020/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/1cec28420-a028020/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point247Rows

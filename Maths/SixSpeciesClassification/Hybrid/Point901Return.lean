import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point901Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x1100006004400000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccaaaeaaeeaaaaaaaa⟩,
    ⟨0x1100006008400000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccabaeaaeeaaaaaaaa⟩,
    ⟨0x1100006008c00000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccabaeaaeeaaaaaaaa⟩,
    ⟨0x110000600c400000,0xffae00ee0000dfdf0000ffff00df000000ff00000f0e000e000c000030303333333333335050111155555555,0xffffffff00501111ffff0020ffff0000ff20ffffff00fffff0f0f1f1fff0ffffcdccccccccccccccabaeaaeeaaaaaaaa⟩ ]

condensed_return_refutation covered 0x1ecd12c20 0xc0412000 records
  (include_str "../../../research/six-species-classification/extensions23/1ecd12c20-c0412000/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/1ecd12c20-c0412000/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/1ecd12c20-c0412000/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point901Rows

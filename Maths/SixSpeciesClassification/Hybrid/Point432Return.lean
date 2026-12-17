import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point432Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x44102014000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaabbaaaaaaaaaa⟩,
    ⟨0x44102018000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaebbaaaaaaaaaa⟩,
    ⟨0x4410201c000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaebbaaaaaaaaaa⟩,
    ⟨0x44102038000000,0xefee33220000ff5f0000ffff00f300ff00ff00ff0f0e03020300000033130000333300005051005555555555,0xffffffff10110055ffff0020ffff0000ff04ff00ff00ff00f0f0f0f5fcfcffffccecffffccccffffafaebbaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x346c18c20 0x240018400 records
  (include_str "../../../research/six-species-classification/extensions23/346c18c20-240018400/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/346c18c20-240018400/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/346c18c20-240018400/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point432Rows

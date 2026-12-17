import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point1810Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x50040814000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaaaaaeaaaaaaaaaa⟩,
    ⟨0x50040824000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaabaaeaaaaaaaaaa⟩,
    ⟨0x5004082c000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaabaaeaaaaaaaaaa⟩,
    ⟨0x50040834000000,0xfbfa0f0a0000ff770000ffff00cc00ff00ff00ff0f0700000f0f000033320302030000004444005555555555,0xffffffff04040055ffff0008ffff0000ff10ff00ff00ff00f0f8fffff0f0ffffccccccddfcfcffffaabaaeaaaaaaaaaa⟩ ]

condensed_return_refutation covered 0x2e6c72620 0x240010600 records
  (include_str "../../../research/six-species-classification/extensions23/2e6c72620-240010600/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/2e6c72620-240010600/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/2e6c72620-240010600/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point1810Rows

import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point826Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x48104012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x8104012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x8108012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x810c012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x8308012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f050f0f0f0f0f0f31333333000000005555555505055555,0xffffffff02000000ffff1505ffff0505ff04ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩ ]

condensed_return_refutation covered 0x2cd930a10 0x5900800 records
  (include_str "../../../research/six-species-classification/extensions23/2cd930a10-5900800/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/2cd930a10-5900800/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/2cd930a10-5900800/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point826Rows

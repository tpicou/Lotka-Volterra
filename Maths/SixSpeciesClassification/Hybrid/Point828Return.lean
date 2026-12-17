import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point828Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x100800c022000000,0xf5ffffff00009aba0000aaaa00ba0000002200000f040f0f0f0f0f0f31333333000000004044555515555555,0xffffffff02000000ffff0044ffff0555ff04ffccff55fffff0faf0f0f0f0f0f0ceccccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x100c000022000000,0xf5ffffff0000ffff0000aaaa00bb0000002200000f000f0f0f0f0f0f31333333000000004104555515055555,0xffffffff02000000ffff0000ffff0000ff44ff0cff55fffff0fff0f0f0f0f0f0ceccccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1048000022000000,0xf0ffffff0000dafa0000aaaa00ba0000002200000f040f0f0f0f0f0f30333333000000004044555515055555,0xffffffff02000000ffff0000ffff0000ff44ff0cff55fffff0faf0f0f0f0f0f0ceccccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x120800c000000000,0xffffffff0000baba0000000000ba0000000000000f040f0f0f0f0f0f31333333000000004144555500000000,0xffffffff00000000ffff0044ffff0555ff04ffccff55fffff0faf0f0f0f0f0f0ceccccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1248000000000000,0xffffffff0000fafa0000000000ba0000000000000f040f0f0f0f0f0f30333333000000004144555500000000,0xffffffff00000000ffff0000ffff0000ff44ff0cff55fffff0faf0f0f0f0f0f0ceccccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x48104012000000,0xf5ffffff0000eafa0000fafa00fa0030003200000f040f0f0f0f0f0f30333333000000005044555505055555,0xffffffff02000000ffff1500ffff0505ff00ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x8104012000000,0xf5ffffff0000eafa0000fafa00ba0030003200000f000f0f0f0f0f0f30333333000000005004555505055555,0xffffffff02000000ffff1500ffff0505ff00ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x8108012000000,0xf5ffffff0000eafa0000fafa00ba0030003200000f000f0f0f0f0f0f30333333000000005004555505055555,0xffffffff02000000ffff1500ffff0505ff00ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x810c012000000,0xf5ffffff0000eafa0000fafa00ba0030003200000f000f0f0f0f0f0f30333333000000005004555505055555,0xffffffff02000000ffff1500ffff0505ff00ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩,
    ⟨0x8308012000000,0xf5ffffff0000eafa0000fafa00ba0030003200000f000f0f0f0f0f0f30333333000000005004555505055555,0xffffffff02000000ffff1500ffff0505ff00ffccff05fffff0faf0f0f0f0f0f0ceccccccffffffffaaaaaaaafafaaaaa⟩ ]

condensed_return_refutation covered 0x6cd930a10 0x5900800 records
  (include_str "../../../research/six-species-classification/extensions23/6cd930a10-5900800/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/6cd930a10-5900800/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/6cd930a10-5900800/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point828Rows

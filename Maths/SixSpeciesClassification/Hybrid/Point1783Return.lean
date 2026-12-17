import Maths.SixSpeciesClassification.CondensedReturnRules
import Lean.Util.CollectAxioms

namespace Maths.SixSpeciesClassification.Hybrid.Point1783Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def records : List CondensedReturns.Record :=
  [ ⟨0x10080c0020200000,0xff5fffff00009baa0000aaaa00f400ff00ff00ff0b0a00000202000033133333000000004404455515555555,0xffffffff00200000ffff0404ffff0555ff0aff00ff00ff00f0f4fcfcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x100c000020200000,0xff5fffff0000ffff0000aaaa00f000ff00ff00ff0b0b00000202000033133333000000004014555510555555,0xffffffff00200000ffff0000ffff0000ff0fff00ff00ff00f4f4f0fcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x10280c0000000000,0xffffffff0000bbaa0000000000f400ff00ff00ff0b0a00000000000033133333000000004414555500000000,0xffffffff00000000ffff0404ffff0555ff0aff00ff00ff00f0f4fcfcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1408000020200000,0xff0fffff0000dfaa0000aaaa00f400ff00ff00ff0b0a00000202000033033333000000004404455510555555,0xffffffff00200000ffff0000ffff0000ff0aff00ff00ff00f4f4f0fcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x1428000000000000,0xffffffff0000ffaa0000000000f400ff00ff00ff0b0a00000000000033033333000000004414555500000000,0xffffffff00000000ffff0000ffff0000ff0aff00ff00ff00f4f4f0fcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
    ⟨0x408140010200000,0xff5fffff0000efaa0000ffaa00f400ff00ff00ff0f0a03000302000033033333000000005404555500555555,0xffffffff00200000ffff1050ffff0055ff0aff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
    ⟨0x8140010200000,0xff5fffff0000efaa0000ffaa00f000ff00ff00ff0b0a03000302000033033333000000005004555500555555,0xffffffff00200000ffff1050ffff0055ff0aff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
    ⟨0x8180010200000,0xff5fffff0000efaa0000ffaa00f000ff00ff00ff0b0a03000302000033033333000000005004555500555555,0xffffffff00200000ffff1050ffff0055ff0aff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
    ⟨0x81c0010200000,0xff5fffff0000efaa0000ffaa00f000ff00ff00ff0b0a03000302000033033333000000005004555500555555,0xffffffff00200000ffff1050ffff0055ff0aff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
    ⟨0x8380010200000,0xff5fffff0000efaa0000ffaa00f000ff00ff00ff0b0a03000302000033033333000000005004555500555555,0xffffffff00200000ffff1050ffff0055ff0aff00ff00ff00f0f0fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩ ]

condensed_return_refutation covered 0x5cdc68910 0x9028800 records
  (include_str "../../../research/six-species-classification/extensions23/5cdc68910-9028800/cover.cnf")
  (include_str "../../../research/six-species-classification/extensions23/5cdc68910-9028800/cover.lrat")
  (include_str "../../../research/six-species-classification/extensions23/5cdc68910-9028800/cover.rules")

open Lean Elab Command in
run_cmd do
  let decl := ``covered
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Point1783Rows

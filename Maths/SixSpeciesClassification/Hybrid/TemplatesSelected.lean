import Maths.SixSpeciesClassification.Hybrid.TemplateAssembly
import Maths.SixSpeciesClassification.Hybrid.Template30
import Maths.SixSpeciesClassification.Hybrid.Template14
import Maths.SixSpeciesClassification.Hybrid.Template626
import Maths.SixSpeciesClassification.Hybrid.Template52
import Maths.SixSpeciesClassification.Hybrid.Template1
import Maths.SixSpeciesClassification.Hybrid.Template82
import Maths.SixSpeciesClassification.Hybrid.Template86
import Maths.SixSpeciesClassification.Hybrid.Template64
import Maths.SixSpeciesClassification.Hybrid.Template90
import Maths.SixSpeciesClassification.Hybrid.Template617
import Maths.SixSpeciesClassification.Hybrid.Template716
import Maths.SixSpeciesClassification.Hybrid.Template92
import Maths.SixSpeciesClassification.Hybrid.Template699
import Maths.SixSpeciesClassification.Hybrid.Template120
import Maths.SixSpeciesClassification.Hybrid.Template131
import Maths.SixSpeciesClassification.Hybrid.Template649
import Maths.SixSpeciesClassification.Hybrid.Template135
import Maths.SixSpeciesClassification.Hybrid.Template695
import Maths.SixSpeciesClassification.Hybrid.Template552
import Maths.SixSpeciesClassification.Hybrid.Template126
import Maths.SixSpeciesClassification.Hybrid.Template648
import Maths.SixSpeciesClassification.Hybrid.Template729
import Maths.SixSpeciesClassification.Hybrid.Template192
import Maths.SixSpeciesClassification.Hybrid.Template202
import Maths.SixSpeciesClassification.Hybrid.Template244
import Maths.SixSpeciesClassification.Hybrid.Template708
import Maths.SixSpeciesClassification.Hybrid.Template229
import Maths.SixSpeciesClassification.Hybrid.Template681
import Maths.SixSpeciesClassification.Hybrid.Template220
import Maths.SixSpeciesClassification.Hybrid.Template31
import Maths.SixSpeciesClassification.Hybrid.Template158
import Maths.SixSpeciesClassification.Hybrid.Template381
import Maths.SixSpeciesClassification.Hybrid.Template676
import Maths.SixSpeciesClassification.Hybrid.Template240
import Maths.SixSpeciesClassification.Hybrid.Template602
import Maths.SixSpeciesClassification.Hybrid.Template754
import Maths.SixSpeciesClassification.Hybrid.Template249
import Maths.SixSpeciesClassification.Hybrid.Template511

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Assembly

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem selected_templates : Checked fiveIndices :=
  add (j := 5) Template30.cycles Template30.weak_refuted (by decide +kernel) <|
  add (j := 12) Template14.cycles Template14.weak_refuted (by decide +kernel) <|
  add (j := 24) Template626.cycles Template626.weak_refuted (by decide +kernel) <|
  add (j := 28) Template52.cycles Template52.weak_refuted (by decide +kernel) <|
  add (j := 32) Template1.cycles Template1.weak_refuted (by decide +kernel) <|
  add (j := 57) Template82.cycles Template82.weak_refuted (by decide +kernel) <|
  add (j := 66) Template86.cycles Template86.weak_refuted (by decide +kernel) <|
  add (j := 72) Template64.cycles Template64.weak_refuted (by decide +kernel) <|
  add (j := 83) Template90.cycles Template90.weak_refuted (by decide +kernel) <|
  add (j := 86) Template617.cycles Template617.weak_refuted (by decide +kernel) <|
  add (j := 88) Template716.cycles Template716.weak_refuted (by decide +kernel) <|
  add (j := 89) Template92.cycles Template92.weak_refuted (by decide +kernel) <|
  add (j := 95) Template699.cycles Template699.weak_refuted (by decide +kernel) <|
  add (j := 118) Template120.cycles Template120.weak_refuted (by decide +kernel) <|
  add (j := 127) Template131.cycles Template131.weak_refuted (by decide +kernel) <|
  add (j := 128) Template649.cycles Template649.weak_refuted (by decide +kernel) <|
  add (j := 131) Template135.cycles Template135.weak_refuted (by decide +kernel) <|
  add (j := 198) Template695.cycles Template695.weak_refuted (by decide +kernel) <|
  add (j := 204) Template552.cycles Template552.weak_refuted (by decide +kernel) <|
  add (j := 207) Template126.cycles Template126.weak_refuted (by decide +kernel) <|
  add (j := 209) Template648.cycles Template648.weak_refuted (by decide +kernel) <|
  add (j := 213) Template729.cycles Template729.weak_refuted (by decide +kernel) <|
  add (j := 216) Template192.cycles Template192.weak_refuted (by decide +kernel) <|
  add (j := 217) Template202.cycles Template202.weak_refuted (by decide +kernel) <|
  add (j := 218) Template244.cycles Template244.weak_refuted (by decide +kernel) <|
  add (j := 224) Template708.cycles Template708.weak_refuted (by decide +kernel) <|
  add (j := 225) Template229.cycles Template229.weak_refuted (by decide +kernel) <|
  add (j := 271) Template681.cycles Template681.weak_refuted (by decide +kernel) <|
  add (j := 273) Template220.cycles Template220.weak_refuted (by decide +kernel) <|
  add (j := 305) Template31.cycles Template31.weak_refuted (by decide +kernel) <|
  add (j := 308) Template158.cycles Template158.weak_refuted (by decide +kernel) <|
  add (j := 322) Template381.cycles Template381.weak_refuted (by decide +kernel) <|
  add (j := 338) Template676.cycles Template676.weak_refuted (by decide +kernel) <|
  add (j := 342) Template240.cycles Template240.weak_refuted (by decide +kernel) <|
  add (j := 374) Template602.cycles Template602.weak_refuted (by decide +kernel) <|
  add (j := 386) Template754.cycles Template754.weak_refuted (by decide +kernel) <|
  add (j := 394) Template249.cycles Template249.weak_refuted (by decide +kernel) <|
  add (j := 397) Template511.cycles Template511.weak_refuted (by decide +kernel) <|
  empty

theorem reducible : ReducibleSuffices :=
  reducible_of_selected selected_templates

open Lean Elab Command in
run_cmd do
  for decl in #[``selected_templates, ``reducible] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Assembly

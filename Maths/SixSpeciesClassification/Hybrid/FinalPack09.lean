import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 83 (template 537). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template537
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c249af60 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c249af60 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c249af60-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c249af60-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c249af60-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c249af60 0xf20)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template537

/-! All signed subpatterns of invasion-cover.tsv line 169 (template 216). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template216
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1a193a83c 0x38810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1a193a83c 0x38810
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a193a83c-38810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a193a83c-38810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a193a83c-38810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1a193a83c 0x38810)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template216

/-! All signed subpatterns of invasion-cover.tsv line 74 (template 121). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template121
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6a0138f6c 0x400038c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6a0138f6c 0x400038c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a0138f6c-400038c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a0138f6c-400038c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a0138f6c-400038c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6a0138f6c 0x400038c20)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template121

/-! All signed subpatterns of invasion-cover.tsv line 205 (template 252). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template252
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3684a8e2c 0x420e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3684a8e2c 0x420e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/3684a8e2c-420e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3684a8e2c-420e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3684a8e2c-420e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3684a8e2c 0x420e20)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template252

/-! All signed subpatterns of invasion-cover.tsv line 206 (template 253). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template253
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x548cb8e14 0xc20e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x548cb8e14 0xc20e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/548cb8e14-c20e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/548cb8e14-c20e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/548cb8e14-c20e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x548cb8e14 0xc20e00)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template253

/-! All signed subpatterns of invasion-cover.tsv line 259 (template 306). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template306
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x14a8b9d20 0x38420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x14a8b9d20 0x38420
  (include_str "../../../research/six-species-classification/optional-weak/final65/14a8b9d20-38420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/14a8b9d20-38420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/14a8b9d20-38420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x14a8b9d20 0x38420)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template306

/-! All signed subpatterns of invasion-ratios.tsv line 77 (template 533). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template533
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6018a2f70 0x800b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6018a2f70 0x800b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6018a2f70-800b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6018a2f70-800b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6018a2f70-800b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6018a2f70 0x800b30)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_relabel sub cycles weak_refuted B σ signs

open Lean Elab Command in
run_cmd do
  for decl in #[``cycles, ``weak_refuted, ``permanent_for_template] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Template533

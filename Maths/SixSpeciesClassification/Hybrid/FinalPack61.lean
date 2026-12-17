import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 25 (template 72). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template72
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d41f7e 0xc0003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d41f7e 0xc0003e
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d41f7e-c0003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d41f7e-c0003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d41f7e-c0003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d41f7e 0xc0003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template72

/-! All signed subpatterns of invasion-cover.tsv line 86 (template 133). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template133
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x626c70d38 0x20830c28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x626c70d38 0x20830c28
  (include_str "../../../research/six-species-classification/optional-weak/final65/626c70d38-20830c28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626c70d38-20830c28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626c70d38-20830c28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x626c70d38 0x20830c28)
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

end Maths.SixSpeciesClassification.Hybrid.Template133

/-! All signed subpatterns of invasion-hybrid.tsv line 19 (template 17). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template17
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6244b123e 0x2003023c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6244b123e 0x2003023c
  (include_str "../../../research/six-species-classification/optional-weak/final65/6244b123e-2003023c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6244b123e-2003023c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6244b123e-2003023c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6244b123e 0x2003023c)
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

end Maths.SixSpeciesClassification.Hybrid.Template17

/-! All signed subpatterns of invasion-cover.tsv line 242 (template 289). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template289
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4268b0b64 0x20030a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4268b0b64 0x20030a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4268b0b64-20030a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4268b0b64-20030a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4268b0b64-20030a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4268b0b64 0x20030a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template289

/-! All signed subpatterns of invasion-cover.tsv line 168 (template 215). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template215
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a113a83c 0x38810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a113a83c 0x38810
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a113a83c-38810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a113a83c-38810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a113a83c-38810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a113a83c 0x38810)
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

end Maths.SixSpeciesClassification.Hybrid.Template215

/-! All signed subpatterns of invasion-cover.tsv line 355 (template 402). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template402
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x262528d38 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x262528d38 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/262528d38-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/262528d38-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/262528d38-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x262528d38 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template402

/-! All signed subpatterns of invasion-ratios.tsv line 187 (template 616). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template616
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48fc29908 0xc20800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48fc29908 0xc20800
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc29908-c20800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc29908-c20800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc29908-c20800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48fc29908 0xc20800)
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

end Maths.SixSpeciesClassification.Hybrid.Template616

/-! All signed subpatterns of invasion-cover.tsv line 296 (template 343). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template343
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6250b0a3a 0x24000a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6250b0a3a 0x24000a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6250b0a3a-24000a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6250b0a3a-24000a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6250b0a3a-24000a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6250b0a3a 0x24000a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template343

/-! All signed subpatterns of invasion-cover.tsv line 263 (template 310). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template310
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2219f2a14 0x830a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2219f2a14 0x830a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/2219f2a14-830a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2219f2a14-830a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2219f2a14-830a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2219f2a14 0x830a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template310

import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 22 (template 20). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template20
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x508cb1e3c 0xc20e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x508cb1e3c 0xc20e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/508cb1e3c-c20e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/508cb1e3c-c20e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/508cb1e3c-c20e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x508cb1e3c 0xc20e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template20

/-! All signed subpatterns of invasion-ratios.tsv line 19 (template 487). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template487
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x202941f7e 0x80043e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x202941f7e 0x80043e
  (include_str "../../../research/six-species-classification/optional-weak/final65/202941f7e-80043e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202941f7e-80043e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202941f7e-80043e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x202941f7e 0x80043e)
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

end Maths.SixSpeciesClassification.Hybrid.Template487

/-! All signed subpatterns of invasion-cover.tsv line 130 (template 177). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template177
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54293bc30 0x28c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54293bc30 0x28c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/54293bc30-28c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54293bc30-28c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54293bc30-28c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54293bc30 0x28c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template177

/-! All signed subpatterns of invasion-cover.tsv line 247 (template 294). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template294
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x52ac20c74 0x28020c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x52ac20c74 0x28020c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/52ac20c74-28020c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/52ac20c74-28020c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/52ac20c74-28020c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x52ac20c74 0x28020c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template294

/-! All signed subpatterns of invasion-cover.tsv line 290 (template 337). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template337
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x626870e28 0x24800c28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x626870e28 0x24800c28
  (include_str "../../../research/six-species-classification/optional-weak/final65/626870e28-24800c28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626870e28-24800c28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/626870e28-24800c28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x626870e28 0x24800c28)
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

end Maths.SixSpeciesClassification.Hybrid.Template337

/-! All signed subpatterns of invasion-ratios.tsv line 310 (template 674). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template674
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a9420936 0x28020830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a9420936 0x28020830
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a9420936-28020830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a9420936-28020830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a9420936-28020830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a9420936 0x28020830)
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

end Maths.SixSpeciesClassification.Hybrid.Template674

/-! All signed subpatterns of invasion-ratios.tsv line 34 (template 498). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template498
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22298347c 0x80043c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22298347c 0x80043c
  (include_str "../../../research/six-species-classification/optional-weak/final65/22298347c-80043c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22298347c-80043c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22298347c-80043c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22298347c 0x80043c)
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

end Maths.SixSpeciesClassification.Hybrid.Template498

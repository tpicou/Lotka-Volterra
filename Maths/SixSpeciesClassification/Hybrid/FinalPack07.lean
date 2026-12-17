import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 87 (template 541). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template541
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4c2cbaf60 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4c2cbaf60 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4c2cbaf60-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4c2cbaf60-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4c2cbaf60-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4c2cbaf60 0xf20)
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

end Maths.SixSpeciesClassification.Hybrid.Template541

/-! All signed subpatterns of invasion-cover.tsv line 90 (template 137). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template137
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42d0b0b3e 0x20030a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42d0b0b3e 0x20030a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d0b0b3e-20030a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d0b0b3e-20030a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42d0b0b3e-20030a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42d0b0b3e 0x20030a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template137

/-! All signed subpatterns of invasion-cover.tsv line 128 (template 175). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template175
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42910bf32 0x20008f30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42910bf32 0x20008f30
  (include_str "../../../research/six-species-classification/optional-weak/final65/42910bf32-20008f30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42910bf32-20008f30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42910bf32-20008f30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42910bf32 0x20008f30)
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

end Maths.SixSpeciesClassification.Hybrid.Template175

/-! All signed subpatterns of invasion-cover.tsv line 354 (template 401). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template401
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x662528d18 0x20028c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x662528d18 0x20028c00
  (include_str "../../../research/six-species-classification/optional-weak/final65/662528d18-20028c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/662528d18-20028c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/662528d18-20028c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x662528d18 0x20028c00)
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

end Maths.SixSpeciesClassification.Hybrid.Template401

/-! All signed subpatterns of invasion-cover.tsv line 271 (template 318). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template318
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50e86843a 0x820438) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50e86843a 0x820438
  (include_str "../../../research/six-species-classification/optional-weak/final65/50e86843a-820438-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50e86843a-820438-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50e86843a-820438-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50e86843a 0x820438)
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

end Maths.SixSpeciesClassification.Hybrid.Template318

/-! All signed subpatterns of invasion-ratios.tsv line 102 (template 556). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template556
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x268582f60 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x268582f60 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/268582f60-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268582f60-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268582f60-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x268582f60 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template556

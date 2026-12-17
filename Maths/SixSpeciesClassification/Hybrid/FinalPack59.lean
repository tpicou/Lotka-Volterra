import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 210 (template 632). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template632
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2864b993c 0x3883c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2864b993c 0x3883c
  (include_str "../../../research/six-species-classification/optional-weak/final65/2864b993c-3883c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2864b993c-3883c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2864b993c-3883c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2864b993c 0x3883c)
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

end Maths.SixSpeciesClassification.Hybrid.Template632

/-! All signed subpatterns of invasion-ratios.tsv line 31 (template 496). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template496
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1240b1f7e 0x3023e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1240b1f7e 0x3023e
  (include_str "../../../research/six-species-classification/optional-weak/final65/1240b1f7e-3023e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1240b1f7e-3023e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1240b1f7e-3023e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1240b1f7e 0x3023e)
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

end Maths.SixSpeciesClassification.Hybrid.Template496

/-! All signed subpatterns of invasion-ratios.tsv line 416 (template 735). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template735
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44cd88e3c 0xd00e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44cd88e3c 0xd00e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cd88e3c-d00e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cd88e3c-d00e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cd88e3c-d00e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44cd88e3c 0xd00e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template735

/-! All signed subpatterns of invasion-cover.tsv line 149 (template 196). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template196
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42ac62b38 0x20c00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42ac62b38 0x20c00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/42ac62b38-20c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42ac62b38-20c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42ac62b38-20c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42ac62b38 0x20c00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template196

/-! All signed subpatterns of invasion-ratios.tsv line 71 (template 528). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template528
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x38109ae74 0xa34) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x38109ae74 0xa34
  (include_str "../../../research/six-species-classification/optional-weak/final65/38109ae74-a34-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/38109ae74-a34-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/38109ae74-a34-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x38109ae74 0xa34)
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

end Maths.SixSpeciesClassification.Hybrid.Template528

/-! All signed subpatterns of invasion-cover.tsv line 101 (template 148). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template148
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x448d98e3c 0xd00e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x448d98e3c 0xd00e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d98e3c-d00e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d98e3c-d00e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d98e3c-d00e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x448d98e3c 0xd00e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template148

/-! All signed subpatterns of invasion-cover.tsv line 232 (template 279). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template279
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2854b8d44 0x38800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2854b8d44 0x38800
  (include_str "../../../research/six-species-classification/optional-weak/final65/2854b8d44-38800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2854b8d44-38800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2854b8d44-38800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2854b8d44 0x38800)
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

end Maths.SixSpeciesClassification.Hybrid.Template279

/-! All signed subpatterns of invasion-cover.tsv line 250 (template 297). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template297
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x307521e22 0x20e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x307521e22 0x20e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/307521e22-20e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/307521e22-20e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/307521e22-20e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x307521e22 0x20e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template297

/-! All signed subpatterns of invasion-cover.tsv line 323 (template 370). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template370
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54c1a2e14 0x20e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54c1a2e14 0x20e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/54c1a2e14-20e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54c1a2e14-20e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54c1a2e14-20e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54c1a2e14 0x20e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template370

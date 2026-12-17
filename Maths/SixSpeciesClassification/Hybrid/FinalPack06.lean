import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 48 (template 95). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template95
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22e8abe54 0x800e14) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22e8abe54 0x800e14
  (include_str "../../../research/six-species-classification/optional-weak/final65/22e8abe54-800e14-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22e8abe54-800e14-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22e8abe54-800e14-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22e8abe54 0x800e14)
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

end Maths.SixSpeciesClassification.Hybrid.Template95

/-! All signed subpatterns of invasion-hybrid.tsv line 18 (template 16). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template16
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42c0b9e3e 0x20030e34) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42c0b9e3e 0x20030e34
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c0b9e3e-20030e34-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c0b9e3e-20030e34-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c0b9e3e-20030e34-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42c0b9e3e 0x20030e34)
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

end Maths.SixSpeciesClassification.Hybrid.Template16

/-! All signed subpatterns of invasion-cover.tsv line 347 (template 394). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template394
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2645a8e28 0x500e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2645a8e28 0x500e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/2645a8e28-500e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2645a8e28-500e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2645a8e28-500e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2645a8e28 0x500e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template394

/-! All signed subpatterns of invasion-cover.tsv line 120 (template 167). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template167
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x660c92f60 0x400c00f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x660c92f60 0x400c00f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/660c92f60-400c00f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660c92f60-400c00f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660c92f60-400c00f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x660c92f60 0x400c00f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template167

/-! All signed subpatterns of invasion-ratios.tsv line 42 (template 505). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template505
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a0089e64 0x400000e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a0089e64 0x400000e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0089e64-400000e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0089e64-400000e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0089e64-400000e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a0089e64 0x400000e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template505

/-! All signed subpatterns of invasion-cover.tsv line 348 (template 395). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template395
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x268598e28 0x500e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x268598e28 0x500e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/268598e28-500e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268598e28-500e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268598e28-500e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x268598e28 0x500e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template395

/-! All signed subpatterns of invasion-cover.tsv line 276 (template 323). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template323
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x588d5083a 0xd00838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x588d5083a 0xd00838
  (include_str "../../../research/six-species-classification/optional-weak/final65/588d5083a-d00838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/588d5083a-d00838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/588d5083a-d00838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x588d5083a 0xd00838)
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

end Maths.SixSpeciesClassification.Hybrid.Template323

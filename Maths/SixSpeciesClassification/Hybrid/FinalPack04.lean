import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 102 (template 149). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template149
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x568cb0e34 0x20c20e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x568cb0e34 0x20c20e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/568cb0e34-20c20e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/568cb0e34-20c20e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/568cb0e34-20c20e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x568cb0e34 0x20c20e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template149

/-! All signed subpatterns of invasion-ratios.tsv line 73 (template 530). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template530
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4818aaf70 0xb30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4818aaf70 0xb30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4818aaf70-b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4818aaf70-b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4818aaf70-b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4818aaf70 0xb30)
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

end Maths.SixSpeciesClassification.Hybrid.Template530

/-! All signed subpatterns of invasion-cover.tsv line 212 (template 259). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template259
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46a138f30 0x20038c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46a138f30 0x20038c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46a138f30-20038c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46a138f30-20038c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46a138f30-20038c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46a138f30 0x20038c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template259

/-! All signed subpatterns of invasion-ratios.tsv line 39 (template 502). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template502
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1084bbe64 0x420e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1084bbe64 0x420e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/1084bbe64-420e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1084bbe64-420e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1084bbe64-420e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1084bbe64 0x420e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template502

/-! All signed subpatterns of invasion-cover.tsv line 302 (template 349). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template349
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6218a2f30 0x20800b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6218a2f30 0x20800b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6218a2f30-20800b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6218a2f30-20800b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6218a2f30-20800b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6218a2f30 0x20800b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template349

/-! All signed subpatterns of invasion-cover.tsv line 257 (template 304). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template304
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46e0b1b20 0x20030a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46e0b1b20 0x20030a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b1b20-20030a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b1b20-20030a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b1b20-20030a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46e0b1b20 0x20030a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template304

/-! All signed subpatterns of invasion-cover.tsv line 356 (template 403). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template403
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x262d28e28 0xc28420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x262d28e28 0xc28420
  (include_str "../../../research/six-species-classification/optional-weak/final65/262d28e28-c28420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/262d28e28-c28420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/262d28e28-c28420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x262d28e28 0xc28420)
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

end Maths.SixSpeciesClassification.Hybrid.Template403

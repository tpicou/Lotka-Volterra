import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 244 (template 643). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template643
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d42f3e 0xc00f38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d42f3e 0xc00f38
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d42f3e-c00f38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d42f3e-c00f38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d42f3e-c00f38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d42f3e 0xc00f38)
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

end Maths.SixSpeciesClassification.Hybrid.Template643

/-! All signed subpatterns of invasion-cover.tsv line 77 (template 124). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template124
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3200bbe2e 0x30e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3200bbe2e 0x30e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/3200bbe2e-30e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3200bbe2e-30e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3200bbe2e-30e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3200bbe2e 0x30e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template124

/-! All signed subpatterns of invasion-cover.tsv line 135 (template 182). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template182
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a491983e 0x2001883c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a491983e 0x2001883c
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a491983e-2001883c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a491983e-2001883c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a491983e-2001883c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a491983e 0x2001883c)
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

end Maths.SixSpeciesClassification.Hybrid.Template182

/-! All signed subpatterns of invasion-ratios.tsv line 65 (template 523). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template523
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22f982f50 0x800f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22f982f50 0x800f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22f982f50-800f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22f982f50-800f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22f982f50-800f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22f982f50 0x800f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template523

/-! All signed subpatterns of invasion-cover.tsv line 187 (template 234). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template234
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5604a0f36 0x400020e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5604a0f36 0x400020e30
  (include_str "../../../research/six-species-classification/optional-weak/final65/5604a0f36-400020e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5604a0f36-400020e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5604a0f36-400020e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5604a0f36 0x400020e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template234

/-! All signed subpatterns of invasion-cover.tsv line 100 (template 147). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template147
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x548d90e3c 0xd00e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x548d90e3c 0xd00e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/548d90e3c-d00e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/548d90e3c-d00e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/548d90e3c-d00e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x548d90e3c 0xd00e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template147

/-! All signed subpatterns of invasion-cover.tsv line 196 (template 243). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template243
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x660c92f28 0x400c00f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x660c92f28 0x400c00f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/660c92f28-400c00f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660c92f28-400c00f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660c92f28-400c00f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x660c92f28 0x400c00f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template243

/-! All signed subpatterns of invasion-hybrid.tsv line 35 (template 33). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template33
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x624472f18 0x20030f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x624472f18 0x20030f08
  (include_str "../../../research/six-species-classification/optional-weak/final65/624472f18-20030f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/624472f18-20030f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/624472f18-20030f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x624472f18 0x20030f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template33

/-! All signed subpatterns of invasion-cover.tsv line 338 (template 385). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template385
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44cc3ac30 0x8038c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44cc3ac30 0x8038c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cc3ac30-8038c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cc3ac30-8038c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44cc3ac30-8038c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44cc3ac30 0x8038c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template385

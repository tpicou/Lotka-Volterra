import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 80 (template 127). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template127
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2844b9d3c 0x3883c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2844b9d3c 0x3883c
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844b9d3c-3883c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844b9d3c-3883c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844b9d3c-3883c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2844b9d3c 0x3883c)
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

end Maths.SixSpeciesClassification.Hybrid.Template127

/-! All signed subpatterns of invasion-cover.tsv line 114 (template 161). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template161
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x429d82b70 0x20c00b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x429d82b70 0x20c00b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/429d82b70-20c00b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429d82b70-20c00b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429d82b70-20c00b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x429d82b70 0x20c00b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template161

/-! All signed subpatterns of invasion-ratios.tsv line 108 (template 561). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template561
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0xc453af60 0x18f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0xc453af60 0x18f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/c453af60-18f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c453af60-18f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/c453af60-18f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0xc453af60 0x18f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template561

/-! All signed subpatterns of invasion-cover.tsv line 186 (template 233). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template233
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1c8db8126 0x438020) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1c8db8126 0x438020
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8db8126-438020-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8db8126-438020-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8db8126-438020-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1c8db8126 0x438020)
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

end Maths.SixSpeciesClassification.Hybrid.Template233

/-! All signed subpatterns of invasion-ratios.tsv line 237 (template 641). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template641
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1c8d7a804 0x438800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1c8d7a804 0x438800
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d7a804-438800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d7a804-438800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1c8d7a804-438800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1c8d7a804 0x438800)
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

end Maths.SixSpeciesClassification.Hybrid.Template641

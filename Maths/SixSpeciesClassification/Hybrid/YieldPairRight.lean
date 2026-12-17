import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 63 (template 110). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template110
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x721db0f30 0x20820a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x721db0f30 0x20820a30
  (include_str "../../../research/six-species-classification/optional-weak/proofs/721db0f30-20820a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/721db0f30-20820a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/721db0f30-20820a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x721db0f30 0x20820a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template110

/-! All signed subpatterns of invasion-cover.tsv line 67 (template 114). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template114
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x448db8f38 0xc38e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x448db8f38 0xc38e20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/448db8f38-c38e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/448db8f38-c38e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/448db8f38-c38e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x448db8f38 0xc38e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template114

/-! All signed subpatterns of invasion-cover.tsv line 27 (template 74). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template74
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x204879f7e 0x81003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x204879f7e 0x81003e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/204879f7e-81003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/204879f7e-81003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/204879f7e-81003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x204879f7e 0x81003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template74

/-! All signed subpatterns of invasion-cover.tsv line 51 (template 98). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template98
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42a1b9d3c 0x20038c3c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42a1b9d3c 0x20038c3c
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42a1b9d3c-20038c3c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42a1b9d3c-20038c3c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/42a1b9d3c-20038c3c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42a1b9d3c 0x20038c3c)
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

end Maths.SixSpeciesClassification.Hybrid.Template98

/-! All signed subpatterns of invasion-ratios.tsv line 134 (template 585). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template585
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d82f7e 0xc00f3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d82f7e 0xc00f3e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d82f7e-c00f3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d82f7e-c00f3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228d82f7e-c00f3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d82f7e 0xc00f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template585

import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 3 (template 50). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template50
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228cbaf7e 0xc00f3e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228cbaf7e 0xc00f3e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228cbaf7e-c00f3e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228cbaf7e-c00f3e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/228cbaf7e-c00f3e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228cbaf7e 0xc00f3e)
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

end Maths.SixSpeciesClassification.Hybrid.Template50

/-! All signed subpatterns of invasion-hybrid.tsv line 4 (template 2). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template2
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x421c79f7e 0x2000003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x421c79f7e 0x2000003e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/421c79f7e-2000003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/421c79f7e-2000003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/421c79f7e-2000003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x421c79f7e 0x2000003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template2

/-! All signed subpatterns of invasion-cover.tsv line 23 (template 70). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template70
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x76e828f3c 0x20820c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x76e828f3c 0x20820c20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/76e828f3c-20820c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/76e828f3c-20820c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/76e828f3c-20820c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x76e828f3c 0x20820c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template70

/-! All signed subpatterns of invasion-hybrid.tsv line 31 (template 29). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template29
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x52ede0d3e 0x20c20c38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x52ede0d3e 0x20c20c38
  (include_str "../../../research/six-species-classification/optional-weak/proofs/52ede0d3e-20c20c38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/52ede0d3e-20c20c38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/52ede0d3e-20c20c38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x52ede0d3e 0x20c20c38)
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

end Maths.SixSpeciesClassification.Hybrid.Template29

/-! All signed subpatterns of invasion-hybrid.tsv line 6 (template 4). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template4
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428c79f7e 0x20c0003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428c79f7e 0x20c0003e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428c79f7e-20c0003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428c79f7e-20c0003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/428c79f7e-20c0003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428c79f7e 0x20c0003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template4

/-! All signed subpatterns of invasion-cover.tsv line 44 (template 91). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template91
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x76a838e3c 0x20820c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x76a838e3c 0x20820c20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/76a838e3c-20820c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/76a838e3c-20820c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/76a838e3c-20820c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x76a838e3c 0x20820c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template91

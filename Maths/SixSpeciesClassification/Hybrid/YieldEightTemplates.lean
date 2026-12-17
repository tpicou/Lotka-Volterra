import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 17 (template 485). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template485
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x20487ba7e 0x81003e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x20487ba7e 0x81003e
  (include_str "../../../research/six-species-classification/optional-weak/proofs/20487ba7e-81003e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/20487ba7e-81003e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/20487ba7e-81003e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x20487ba7e 0x81003e)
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

end Maths.SixSpeciesClassification.Hybrid.Template485

/-! All signed subpatterns of invasion-cover.tsv line 69 (template 116). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template116
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x16e938f24 0x38420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x16e938f24 0x38420
  (include_str "../../../research/six-species-classification/optional-weak/proofs/16e938f24-38420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/16e938f24-38420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/16e938f24-38420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x16e938f24 0x38420)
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

end Maths.SixSpeciesClassification.Hybrid.Template116

/-! All signed subpatterns of invasion-hybrid.tsv line 34 (template 32). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template32
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x62c87af28 0x20830d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x62c87af28 0x20830d28
  (include_str "../../../research/six-species-classification/optional-weak/proofs/62c87af28-20830d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/62c87af28-20830d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/62c87af28-20830d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x62c87af28 0x20830d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template32

/-! All signed subpatterns of invasion-ratios.tsv line 400 (template 728). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template728
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7445b2a1c 0x30a00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7445b2a1c 0x30a00
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7445b2a1c-30a00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7445b2a1c-30a00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7445b2a1c-30a00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7445b2a1c 0x30a00)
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

end Maths.SixSpeciesClassification.Hybrid.Template728

/-! All signed subpatterns of invasion-cover.tsv line 406 (template 453). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template453
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x544832a34 0x30a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x544832a34 0x30a20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/544832a34-30a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/544832a34-30a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/544832a34-30a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x544832a34 0x30a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template453

/-! All signed subpatterns of invasion-cover.tsv line 278 (template 325). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template325
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5ac45083a 0x24400838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5ac45083a 0x24400838
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5ac45083a-24400838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5ac45083a-24400838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/5ac45083a-24400838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5ac45083a 0x24400838)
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

end Maths.SixSpeciesClassification.Hybrid.Template325

/-! All signed subpatterns of invasion-cover.tsv line 249 (template 296). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template296
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48c930e58 0x830800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48c930e58 0x830800
  (include_str "../../../research/six-species-classification/optional-weak/proofs/48c930e58-830800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/48c930e58-830800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/48c930e58-830800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48c930e58 0x830800)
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

end Maths.SixSpeciesClassification.Hybrid.Template296

/-! All signed subpatterns of invasion-cover.tsv line 308 (template 355). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template355
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a5cb8824 0xc10800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a5cb8824 0xc10800
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2a5cb8824-c10800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2a5cb8824-c10800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/2a5cb8824-c10800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a5cb8824 0xc10800)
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

end Maths.SixSpeciesClassification.Hybrid.Template355

import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 429 (template 743). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template743
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56ac20d34 0x28020c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56ac20d34 0x28020c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac20d34-28020c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac20d34-28020c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac20d34-28020c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56ac20d34 0x28020c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template743

/-! All signed subpatterns of invasion-ratios.tsv line 380 (template 712). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template712
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e4c9882e 0xc10820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e4c9882e 0xc10820
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c9882e-c10820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c9882e-c10820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c9882e-c10820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e4c9882e 0xc10820)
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

end Maths.SixSpeciesClassification.Hybrid.Template712

/-! All signed subpatterns of invasion-cover.tsv line 192 (template 239). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template239
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4628aaf30 0x20000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4628aaf30 0x20000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4628aaf30-20000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4628aaf30-20000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4628aaf30-20000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4628aaf30 0x20000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template239

/-! All signed subpatterns of invasion-ratios.tsv line 434 (template 745). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template745
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x56ac30c34 0x28020c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x56ac30c34 0x28020c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac30c34-28020c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac30c34-28020c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/56ac30c34-28020c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x56ac30c34 0x28020c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template745

/-! All signed subpatterns of invasion-cover.tsv line 223 (template 270). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template270
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a0042f68 0x400000d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a0042f68 0x400000d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0042f68-400000d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0042f68-400000d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0042f68-400000d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a0042f68 0x400000d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template270

import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 12 (template 10). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template10
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428ce1e26 0x20c00e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428ce1e26 0x20c00e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/428ce1e26-20c00e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428ce1e26-20c00e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428ce1e26-20c00e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428ce1e26 0x20c00e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template10

/-! All signed subpatterns of invasion-cover.tsv line 150 (template 197). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template197
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x622c62d38 0x20800d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x622c62d38 0x20800d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/622c62d38-20800d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/622c62d38-20800d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/622c62d38-20800d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x622c62d38 0x20800d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template197

/-! All signed subpatterns of invasion-cover.tsv line 200 (template 247). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template247
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x66c412d38 0x28010d20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x66c412d38 0x28010d20
  (include_str "../../../research/six-species-classification/optional-weak/final65/66c412d38-28010d20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/66c412d38-28010d20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/66c412d38-28010d20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x66c412d38 0x28010d20)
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

end Maths.SixSpeciesClassification.Hybrid.Template247

/-! All signed subpatterns of invasion-ratios.tsv line 482 (template 752). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template752
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46e0b0e30 0x24000e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46e0b0e30 0x24000e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b0e30-24000e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b0e30-24000e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46e0b0e30-24000e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46e0b0e30 0x24000e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template752

/-! All signed subpatterns of invasion-cover.tsv line 266 (template 313). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template313
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x220cd2d2a 0xc00d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x220cd2d2a 0xc00d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/220cd2d2a-c00d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/220cd2d2a-c00d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/220cd2d2a-c00d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x220cd2d2a 0xc00d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template313

/-! All signed subpatterns of invasion-cover.tsv line 283 (template 330). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template330
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x60e87242c 0x830428) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x60e87242c 0x830428
  (include_str "../../../research/six-species-classification/optional-weak/final65/60e87242c-830428-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/60e87242c-830428-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/60e87242c-830428-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x60e87242c 0x830428)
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

end Maths.SixSpeciesClassification.Hybrid.Template330

/-! All signed subpatterns of invasion-cover.tsv line 316 (template 363). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template363
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a9538a28 0x438800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a9538a28 0x438800
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a9538a28-438800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a9538a28-438800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a9538a28-438800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a9538a28 0x438800)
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

end Maths.SixSpeciesClassification.Hybrid.Template363

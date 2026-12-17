import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 50 (template 48). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template48
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x468d3af30 0x20c38f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x468d3af30 0x20c38f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/468d3af30-20c38f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/468d3af30-20c38f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/468d3af30-20c38f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x468d3af30 0x20c38f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template48

/-! All signed subpatterns of invasion-cover.tsv line 213 (template 260). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template260
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46ec38c30 0x2c000c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46ec38c30 0x2c000c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ec38c30-2c000c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ec38c30-2c000c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ec38c30-2c000c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46ec38c30 0x2c000c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template260

/-! All signed subpatterns of invasion-ratios.tsv line 182 (template 612). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template612
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x507929c22 0x28c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x507929c22 0x28c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/507929c22-28c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/507929c22-28c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/507929c22-28c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x507929c22 0x28c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template612

/-! All signed subpatterns of invasion-cover.tsv line 291 (template 338). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template338
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2acc78a08 0xc10808) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2acc78a08 0xc10808
  (include_str "../../../research/six-species-classification/optional-weak/final65/2acc78a08-c10808-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2acc78a08-c10808-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2acc78a08-c10808-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2acc78a08 0xc10808)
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

end Maths.SixSpeciesClassification.Hybrid.Template338

/-! All signed subpatterns of invasion-wedge-families.tsv line 13 (template 764). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template764
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1e451ac06 0x18c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1e451ac06 0x18c00
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e451ac06-18c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e451ac06-18c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1e451ac06-18c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1e451ac06 0x18c00)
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

end Maths.SixSpeciesClassification.Hybrid.Template764

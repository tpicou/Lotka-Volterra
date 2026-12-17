import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 437 (template 747). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template747
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46ec38f30 0x20c30c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46ec38f30 0x20c30c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ec38f30-20c30c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ec38f30-20c30c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ec38f30-20c30c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46ec38f30 0x20c30c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template747

/-! All signed subpatterns of invasion-hybrid.tsv line 49 (template 47). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template47
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x448d3af38 0xc38f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x448d3af38 0xc38f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d3af38-c38f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d3af38-c38f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448d3af38-c38f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x448d3af38 0xc38f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template47

/-! All signed subpatterns of invasion-ratios.tsv line 305 (template 672). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template672
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a5090a3a 0x24000a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a5090a3a 0x24000a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a5090a3a-24000a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a5090a3a-24000a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a5090a3a-24000a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a5090a3a 0x24000a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template672

/-! All signed subpatterns of invasion-cover.tsv line 109 (template 156). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template156
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46ad38e30 0x20c38c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46ad38e30 0x20c38c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ad38e30-20c38c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ad38e30-20c38c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46ad38e30-20c38c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46ad38e30 0x20c38c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template156

/-! All signed subpatterns of invasion-cover.tsv line 277 (template 324). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template324
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a855883a 0x500838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a855883a 0x500838
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a855883a-500838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a855883a-500838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a855883a-500838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a855883a 0x500838)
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

end Maths.SixSpeciesClassification.Hybrid.Template324

/-! All signed subpatterns of invasion-cover.tsv line 207 (template 254). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template254
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46cd88e30 0x20d00e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46cd88e30 0x20d00e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46cd88e30-20d00e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46cd88e30-20d00e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46cd88e30-20d00e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46cd88e30 0x20d00e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template254

import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 120 (template 572). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template572
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c84a0f64 0x420e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c84a0f64 0x420e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c84a0f64-420e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c84a0f64-420e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c84a0f64-420e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c84a0f64 0x420e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template572

/-! All signed subpatterns of invasion-cover.tsv line 49 (template 96). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template96
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x424df2f48 0x20030f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x424df2f48 0x20030f08
  (include_str "../../../research/six-species-classification/optional-weak/final65/424df2f48-20030f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/424df2f48-20030f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/424df2f48-20030f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x424df2f48 0x20030f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template96

/-! All signed subpatterns of invasion-cover.tsv line 47 (template 94). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template94
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x78249be64 0xe24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x78249be64 0xe24
  (include_str "../../../research/six-species-classification/optional-weak/final65/78249be64-e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/78249be64-e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/78249be64-e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x78249be64 0xe24)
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

end Maths.SixSpeciesClassification.Hybrid.Template94

/-! All signed subpatterns of invasion-cover.tsv line 110 (template 157). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template157
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x12a0ab674 0x20634) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x12a0ab674 0x20634
  (include_str "../../../research/six-species-classification/optional-weak/final65/12a0ab674-20634-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12a0ab674-20634-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/12a0ab674-20634-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x12a0ab674 0x20634)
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

end Maths.SixSpeciesClassification.Hybrid.Template157

/-! All signed subpatterns of invasion-cover.tsv line 195 (template 242). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template242
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x448ca2f38 0xc00f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x448ca2f38 0xc00f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/448ca2f38-c00f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448ca2f38-c00f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/448ca2f38-c00f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x448ca2f38 0xc00f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template242

/-! All signed subpatterns of invasion-cover.tsv line 165 (template 212). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template212
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a18aaf30 0x20000b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a18aaf30 0x20000b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a18aaf30-20000b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a18aaf30-20000b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a18aaf30-20000b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a18aaf30 0x20000b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template212

/-! All signed subpatterns of invasion-cover.tsv line 315 (template 362). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template362
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a9530b28 0x430800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a9530b28 0x430800
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a9530b28-430800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a9530b28-430800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a9530b28-430800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a9530b28 0x430800)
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

end Maths.SixSpeciesClassification.Hybrid.Template362

/-! All signed subpatterns of invasion-cover.tsv line 320 (template 367). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template367
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4485b8932 0x438820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4485b8932 0x438820
  (include_str "../../../research/six-species-classification/optional-weak/final65/4485b8932-438820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4485b8932-438820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4485b8932-438820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4485b8932 0x438820)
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

end Maths.SixSpeciesClassification.Hybrid.Template367

/-! All signed subpatterns of invasion-cover.tsv line 248 (template 295). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template295
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a0538d64 0x400038c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a0538d64 0x400038c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a0538d64-400038c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a0538d64-400038c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a0538d64-400038c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a0538d64 0x400038c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template295

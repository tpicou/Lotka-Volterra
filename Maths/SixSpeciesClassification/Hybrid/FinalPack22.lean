import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 66 (template 113). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template113
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x46cdb0f30 0x20c30e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x46cdb0f30 0x20c30e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/46cdb0f30-20c30e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46cdb0f30-20c30e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/46cdb0f30-20c30e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x46cdb0f30 0x20c30e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template113

/-! All signed subpatterns of invasion-cover.tsv line 99 (template 146). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template146
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x64c43ac3c 0x8038c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x64c43ac3c 0x8038c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/64c43ac3c-8038c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/64c43ac3c-8038c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/64c43ac3c-8038c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x64c43ac3c 0x8038c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template146

/-! All signed subpatterns of invasion-cover.tsv line 52 (template 99). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template99
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428d42f3e 0x20c00f38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428d42f3e 0x20c00f38
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d42f3e-20c00f38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d42f3e-20c00f38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428d42f3e-20c00f38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428d42f3e 0x20c00f38)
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

end Maths.SixSpeciesClassification.Hybrid.Template99

/-! All signed subpatterns of invasion-cover.tsv line 116 (template 163). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template163
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5818a0f74 0x20a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5818a0f74 0x20a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/5818a0f74-20a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5818a0f74-20a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5818a0f74-20a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5818a0f74 0x20a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template163

/-! All signed subpatterns of invasion-ratios.tsv line 148 (template 594). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template594
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4848b0f74 0x30a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4848b0f74 0x30a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/4848b0f74-30a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4848b0f74-30a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4848b0f74-30a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4848b0f74 0x30a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template594

/-! All signed subpatterns of invasion-cover.tsv line 180 (template 227). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template227
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x50dca8e0c 0xc20e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x50dca8e0c 0xc20e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/50dca8e0c-c20e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50dca8e0c-c20e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/50dca8e0c-c20e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x50dca8e0c 0xc20e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template227

/-! All signed subpatterns of invasion-cover.tsv line 322 (template 369). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template369
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4ccc28436 0xc20020) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4ccc28436 0xc20020
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ccc28436-c20020-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ccc28436-c20020-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ccc28436-c20020-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4ccc28436 0xc20020)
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

end Maths.SixSpeciesClassification.Hybrid.Template369

/-! All signed subpatterns of invasion-cover.tsv line 231 (template 278). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template278
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4858b0f44 0x30a00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4858b0f44 0x30a00
  (include_str "../../../research/six-species-classification/optional-weak/final65/4858b0f44-30a00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4858b0f44-30a00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4858b0f44-30a00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4858b0f44 0x30a00)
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

end Maths.SixSpeciesClassification.Hybrid.Template278

/-! All signed subpatterns of invasion-cover.tsv line 251 (template 298). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template298
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42f129c22 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42f129c22 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f129c22-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f129c22-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42f129c22-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42f129c22 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template298

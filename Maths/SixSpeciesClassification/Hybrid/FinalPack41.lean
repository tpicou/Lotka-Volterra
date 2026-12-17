import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 428 (template 742). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template742
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44ec28734 0xc20420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44ec28734 0xc20420
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec28734-c20420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec28734-c20420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec28734-c20420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44ec28734 0xc20420)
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

end Maths.SixSpeciesClassification.Hybrid.Template742

/-! All signed subpatterns of invasion-ratios.tsv line 94 (template 548). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template548
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x242d92f60 0x800f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x242d92f60 0x800f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/242d92f60-800f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/242d92f60-800f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/242d92f60-800f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x242d92f60 0x800f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template548

/-! All signed subpatterns of invasion-wedge-families.tsv line 16 (template 767). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template767
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c2828c32 0x300000c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c2828c32 0x300000c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2828c32-300000c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2828c32-300000c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c2828c32-300000c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c2828c32 0x300000c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template767

/-! All signed subpatterns of invasion-cover.tsv line 209 (template 256). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template256
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x762138c1c 0x20028c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x762138c1c 0x20028c00
  (include_str "../../../research/six-species-classification/optional-weak/final65/762138c1c-20028c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/762138c1c-20028c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/762138c1c-20028c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x762138c1c 0x20028c00)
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

end Maths.SixSpeciesClassification.Hybrid.Template256

/-! All signed subpatterns of invasion-cover.tsv line 194 (template 241). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template241
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x660d82f28 0x400c00f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x660d82f28 0x400c00f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/660d82f28-400c00f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660d82f28-400c00f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/660d82f28-400c00f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x660d82f28 0x400c00f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template241

/-! All signed subpatterns of invasion-cover.tsv line 153 (template 200). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template200
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x588c42f38 0xc00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x588c42f38 0xc00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/588c42f38-c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/588c42f38-c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/588c42f38-c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x588c42f38 0xc00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template200

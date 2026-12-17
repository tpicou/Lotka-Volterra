import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 105 (template 152). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template152
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x166d38d24 0x38420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x166d38d24 0x38420
  (include_str "../../../research/six-species-classification/optional-weak/final65/166d38d24-38420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/166d38d24-38420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/166d38d24-38420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x166d38d24 0x38420)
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

end Maths.SixSpeciesClassification.Hybrid.Template152

/-! All signed subpatterns of invasion-wedge-families.tsv line 11 (template 762). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template762
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7a0089e2e 0x400000e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7a0089e2e 0x400000e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0089e2e-400000e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0089e2e-400000e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7a0089e2e-400000e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7a0089e2e 0x400000e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template762

/-! All signed subpatterns of invasion-cover.tsv line 163 (template 210). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template210
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a9c20936 0x28020830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a9c20936 0x28020830
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a9c20936-28020830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a9c20936-28020830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a9c20936-28020830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a9c20936 0x28020830)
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

end Maths.SixSpeciesClassification.Hybrid.Template210

/-! All signed subpatterns of invasion-cover.tsv line 144 (template 191). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template191
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a8d6883a 0x20d00838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a8d6883a 0x20d00838
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a8d6883a-20d00838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a8d6883a-20d00838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4a8d6883a-20d00838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a8d6883a 0x20d00838)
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

end Maths.SixSpeciesClassification.Hybrid.Template191

/-! All signed subpatterns of invasion-wedge-families.tsv line 2 (template 753). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template753
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2814a2d78 0x938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2814a2d78 0x938
  (include_str "../../../research/six-species-classification/optional-weak/final65/2814a2d78-938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2814a2d78-938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2814a2d78-938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2814a2d78 0x938)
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

end Maths.SixSpeciesClassification.Hybrid.Template753

/-! All signed subpatterns of invasion-cover.tsv line 332 (template 379). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template379
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44ec22a34 0xc20820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44ec22a34 0xc20820
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec22a34-c20820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec22a34-c20820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44ec22a34-c20820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44ec22a34 0xc20820)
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

end Maths.SixSpeciesClassification.Hybrid.Template379

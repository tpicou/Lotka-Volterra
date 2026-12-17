import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 51 (template 513). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template513
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x124df2f48 0x30f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x124df2f48 0x30f08
  (include_str "../../../research/six-species-classification/optional-weak/final65/124df2f48-30f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/124df2f48-30f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/124df2f48-30f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x124df2f48 0x30f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template513

/-! All signed subpatterns of invasion-cover.tsv line 60 (template 107). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template107
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22193af3c 0x838f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22193af3c 0x838f10
  (include_str "../../../research/six-species-classification/optional-weak/final65/22193af3c-838f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22193af3c-838f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/22193af3c-838f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22193af3c 0x838f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template107

/-! All signed subpatterns of invasion-ratios.tsv line 234 (template 638). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template638
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c407283e 0x30828) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c407283e 0x30828
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c407283e-30828-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c407283e-30828-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c407283e-30828-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c407283e 0x30828)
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

end Maths.SixSpeciesClassification.Hybrid.Template638

/-! All signed subpatterns of invasion-cover.tsv line 188 (template 235). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template235
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6cc93061a 0x830000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6cc93061a 0x830000
  (include_str "../../../research/six-species-classification/optional-weak/final65/6cc93061a-830000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6cc93061a-830000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6cc93061a-830000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6cc93061a 0x830000)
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

end Maths.SixSpeciesClassification.Hybrid.Template235

/-! All signed subpatterns of invasion-cover.tsv line 329 (template 376). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template376
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x36213a42c 0x38420) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x36213a42c 0x38420
  (include_str "../../../research/six-species-classification/optional-weak/final65/36213a42c-38420-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/36213a42c-38420-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/36213a42c-38420-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x36213a42c 0x38420)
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

end Maths.SixSpeciesClassification.Hybrid.Template376

/-! All signed subpatterns of invasion-cover.tsv line 281 (template 328). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template328
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x706462c1c 0x20c08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x706462c1c 0x20c08
  (include_str "../../../research/six-species-classification/optional-weak/final65/706462c1c-20c08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/706462c1c-20c08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/706462c1c-20c08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x706462c1c 0x20c08)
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

end Maths.SixSpeciesClassification.Hybrid.Template328

/-! All signed subpatterns of invasion-cover.tsv line 321 (template 368). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template368
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x44a138b32 0x38820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x44a138b32 0x38820
  (include_str "../../../research/six-species-classification/optional-weak/final65/44a138b32-38820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44a138b32-38820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/44a138b32-38820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x44a138b32 0x38820)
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

end Maths.SixSpeciesClassification.Hybrid.Template368

/-! All signed subpatterns of invasion-cover.tsv line 303 (template 350). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template350
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a193a834 0x838810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a193a834 0x838810
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a193a834-838810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a193a834-838810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a193a834-838810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a193a834 0x838810)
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

end Maths.SixSpeciesClassification.Hybrid.Template350

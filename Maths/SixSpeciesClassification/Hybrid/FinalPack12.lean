import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 297 (template 344). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template344
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6254b0a32 0x24000a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6254b0a32 0x24000a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/6254b0a32-24000a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6254b0a32-24000a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6254b0a32-24000a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6254b0a32 0x24000a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template344

/-! All signed subpatterns of invasion-cover.tsv line 288 (template 335). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template335
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a2878528 0x830428) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a2878528 0x830428
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a2878528-830428-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a2878528-830428-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a2878528-830428-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a2878528 0x830428)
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

end Maths.SixSpeciesClassification.Hybrid.Template335

/-! All signed subpatterns of invasion-cover.tsv line 295 (template 342). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template342
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x225d90a32 0x24800a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x225d90a32 0x24800a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/225d90a32-24800a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/225d90a32-24800a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/225d90a32-24800a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x225d90a32 0x24800a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template342

/-! All signed subpatterns of invasion-cover.tsv line 328 (template 375). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template375
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54692ac14 0x28c00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54692ac14 0x28c00
  (include_str "../../../research/six-species-classification/optional-weak/final65/54692ac14-28c00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54692ac14-28c00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54692ac14-28c00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54692ac14 0x28c00)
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

end Maths.SixSpeciesClassification.Hybrid.Template375

/-! All signed subpatterns of invasion-cover.tsv line 305 (template 352). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template352
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a193a430 0x20028030) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a193a430 0x20028030
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a193a430-20028030-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a193a430-20028030-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a193a430-20028030-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a193a430 0x20028030)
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

end Maths.SixSpeciesClassification.Hybrid.Template352

/-! All signed subpatterns of invasion-wedge-families.tsv line 7 (template 758). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template758
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3ec112c60 0x10c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3ec112c60 0x10c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/3ec112c60-10c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3ec112c60-10c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3ec112c60-10c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3ec112c60 0x10c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template758

/-! All signed subpatterns of invasion-cover.tsv line 298 (template 345). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template345
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x225cb0a32 0x24800a30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x225cb0a32 0x24800a30
  (include_str "../../../research/six-species-classification/optional-weak/final65/225cb0a32-24800a30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/225cb0a32-24800a30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/225cb0a32-24800a30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x225cb0a32 0x24800a30)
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

end Maths.SixSpeciesClassification.Hybrid.Template345

/-! All signed subpatterns of invasion-cover.tsv line 280 (template 327). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template327
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x306562e14 0x20e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x306562e14 0x20e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/306562e14-20e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/306562e14-20e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/306562e14-20e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x306562e14 0x20e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template327

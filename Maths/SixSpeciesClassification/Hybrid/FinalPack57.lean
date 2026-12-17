import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 119 (template 571). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template571
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c40b0f74 0x30a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c40b0f74 0x30a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c40b0f74-30a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c40b0f74-30a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/7c40b0f74-30a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c40b0f74 0x30a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template571

/-! All signed subpatterns of invasion-ratios.tsv line 32 (template 497). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template497
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4240b1f7e 0x2003023e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4240b1f7e 0x2003023e
  (include_str "../../../research/six-species-classification/optional-weak/final65/4240b1f7e-2003023e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4240b1f7e-2003023e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4240b1f7e-2003023e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4240b1f7e 0x2003023e)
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

end Maths.SixSpeciesClassification.Hybrid.Template497

/-! All signed subpatterns of invasion-cover.tsv line 172 (template 219). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template219
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1a983a83c 0x38810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1a983a83c 0x38810
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a983a83c-38810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a983a83c-38810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a983a83c-38810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1a983a83c 0x38810)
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

end Maths.SixSpeciesClassification.Hybrid.Template219

/-! All signed subpatterns of invasion-cover.tsv line 265 (template 312). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template312
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2444f2a34 0x30a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2444f2a34 0x30a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/2444f2a34-30a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2444f2a34-30a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2444f2a34-30a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2444f2a34 0x30a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template312

/-! All signed subpatterns of invasion-hybrid.tsv line 41 (template 39). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template39
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x225992e24 0x810e00) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x225992e24 0x810e00
  (include_str "../../../research/six-species-classification/optional-weak/final65/225992e24-810e00-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/225992e24-810e00-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/225992e24-810e00-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x225992e24 0x810e00)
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

end Maths.SixSpeciesClassification.Hybrid.Template39

/-! All signed subpatterns of invasion-cover.tsv line 243 (template 290). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template290
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2844b8d54 0x38800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2844b8d54 0x38800
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844b8d54-38800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844b8d54-38800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2844b8d54-38800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2844b8d54 0x38800)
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

end Maths.SixSpeciesClassification.Hybrid.Template290

/-! All signed subpatterns of invasion-hybrid.tsv line 28 (template 26). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template26
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x60485ad2a 0x810d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x60485ad2a 0x810d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/60485ad2a-810d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/60485ad2a-810d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/60485ad2a-810d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x60485ad2a 0x810d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template26

/-! All signed subpatterns of invasion-cover.tsv line 274 (template 321). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template321
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2a847083e 0x40083c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2a847083e 0x40083c
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a847083e-40083c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a847083e-40083c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2a847083e-40083c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2a847083e 0x40083c)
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

end Maths.SixSpeciesClassification.Hybrid.Template321

/-! All signed subpatterns of invasion-cover.tsv line 218 (template 265). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template265
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2068e247c 0x80043c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2068e247c 0x80043c
  (include_str "../../../research/six-species-classification/optional-weak/final65/2068e247c-80043c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2068e247c-80043c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2068e247c-80043c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2068e247c 0x80043c)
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

end Maths.SixSpeciesClassification.Hybrid.Template265

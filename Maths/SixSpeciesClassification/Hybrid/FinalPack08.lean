import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 165 (template 595). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template595
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x228d43f3a 0xc00f38) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x228d43f3a 0xc00f38
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d43f3a-c00f38-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d43f3a-c00f38-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/228d43f3a-c00f38-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x228d43f3a 0xc00f38)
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

end Maths.SixSpeciesClassification.Hybrid.Template595

/-! All signed subpatterns of invasion-cover.tsv line 255 (template 302). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template302
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x48fc21928 0xc20820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x48fc21928 0xc20820
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc21928-c20820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc21928-c20820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/48fc21928-c20820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x48fc21928 0xc20820)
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

end Maths.SixSpeciesClassification.Hybrid.Template302

/-! All signed subpatterns of invasion-cover.tsv line 319 (template 366). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template366
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6c8812f22 0x600000f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6c8812f22 0x600000f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c8812f22-600000f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c8812f22-600000f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6c8812f22-600000f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6c8812f22 0x600000f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template366

/-! All signed subpatterns of invasion-cover.tsv line 236 (template 283). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template283
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x268492f60 0x400f20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x268492f60 0x400f20
  (include_str "../../../research/six-species-classification/optional-weak/final65/268492f60-400f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268492f60-400f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/268492f60-400f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x268492f60 0x400f20)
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

end Maths.SixSpeciesClassification.Hybrid.Template283

/-! All signed subpatterns of invasion-cover.tsv line 224 (template 271). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template271
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6a0052f68 0x400000d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6a0052f68 0x400000d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a0052f68-400000d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a0052f68-400000d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6a0052f68-400000d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6a0052f68 0x400000d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template271

/-! All signed subpatterns of invasion-hybrid.tsv line 21 (template 19). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template19
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3284a9e2c 0x420e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3284a9e2c 0x420e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/3284a9e2c-420e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3284a9e2c-420e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3284a9e2c-420e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3284a9e2c 0x420e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template19

/-! All signed subpatterns of invasion-cover.tsv line 300 (template 347). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template347
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3210baa34 0x30a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3210baa34 0x30a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/3210baa34-30a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3210baa34-30a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3210baa34-30a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3210baa34 0x30a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template347

/-! All signed subpatterns of invasion-cover.tsv line 215 (template 262). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template262
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42e12bc60 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42e12bc60 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/42e12bc60-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42e12bc60-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42e12bc60-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42e12bc60 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template262

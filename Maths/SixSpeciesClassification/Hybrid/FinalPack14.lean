import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 36 (template 83). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template83
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x429db8f38 0x20c38e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x429db8f38 0x20c38e30
  (include_str "../../../research/six-species-classification/optional-weak/final65/429db8f38-20c38e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429db8f38-20c38e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429db8f38-20c38e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x429db8f38 0x20c38e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template83

/-! All signed subpatterns of invasion-cover.tsv line 115 (template 162). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template162
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x429ca2b70 0x20c00b30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x429ca2b70 0x20c00b30
  (include_str "../../../research/six-species-classification/optional-weak/final65/429ca2b70-20c00b30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429ca2b70-20c00b30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/429ca2b70-20c00b30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x429ca2b70 0x20c00b30)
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

end Maths.SixSpeciesClassification.Hybrid.Template162

/-! All signed subpatterns of invasion-ratios.tsv line 24 (template 489). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template489
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42c13b07e 0x2003803e) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42c13b07e 0x2003803e
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c13b07e-2003803e-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c13b07e-2003803e-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c13b07e-2003803e-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42c13b07e 0x2003803e)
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

end Maths.SixSpeciesClassification.Hybrid.Template489

/-! All signed subpatterns of invasion-cover.tsv line 141 (template 188). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template188
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3a846093e 0x420838) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3a846093e 0x420838
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a846093e-420838-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a846093e-420838-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3a846093e-420838-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3a846093e 0x420838)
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

end Maths.SixSpeciesClassification.Hybrid.Template188

/-! All signed subpatterns of invasion-ratios.tsv line 47 (template 509). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template509
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x202dd2d68 0x800d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x202dd2d68 0x800d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/202dd2d68-800d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202dd2d68-800d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/202dd2d68-800d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x202dd2d68 0x800d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template509

/-! All signed subpatterns of invasion-cover.tsv line 121 (template 168). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template168
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5628a0f64 0x20020e20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5628a0f64 0x20020e20
  (include_str "../../../research/six-species-classification/optional-weak/final65/5628a0f64-20020e20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5628a0f64-20020e20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5628a0f64-20020e20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5628a0f64 0x20020e20)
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

end Maths.SixSpeciesClassification.Hybrid.Template168

/-! All signed subpatterns of invasion-cover.tsv line 244 (template 291). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template291
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x70a420e74 0x8020e30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x70a420e74 0x8020e30
  (include_str "../../../research/six-species-classification/optional-weak/final65/70a420e74-8020e30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/70a420e74-8020e30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/70a420e74-8020e30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x70a420e74 0x8020e30)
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

end Maths.SixSpeciesClassification.Hybrid.Template291

/-! All signed subpatterns of invasion-cover.tsv line 299 (template 346). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template346
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2219b2a34 0x830a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2219b2a34 0x830a10
  (include_str "../../../research/six-species-classification/optional-weak/final65/2219b2a34-830a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2219b2a34-830a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2219b2a34-830a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2219b2a34 0x830a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template346

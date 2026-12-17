import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-ratios.tsv line 371 (template 705). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template705
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3e4c1a22e 0xc10020) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3e4c1a22e 0xc10020
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c1a22e-c10020-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c1a22e-c10020-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3e4c1a22e-c10020-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3e4c1a22e 0xc10020)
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

end Maths.SixSpeciesClassification.Hybrid.Template705

/-! All signed subpatterns of invasion-cover.tsv line 330 (template 377). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template377
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54ec2a214 0xc20000) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54ec2a214 0xc20000
  (include_str "../../../research/six-species-classification/optional-weak/final65/54ec2a214-c20000-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54ec2a214-c20000-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54ec2a214-c20000-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54ec2a214 0xc20000)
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

end Maths.SixSpeciesClassification.Hybrid.Template377

/-! All signed subpatterns of invasion-ratios.tsv line 404 (template 731). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template731
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54293ac34 0x28c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54293ac34 0x28c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/54293ac34-28c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54293ac34-28c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54293ac34-28c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54293ac34 0x28c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template731

/-! All signed subpatterns of invasion-cover.tsv line 343 (template 390). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template390
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x264c98a2c 0xc10a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x264c98a2c 0xc10a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/264c98a2c-c10a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/264c98a2c-c10a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/264c98a2c-c10a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x264c98a2c 0xc10a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template390

/-! All signed subpatterns of invasion-cover.tsv line 134 (template 181). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template181
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4ac11983e 0x2001883c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4ac11983e 0x2001883c
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ac11983e-2001883c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ac11983e-2001883c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/4ac11983e-2001883c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4ac11983e 0x2001883c)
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

end Maths.SixSpeciesClassification.Hybrid.Template181

/-! All signed subpatterns of invasion-ratios.tsv line 55 (template 514). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template514
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3241d2c68 0x10c28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3241d2c68 0x10c28
  (include_str "../../../research/six-species-classification/optional-weak/final65/3241d2c68-10c28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3241d2c68-10c28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/3241d2c68-10c28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3241d2c68 0x10c28)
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

end Maths.SixSpeciesClassification.Hybrid.Template514

/-! All signed subpatterns of invasion-cover.tsv line 133 (template 180). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template180
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x122d2943e 0x2843c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x122d2943e 0x2843c
  (include_str "../../../research/six-species-classification/optional-weak/final65/122d2943e-2843c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/122d2943e-2843c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/122d2943e-2843c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x122d2943e 0x2843c)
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

end Maths.SixSpeciesClassification.Hybrid.Template180

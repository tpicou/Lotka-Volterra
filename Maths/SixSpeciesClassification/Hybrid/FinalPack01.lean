import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 132 (template 179). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template179
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42c1b123e 0x2003023c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42c1b123e 0x2003023c
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c1b123e-2003023c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c1b123e-2003023c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42c1b123e-2003023c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42c1b123e 0x2003023c)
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

end Maths.SixSpeciesClassification.Hybrid.Template179

/-! All signed subpatterns of invasion-cover.tsv line 273 (template 320). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template320
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x2ac46083e 0x40083c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x2ac46083e 0x40083c
  (include_str "../../../research/six-species-classification/optional-weak/final65/2ac46083e-40083c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2ac46083e-40083c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/2ac46083e-40083c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x2ac46083e 0x40083c)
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

end Maths.SixSpeciesClassification.Hybrid.Template320

/-! All signed subpatterns of invasion-cover.tsv line 241 (template 288). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template288
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42e0b0b64 0x20030a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42e0b0b64 0x20030a20
  (include_str "../../../research/six-species-classification/optional-weak/final65/42e0b0b64-20030a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42e0b0b64-20030a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42e0b0b64-20030a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42e0b0b64 0x20030a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template288

/-! All signed subpatterns of invasion-cover.tsv line 147 (template 194). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template194
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x42ec42b38 0x20c00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x42ec42b38 0x20c00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/42ec42b38-20c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42ec42b38-20c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/42ec42b38-20c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x42ec42b38 0x20c00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template194

/-! All signed subpatterns of invasion-cover.tsv line 333 (template 380). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template380
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x54ac32a14 0xc20800) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x54ac32a14 0xc20800
  (include_str "../../../research/six-species-classification/optional-weak/final65/54ac32a14-c20800-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54ac32a14-c20800-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/54ac32a14-c20800-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x54ac32a14 0xc20800)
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

end Maths.SixSpeciesClassification.Hybrid.Template380

/-! All signed subpatterns of invasion-cover.tsv line 260 (template 307). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template307
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a050983e 0x40000883c) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a050983e 0x40000883c
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a050983e-40000883c-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a050983e-40000883c-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a050983e-40000883c-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a050983e 0x40000883c)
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

end Maths.SixSpeciesClassification.Hybrid.Template307

/-! All signed subpatterns of invasion-cover.tsv line 292 (template 339). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template339
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x6215a8932 0x20028830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x6215a8932 0x20028830
  (include_str "../../../research/six-species-classification/optional-weak/final65/6215a8932-20028830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6215a8932-20028830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/6215a8932-20028830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x6215a8932 0x20028830)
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

end Maths.SixSpeciesClassification.Hybrid.Template339

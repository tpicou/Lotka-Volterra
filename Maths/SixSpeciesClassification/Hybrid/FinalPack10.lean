import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 70 (template 117). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template117
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x76e418c3c 0x2c000c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x76e418c3c 0x2c000c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/76e418c3c-2c000c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/76e418c3c-2c000c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/76e418c3c-2c000c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x76e418c3c 0x2c000c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template117

/-! All signed subpatterns of invasion-cover.tsv line 170 (template 217). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template217
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x1a1d3a834 0x38810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x1a1d3a834 0x38810
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a1d3a834-38810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a1d3a834-38810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/1a1d3a834-38810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x1a1d3a834 0x38810)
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

end Maths.SixSpeciesClassification.Hybrid.Template217

/-! All signed subpatterns of invasion-cover.tsv line 152 (template 199). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template199
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x784852f28 0x810d28) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x784852f28 0x810d28
  (include_str "../../../research/six-species-classification/optional-weak/final65/784852f28-810d28-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/784852f28-810d28-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/784852f28-810d28-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x784852f28 0x810d28)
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

end Maths.SixSpeciesClassification.Hybrid.Template199

/-! All signed subpatterns of invasion-cover.tsv line 127 (template 174). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template174
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x428dc1e26 0x20c00e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x428dc1e26 0x20c00e24
  (include_str "../../../research/six-species-classification/optional-weak/final65/428dc1e26-20c00e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428dc1e26-20c00e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/428dc1e26-20c00e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x428dc1e26 0x20c00e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template174

/-! All signed subpatterns of invasion-cover.tsv line 154 (template 201). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template201
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x5a8c42d38 0x20c00938) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x5a8c42d38 0x20c00938
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a8c42d38-20c00938-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a8c42d38-20c00938-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/5a8c42d38-20c00938-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x5a8c42d38 0x20c00938)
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

end Maths.SixSpeciesClassification.Hybrid.Template201

/-! All signed subpatterns of invasion-cover.tsv line 246 (template 293). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template293
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x72a420c74 0x28020c30) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x72a420c74 0x28020c30
  (include_str "../../../research/six-species-classification/optional-weak/final65/72a420c74-28020c30-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/72a420c74-28020c30-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/72a420c74-28020c30-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x72a420c74 0x28020c30)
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

end Maths.SixSpeciesClassification.Hybrid.Template293

/-! All signed subpatterns of invasion-cover.tsv line 261 (template 308). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template308
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x722139c30 0x20028c20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x722139c30 0x20028c20
  (include_str "../../../research/six-species-classification/optional-weak/final65/722139c30-20028c20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/final65/722139c30-20028c20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/final65/722139c30-20028c20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x722139c30 0x20028c20)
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

end Maths.SixSpeciesClassification.Hybrid.Template308

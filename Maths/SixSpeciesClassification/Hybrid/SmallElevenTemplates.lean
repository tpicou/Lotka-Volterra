import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-hybrid.tsv line 26 (template 24). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template24
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x124df2f3e 0x30f08) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x124df2f3e 0x30f08
  (include_str "../../../research/six-species-classification/optional-weak/proofs/124df2f3e-30f08-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/124df2f3e-30f08-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/124df2f3e-30f08-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x124df2f3e 0x30f08)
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

end Maths.SixSpeciesClassification.Hybrid.Template24

/-! All signed subpatterns of invasion-hybrid.tsv line 47 (template 45). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template45
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c8c38f3e 0xc20820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c8c38f3e 0xc20820
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8c38f3e-c20820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8c38f3e-c20820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8c38f3e-c20820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c8c38f3e 0xc20820)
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

end Maths.SixSpeciesClassification.Hybrid.Template45

/-! All signed subpatterns of invasion-hybrid.tsv line 43 (template 41). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template41
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c249af3e 0xf20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c249af3e 0xf20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c249af3e-f20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c249af3e-f20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c249af3e-f20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c249af3e 0xf20)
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

end Maths.SixSpeciesClassification.Hybrid.Template41

/-! All signed subpatterns of invasion-hybrid.tsv line 15 (template 13). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template13
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7824bbe3e 0x20e24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7824bbe3e 0x20e24
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7824bbe3e-20e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7824bbe3e-20e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7824bbe3e-20e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7824bbe3e 0x20e24)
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

end Maths.SixSpeciesClassification.Hybrid.Template13

/-! All signed subpatterns of invasion-hybrid.tsv line 45 (template 43). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template43
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c8538f3e 0x438820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c8538f3e 0x438820
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8538f3e-438820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8538f3e-438820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c8538f3e-438820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c8538f3e 0x438820)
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

end Maths.SixSpeciesClassification.Hybrid.Template43

/-! All signed subpatterns of invasion-ratios.tsv line 369 (template 703). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template703
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c483aa3e 0x830820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c483aa3e 0x830820
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c483aa3e-830820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c483aa3e-830820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c483aa3e-830820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c483aa3e 0x830820)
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

end Maths.SixSpeciesClassification.Hybrid.Template703

/-! All signed subpatterns of invasion-cover.tsv line 19 (template 66). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template66
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22b8baf3a 0x800f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22b8baf3a 0x800f10
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22b8baf3a-800f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22b8baf3a-800f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22b8baf3a-800f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22b8baf3a 0x800f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template66

/-! All signed subpatterns of invasion-hybrid.tsv line 36 (template 34). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template34
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22f982f3e 0x800f10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22f982f3e 0x800f10
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f982f3e-800f10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f982f3e-800f10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f982f3e-800f10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22f982f3e 0x800f10)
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

end Maths.SixSpeciesClassification.Hybrid.Template34

/-! All signed subpatterns of invasion-cover.tsv line 40 (template 87). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template87
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c40b0f3e 0x30a20) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c40b0f3e 0x30a20
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c40b0f3e-30a20-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c40b0f3e-30a20-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c40b0f3e-30a20-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c40b0f3e 0x30a20)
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

end Maths.SixSpeciesClassification.Hybrid.Template87

/-! All signed subpatterns of invasion-cover.tsv line 38 (template 85). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template85
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c453a83e 0x38820) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c453a83e 0x38820
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c453a83e-38820-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c453a83e-38820-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c453a83e-38820-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c453a83e 0x38820)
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

end Maths.SixSpeciesClassification.Hybrid.Template85

/-! All signed subpatterns of invasion-cover.tsv line 50 (template 97). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template97
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x22f881e3e 0x800e14) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x22f881e3e 0x800e14
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f881e3e-800e14-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f881e3e-800e14-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/22f881e3e-800e14-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x22f881e3e 0x800e14)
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

end Maths.SixSpeciesClassification.Hybrid.Template97

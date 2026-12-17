import Maths.SixSpeciesClassification.Hybrid.OptionalLightBlocked

/-! All signed subpatterns of invasion-cover.tsv line 62 (template 109). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template109
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x705db0f14 0x830a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x705db0f14 0x830a10
  (include_str "../../../research/six-species-classification/optional-weak/proofs/705db0f14-830a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/705db0f14-830a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/705db0f14-830a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x705db0f14 0x830a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template109

/-! All signed subpatterns of invasion-cover.tsv line 64 (template 111). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template111
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x789c38f18 0xc20810) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x789c38f18 0xc20810
  (include_str "../../../research/six-species-classification/optional-weak/proofs/789c38f18-c20810-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/789c38f18-c20810-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/789c38f18-c20810-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x789c38f18 0xc20810)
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

end Maths.SixSpeciesClassification.Hybrid.Template111

/-! All signed subpatterns of invasion-ratios.tsv line 191 (template 618). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template618
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x7c2481e3e 0xe24) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x7c2481e3e 0xe24
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c2481e3e-e24-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c2481e3e-e24-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/7c2481e3e-e24-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x7c2481e3e 0xe24)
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

end Maths.SixSpeciesClassification.Hybrid.Template618

/-! All signed subpatterns of invasion-cover.tsv line 92 (template 139). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template139
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x3259b0b34 0x830a10) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x3259b0b34 0x830a10
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3259b0b34-830a10-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3259b0b34-830a10-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/3259b0b34-830a10-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x3259b0b34 0x830a10)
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

end Maths.SixSpeciesClassification.Hybrid.Template139

/-! All signed subpatterns of invasion-cover.tsv line 171 (template 218). -/
namespace Maths.SixSpeciesClassification.Hybrid.Template218
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open Maths.SixSpeciesClassification.Hybrid.OptionalLight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cycles : GraphDecision.cycleAccepts (signed 0x4a913a83c 0x20038830) = true := by
  decide +kernel

optional_light_blocked_refutation weak_refuted 0x4a913a83c 0x20038830
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4a913a83c-20038830-0/weak.cnf")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4a913a83c-20038830-0/weak.lrat")
  (include_str "../../../research/six-species-classification/optional-weak/proofs/4a913a83c-20038830-0/weak.rules")

theorem permanent_for_template {a n : Nat} (sub : Subpattern a n 0x4a913a83c 0x20038830)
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

end Maths.SixSpeciesClassification.Hybrid.Template218

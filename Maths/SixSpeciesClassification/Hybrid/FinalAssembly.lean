import Maths.SixSpeciesClassification.Hybrid.FinalTemplates
import Maths.SixSpeciesClassification.Hybrid.ProgressSlim

namespace Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open All (rows)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The six-species equivalence, including positive global existence. -/
theorem classification : Classification :=
  ProgressSlim.classification_of_templates FinalTemplates.proved

theorem criterion_suffices : CriterionSuffices :=
  fun A hn h => (ecological_iff_common A).mp ((classification A hn).2 h)

theorem edge_deletion {A B : Interaction}
    (ha : ∀ i, A i i < 0) (hb : ∀ i, B i i < 0)
    (sub : ∀ i j, i ≠ j → (0 < B i j → 0 < A i j) ∧ (B i j < 0 → A i j < 0))
    (hp : EcologicalPermanence A) : EcologicalPermanence B :=
  edge_deletion_of_classification classification ha hb sub hp

/-- Restore the earlier sections, the shared 38 templates and the pilot. -/
theorem required : Templates.Required :=
  Assembly.required Assembly.selected_templates <|
  FirstStrongSix.extend_other <|
  NextStrongEleven.extend_other <|
  StrongEightLink.extend_other <|
  StrongNextEightLink.extend_other <|
  SmallElevenLink.extend_other <|
  YieldSixLink.extend_other <|
  YieldFiveLink.extend_other <|
  YieldThreeLink.extend_other <|
  YieldEightLink.extend_other <|
  YieldTrioLink.extend_other <|
  YieldPlacesLink.extend_other <|
  YieldPairLink.extend_other <|
  YieldTwinLink.extend_other <|
  YieldSlimLink.extend_other FinalTemplates.proved

/-- All 551 templates, including every signed subpattern under arbitrary relabeling. -/
theorem end_to_end (j : Fin 551)
    {a n : ℕ} (sub : Optional.Subpattern a n (Templates.template j).1 (Templates.template j).2)
    (B : Interaction) (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  Optional.permanent_of_relabel sub (required j).1 (required j).2 B σ signs

/-- All 1819 ordered template placements. -/
theorem valid_rows (i : ℕ) (lo : 946 ≤ i) (hi : i < 2765) : ValidRow (row rows i) :=
  Templates.template_rows required i lo hi

open Lean Elab Command in
run_cmd do
  for decl in #[``classification, ``criterion_suffices, ``edge_deletion, ``required, ``end_to_end, ``valid_rows] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.FinalAssembly

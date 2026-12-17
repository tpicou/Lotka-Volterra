import Maths.SixSpeciesClassification.Hybrid.ProgressEightEleven
import Maths.SixSpeciesClassification.Hybrid.EightEnd43
import Maths.SixSpeciesClassification.Hybrid.EightEnd72
import Maths.SixSpeciesClassification.Hybrid.EightEnd67

/-! Discharge all three wall inputs and transport qualitative permanence
to the eleven signed assignments and their relabelings. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key PermanentKey)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem EightPortfolio.all_required :
    ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt) := by
  intro pt
  cases pt with
  | p43 => exact EightTrace43.required
  | p72 => exact EightTrace72.required
  | p67 => exact EightTrace67.required

namespace Coverage.EightEleven

theorem resolved : Extra.Resolves keys :=
  resolved_of_required EightPortfolio.all_required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  permanent_of_required EightPortfolio.all_required A member

theorem eleven :
    keys.length = 11 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨checked.1,checked.2,distinct_orbits.2.2.1,orbit_unique,end_to_end⟩

end Coverage.EightEleven

namespace Coverage.EightComplete

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ ProgressEightEleven.pending, PermanentKey k :=
  ProgressEightEleven.required_iff_pending EightPortfolio.all_required

theorem classification_of_pending
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (points : ∀ k ∈ ProgressEightEleven.pending, PermanentKey k) :
    Classification :=
  ProgressEightEleven.classification_of_pending EightPortfolio.all_required other points

theorem classification_of_groups
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (additional : ∀ k ∈ ProgressEightEleven.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ CBCohort.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ Outer66.panelB, WallInput.Required k) :
    Classification :=
  ProgressEightEleven.classification_of_groups EightPortfolio.all_required
    other additional cohort determinants outside

end Coverage.EightComplete

open Lean Elab Command in
run_cmd do
  for decl in #[``EightPortfolio.all_required, ``Coverage.EightEleven.resolved, ``Coverage.EightEleven.end_to_end, ``Coverage.EightEleven.eleven, ``Coverage.EightComplete.required_iff_pending, ``Coverage.EightComplete.classification_of_pending, ``Coverage.EightComplete.classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid

import Maths.SixSpeciesClassification.Hybrid.ProgressShared
import Maths.SixSpeciesClassification.Hybrid.LastThreePoints
import Maths.SixSpeciesClassification.Hybrid.LastThreeEnd212
import Maths.SixSpeciesClassification.Hybrid.LastThreeEnd680
import Maths.SixSpeciesClassification.Hybrid.LastThreeEnd682

/-! Unconditional transfer of the three guarded templates to eight signed
orbits. The final two implications retain the outstanding strong obligations. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.GuardedEight
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Points (Key PermanentKey)
open LastThreePoints (keys pending remaining)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  LastThreePoints.resolved LastThree.Masks.Trace212.excludes
    LastThree.Masks.Trace680.excludes LastThree.Masks.Trace682.excludes

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem eight :
    keys.length = 8 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  LastThreePoints.eight LastThree.Masks.Trace212.excludes
    LastThree.Masks.Trace680.excludes LastThree.Masks.Trace682.excludes

theorem required_iff_pending : Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  LastThreePoints.required_iff_pending LastThree.Masks.Trace212.excludes
    LastThree.Masks.Trace680.excludes LastThree.Masks.Trace682.excludes

theorem remaining_iff : Extra.Resolves Outer66.remaining ↔ Extra.Resolves remaining :=
  LastThreePoints.remaining_iff LastThree.Masks.Trace212.excludes
    LastThree.Masks.Trace680.excludes LastThree.Masks.Trace682.excludes

theorem classification_of_pending
    (other : Assembly.Checked Assembly.otherIndices)
    (points : ∀ k ∈ pending, PermanentKey k) :
    Classification :=
  ProgressShared.classification_of_pending other
    (ProgressPair.required_iff_pending.mp (required_iff_pending.mpr points))

theorem classification_of_groups
    (other : Assembly.Checked Assembly.otherIndices)
    (additional : ∀ k ∈ ProgressPair.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k)
    (rest : Extra.Resolves remaining) :
    Classification :=
  ProgressShared.classification_of_groups other additional cohort determinants
    outside (remaining_iff.mpr rest)

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``eight, ``required_iff_pending, ``remaining_iff,
      ``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.GuardedEight

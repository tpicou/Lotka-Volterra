import Maths.SixSpeciesClassification.Hybrid.ProgressDriver
import Maths.SixSpeciesClassification.Hybrid.ExtendedCohort

/-! Apply the eight extra keys to the remaining point obligations. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressExtraBE
open Points (Key PermanentKey)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def pending := ProgressDriver.pending \ ExtendedCohort.additions.toFinset

theorem separate : ∀ k ∈ ExtendedCohort.additions, k ∉ Wall1347.keys ∧
    k ∉ WallExtra16.keys ∧ k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys ∧
    k ∉ Wall1435Keys.keys ∧ k ∉ WallPair.keys ∧ k ∉ LastThreePoints.keys ∧
    k ∉ DriverSeven.keys := by decide +kernel

theorem subset : ExtendedCohort.additions.toFinset ⊆ ProgressDriver.pending := by
  intro k hk
  have fresh := ExtendedCohort.subset_remainder hk
  obtain ⟨earlier,old⟩ := Finset.mem_sdiff.mp fresh
  obtain ⟨early,skip⟩ := Finset.mem_sdiff.mp earlier
  have prior : k ∈ Progress030.pending :=
    Finset.mem_sdiff.mpr ⟨Progress030.cohort_subset early,skip⟩
  obtain ⟨a,b,c,d,e,f,g,h⟩ := separate k (List.mem_toFinset.mp hk)
  have x : k ∈ Progress1347.pending :=
    Finset.mem_sdiff.mpr ⟨prior,fun hm => a (List.mem_toFinset.mp hm)⟩
  have y : k ∈ Progress159.pending :=
    Finset.mem_sdiff.mpr ⟨x,fun hm => b (List.mem_toFinset.mp hm)⟩
  have z : k ∈ ProgressTrio.pending :=
    Finset.mem_sdiff.mpr ⟨y,fun hm => c (List.mem_toFinset.mp hm)⟩
  have j : k ∈ Progress2028.pending :=
    Finset.mem_sdiff.mpr ⟨z,fun hm => d (List.mem_toFinset.mp hm)⟩
  have t : k ∈ Progress1435.pending :=
    Finset.mem_sdiff.mpr ⟨j,fun hm => e (List.mem_toFinset.mp hm)⟩
  have u : k ∈ ProgressPair.pending :=
    Finset.mem_sdiff.mpr ⟨t,fun hm => f (List.mem_toFinset.mp hm)⟩
  have v : k ∈ LastThreePoints.pending :=
    Finset.mem_sdiff.mpr ⟨u,fun hm => g (List.mem_toFinset.mp hm)⟩
  have last : k ∈ DriverSeven.pending := Finset.mem_sdiff.mpr ⟨v,fun hm => h (List.mem_toFinset.mp hm)⟩
  exact Finset.mem_sdiff.mpr ⟨last,old⟩

theorem pending_count : pending.card = 910 := by
  rw [pending,Finset.card_sdiff_of_subset subset,ProgressDriver.pending_count,
    List.toFinset_card_of_nodup ExtendedCohort.fresh.2.1,ExtendedCohort.fresh.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k :=
  ProgressDriver.required_iff_pending.trans (ExtendedCohort.remove_additions ProgressDriver.pending)

theorem classification_of_pending
    (other : Assembly.Checked FirstStrongSix.otherLeft)
    (points : ∀ k ∈ pending, PermanentKey k) :
    Classification :=
  ProgressDriver.classification_of_pending other
    ((ExtendedCohort.remove_additions ProgressDriver.pending).mpr points)

theorem classification_of_groups
    (other : Assembly.Checked FirstStrongSix.otherLeft)
    (additional : ∀ k ∈ DriverSeven.extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ ExtendedCohort.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k) :
    Classification :=
  ProgressDriver.classification_of_groups other additional
    (ExtendedCohort.cohort_iff.mpr cohort) determinants outside

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``separate, ``subset, ``pending_count, ``required_iff_pending, ``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressExtraBE

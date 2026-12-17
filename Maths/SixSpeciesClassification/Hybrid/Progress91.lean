import Maths.SixSpeciesClassification.Hybrid.EightComplete
import Maths.SixSpeciesClassification.Hybrid.Portfolio91Cohort

/-! Remove exactly six newly resolved signed keys after the first three
eight-face applications. Three are in the additional list and three
are in the 680-key cohort. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Progress91
open Points (Key PermanentKey)
open Portfolio91Keys (keys extra checked split_keys)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def added : Finset Key := keys.toFinset
def pending := ProgressEightEleven.pending \ added
def extraLeft := ProgressEightEleven.extraLeft \ extra.toFinset

theorem added_count : added.card = 6 :=
  (List.toFinset_card_of_nodup checked.2).trans checked.1

theorem extra_status : ∀ k ∈ extra, k ∈ Extra.splitRows ∧
    k ∉ ExtraWeak11.keys ∧ k ∉ WallExtra16.keys ∧ k ∉ ProgressTrio.extraKeys ∧
    k ∉ Wall2028Keys.extraKeys ∧ k ∉ Wall421Keys.extraKeys ∧ k ∉ DriverSeven.extra := by
  decide +kernel

theorem extra_fresh : extra.toFinset ⊆ Progress2028.extraLeft := by
  intro k hk
  obtain ⟨inside,old,prior,trio,prev,_,_⟩ := extra_status k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside,fun h => old (List.mem_toFinset.mp h)⟩,
    fun h => prior (List.mem_toFinset.mp h)⟩,fun h => trio (List.mem_toFinset.mp h)⟩,
    fun h => prev (List.mem_toFinset.mp h)⟩

theorem extra_before : extra.toFinset ⊆ DriverSeven.extraLeft := by
  intro k hk
  obtain ⟨_,_,_,_,_,pair,driver⟩ := extra_status k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨extra_fresh hk,fun h => pair (List.mem_toFinset.mp h)⟩,
    fun h => driver (List.mem_toFinset.mp h)⟩

theorem extra_separate : ∀ k ∈ extra, k ∉ EightEleven.extra ∧ k ∉ CertificateOrbits.keys := by
  decide +kernel

theorem extra_subset : extra.toFinset ⊆ ProgressEightEleven.extraLeft := by
  intro k hk
  exact Finset.mem_sdiff.mpr ⟨extra_before hk,fun h =>
    (extra_separate k (List.mem_toFinset.mp hk)).1 (List.mem_toFinset.mp h)⟩

theorem extra_count : extraLeft.card = 403 := by
  rw [extraLeft,Finset.card_sdiff_of_subset extra_subset,ProgressEightEleven.extra_count,
    List.toFinset_card_of_nodup split_keys.2.2.2.2,split_keys.2.2.2.1]

theorem earlier : added ⊆ Progress159.pending := by
  intro k hk
  rcases split_keys.1 k (List.mem_toFinset.mp hk) with co | add
  · have fresh := Portfolio91Cohort.subset_remainder (List.mem_toFinset.mpr co)
    obtain ⟨afterCB,_⟩ := Finset.mem_sdiff.mp fresh
    obtain ⟨afterIsolated,_⟩ := Finset.mem_sdiff.mp afterCB
    obtain ⟨afterBE,_⟩ := Finset.mem_sdiff.mp afterIsolated
    obtain ⟨after060,_⟩ := Finset.mem_sdiff.mp afterBE
    obtain ⟨early,skip⟩ := Finset.mem_sdiff.mp after060
    have prior : k ∈ Progress030.pending :=
      Finset.mem_sdiff.mpr ⟨Progress030.cohort_subset early,skip⟩
    have apart : ∀ v ∈ Portfolio91Keys.cohort, v ∉ Wall1347.keys ∧ v ∉ WallExtra16.keys := by
      decide +kernel
    obtain ⟨one,two⟩ := apart k co
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨prior,fun h =>
      one (List.mem_toFinset.mp h)⟩,fun h => two (List.mem_toFinset.mp h)⟩
  · have old := (Finset.mem_sdiff.mp (extra_fresh (List.mem_toFinset.mpr add))).1
    obtain ⟨ins,notOld⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp old).1
    exact Finset.mem_sdiff.mpr ⟨Progress159.extra_subset ins,notOld⟩

theorem separate : ∀ k ∈ keys,
    k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys ∧ k ∉ Wall1435Keys.keys ∧
    k ∉ WallPair.keys ∧ k ∉ LastThreePoints.keys ∧ k ∉ DriverSeven.keys ∧
    k ∉ Progress060.additions ∧ k ∉ ExtendedCohort.additions ∧
    k ∉ IsolatedCohort.additions ∧ k ∉ CBCohort.additions ∧ k ∉ EightEleven.keys := by decide +kernel

theorem subset : added ⊆ ProgressEightEleven.pending := by
  intro k hk
  obtain ⟨a,b,c,d,e,f,g,h,i,j,m⟩ := separate k (List.mem_toFinset.mp hk)
  have x : k ∈ ProgressTrio.pending :=
    Finset.mem_sdiff.mpr ⟨earlier hk,fun hm => a (List.mem_toFinset.mp hm)⟩
  have y : k ∈ Progress2028.pending :=
    Finset.mem_sdiff.mpr ⟨x,fun hm => b (List.mem_toFinset.mp hm)⟩
  have z : k ∈ Progress1435.pending :=
    Finset.mem_sdiff.mpr ⟨y,fun hm => c (List.mem_toFinset.mp hm)⟩
  have u : k ∈ ProgressPair.pending :=
    Finset.mem_sdiff.mpr ⟨z,fun hm => d (List.mem_toFinset.mp hm)⟩
  have v : k ∈ LastThreePoints.pending :=
    Finset.mem_sdiff.mpr ⟨u,fun hm => e (List.mem_toFinset.mp hm)⟩
  have p : k ∈ DriverSeven.pending :=
    Finset.mem_sdiff.mpr ⟨v,fun hm => f (List.mem_toFinset.mp hm)⟩
  have q : k ∈ ProgressDriver.pending :=
    Finset.mem_sdiff.mpr ⟨p,fun hm => g (List.mem_toFinset.mp hm)⟩
  have r : k ∈ ProgressExtraBE.pending :=
    Finset.mem_sdiff.mpr ⟨q,fun hm => h (List.mem_toFinset.mp hm)⟩
  have s : k ∈ ProgressIsolated.pending :=
    Finset.mem_sdiff.mpr ⟨r,fun hm => i (List.mem_toFinset.mp hm)⟩
  have t : k ∈ ProgressCB.pending :=
    Finset.mem_sdiff.mpr ⟨s,fun hm => j (List.mem_toFinset.mp hm)⟩
  exact Finset.mem_sdiff.mpr ⟨t,fun hm => m (List.mem_toFinset.mp hm)⟩

theorem pending_count : pending.card = 878 := by
  rw [pending,Finset.card_sdiff_of_subset subset,ProgressEightEleven.pending_count,added_count]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [EightComplete.required_iff_pending]
  constructor
  · exact fun r k hk => r k (Finset.mem_sdiff.mp hk).1
  · intro r k hk
    by_cases mem : k ∈ added
    · exact Portfolio91Keys.resolved k (List.mem_toFinset.mp mem)
    exact r k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem classification_of_pending
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (points : ∀ k ∈ pending, PermanentKey k) :
    Classification :=
  EightComplete.classification_of_pending other
    (EightComplete.required_iff_pending.mp (required_iff_pending.mpr points))

theorem classification_of_groups
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Portfolio91Cohort.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ Outer66.panelB, WallInput.Required k) :
    Classification := by
  refine EightComplete.classification_of_groups other ?_ (Portfolio91Cohort.cohort_iff.mpr cohort)
    determinants outside
  intro k hk
  by_cases mem : k ∈ extra.toFinset
  · exact Portfolio91Keys.resolved k (split_keys.2.2.1 k (List.mem_toFinset.mp mem))
  exact additional k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count, ``extra_status, ``extra_fresh, ``extra_before, ``extra_separate, ``extra_subset, ``extra_count, ``earlier, ``separate, ``subset, ``pending_count, ``required_iff_pending, ``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Progress91

import Maths.SixSpeciesClassification.Hybrid.ProgressCB
import Maths.SixSpeciesClassification.Hybrid.EightEleven

/-! Conditional reduction at 43, 72 and 67. All three wall input
proofs are required for either classification theorem below. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressEightEleven
open Points (Key PermanentKey)
open EightEleven (templates keys extra aligned checked)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def added : Finset Key := keys.toFinset
def pending := ProgressCB.pending \ added
def extraLeft := DriverSeven.extraLeft \ extra.toFinset

theorem added_count : added.card = 11 :=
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

theorem extra_subset : extra.toFinset ⊆ DriverSeven.extraLeft := by
  intro k hk
  obtain ⟨_,_,_,_,_,pair,driver⟩ := extra_status k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨extra_fresh hk,fun h => pair (List.mem_toFinset.mp h)⟩,
    fun h => driver (List.mem_toFinset.mp h)⟩

theorem extra_count : extraLeft.card = 406 := by
  rw [extraLeft,Finset.card_sdiff_of_subset extra_subset,DriverSeven.extra_count,
    List.toFinset_card_of_nodup aligned.2.2.2.2,aligned.2.2.2.1]

theorem earlier : added ⊆ Progress159.pending := by
  intro k hk
  have h : k ∈ keys := List.mem_toFinset.mp hk
  rw [aligned.1] at h
  rcases List.mem_append.mp h with l|r
  · have incl : ∀ j ∈ EightEleven.outside, j ∈ Portfolio2028.remaining := by decide +kernel
    exact Progress1435.earlier (List.mem_toFinset.mpr (incl k l))
  · have old := (Finset.mem_sdiff.mp (extra_fresh (List.mem_toFinset.mpr r))).1
    obtain ⟨ins,notOld⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp old).1
    exact Finset.mem_sdiff.mpr ⟨Progress159.extra_subset ins,notOld⟩

theorem separate : ∀ k ∈ keys,
    k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys ∧ k ∉ Wall1435Keys.keys ∧
    k ∉ WallPair.keys ∧ k ∉ LastThreePoints.keys ∧ k ∉ DriverSeven.keys ∧
    k ∉ Progress060.additions ∧ k ∉ ExtendedCohort.additions ∧
    k ∉ IsolatedCohort.additions ∧ k ∉ CBCohort.additions := by decide +kernel

theorem subset : added ⊆ ProgressCB.pending := by
  intro k hk
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := separate k (List.mem_toFinset.mp hk)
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
  exact Finset.mem_sdiff.mpr ⟨s,fun hm => j (List.mem_toFinset.mp hm)⟩

theorem pending_count : pending.card = 884 := by
  rw [pending,Finset.card_sdiff_of_subset subset,ProgressCB.pending_count,added_count]

theorem outer_exact : ProgressPair.outer = templates ++ Outer66.panelB := by decide +kernel

theorem outer_count : Outer66.panelB.length = 8 ∧ Outer66.panelB.Nodup := by decide +kernel

theorem required_iff_pending
    (supplied : ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt)) :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [ProgressCB.required_iff_pending]
  constructor
  · exact fun r k hk => r k (Finset.mem_sdiff.mp hk).1
  · intro r k hk
    by_cases mem : k ∈ added
    · exact EightEleven.resolved_of_required supplied k (List.mem_toFinset.mp mem)
    exact r k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem classification_of_pending
    (supplied : ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt))
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (points : ∀ k ∈ pending, PermanentKey k) :
    Classification :=
  ProgressCB.classification_of_pending other
    (ProgressCB.required_iff_pending.mp ((required_iff_pending supplied).mpr points))

theorem classification_of_groups
    (supplied : ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt))
    (other : Assembly.Checked NextStrongEleven.otherLeft)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ CBCohort.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ Outer66.panelB, WallInput.Required k) :
    Classification := by
  refine ProgressCB.classification_of_groups other ?_ cohort determinants ?_
  · intro k hk
    by_cases mem : k ∈ extra.toFinset
    · apply EightEleven.resolved_of_required supplied
      rw [aligned.1]
      exact List.mem_append.mpr (.inr (List.mem_toFinset.mp mem))
    exact additional k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)
  · intro k hk
    rw [outer_exact] at hk
    exact (List.mem_append.mp hk).elim (EightEleven.inputs supplied k) (outside k)

open Lean Elab Command in
run_cmd do
  for decl in #[``added_count, ``extra_status, ``extra_fresh, ``extra_subset, ``extra_count, ``earlier, ``separate, ``subset, ``pending_count, ``outer_exact, ``outer_count, ``required_iff_pending, ``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ProgressEightEleven

import Maths.SixSpeciesClassification.Hybrid.GuardedEight
import Maths.SixSpeciesClassification.Hybrid.ProgressFirstSix
import Maths.SixSpeciesClassification.Hybrid.DriverEnd532
import Maths.SixSpeciesClassification.Hybrid.DriverEnd534
import Maths.SixSpeciesClassification.Hybrid.DriverEnd208

/-! Five keys left from the outside group, and two newly matched
keys in the larger residual set. Every assignment uses both masks. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.DriverSeven
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key PermanentKey representative)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def templates : List Key := [(0x7e6150810,0x4c0050000), (0x6a6950810,0x480850000), (0x7a58a0410,0x580880010)]

def rows : List (Key × OptionalPilot.Row) :=
  [ ((0x7a58a0410,0x580880010),⟨(0x7a58a0410,0x580880010),0x7a58a0410,0x580880010,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x7e6150810,0x4c0050000),⟨(0x6e6150810,0x4c0050000),0x6e6150810,0x4c0050000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x7e6150810,0x4c0050000),⟨(0x7a6150810,0x480050000),0x7a6150810,0x480050000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x7e6150810,0x4c0050000),⟨(0x7e6150810,0x4c0050000),0x7e6150810,0x4c0050000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x6a6950810,0x480850000),⟨(0x6a6950810,0x480850000),0x6a6950810,0x480850000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x7e6150810,0x4c0050000),⟨(0x76c420402,0x500400002),0x7a6050810,0x480050000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩),
    ((0x7e6150810,0x4c0050000),⟨(0x7ec420402,0x580400002),0x7e6050810,0x4c0050000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩) ]

def keys : List Key := rows.map fun p => p.2.key

def extra : List Key := [(0x76c420402,0x500400002), (0x7ec420402,0x580400002)]

theorem templates_aligned : templates = [representative 532, representative 534, representative 208] := by decide +kernel

theorem aligned : keys = LastThreePoints.remaining ++ extra ∧ extra = [representative 203, representative 204] ∧ extra.length = 2 ∧ extra.Nodup := by decide +kernel

theorem checked : keys.length = 7 ∧ keys.Nodup := by decide +kernel

theorem assignments : rows.all (WallOptional.check templates) = true := by decide +kernel

theorem cycles : ∀ k ∈ templates, GraphDecision.cycleAccepts (signed k.1 k.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 7 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

theorem resolved : Extra.Resolves keys := by
  apply Outer66.of_rows assignments cycles
  intro k hk
  simp only [templates, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact LastThree.Masks.Trace532.excludes
  · exact LastThree.Masks.Trace534.excludes
  · exact LastThree.Masks.Trace208.excludes

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem seven :
    keys.length = 7 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨checked.1,checked.2,distinct_orbits.2.2.1,orbit_unique,end_to_end⟩

theorem last_five : Extra.Resolves LastThreePoints.remaining := by
  intro k hk
  apply resolved
  rw [aligned.1]
  exact List.mem_append.mpr (.inl hk)

theorem outside_ten : Extra.Resolves Outer66.remaining :=
  GuardedEight.remaining_iff.mpr last_five

def added : Finset Key := keys.toFinset
def pending : Finset Key := LastThreePoints.pending \ added
def extraLeft : Finset Key := ProgressPair.extraLeft \ extra.toFinset

theorem added_count : added.card = 7 :=
  (List.toFinset_card_of_nodup checked.2).trans checked.1

theorem separate : ∀ k ∈ keys, k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys ∧
    k ∉ Wall1435Keys.keys ∧ k ∉ WallPair.keys ∧ k ∉ LastThreePoints.keys := by
  decide +kernel
theorem extra_status : ∀ k ∈ extra, k ∈ Extra.splitRows ∧
    k ∉ ExtraWeak11.keys ∧ k ∉ WallExtra16.keys ∧ k ∉ ProgressTrio.extraKeys ∧
    k ∉ Wall2028Keys.extraKeys := by
  decide +kernel

theorem extra_fresh : extra.toFinset ⊆ Progress2028.extraLeft := by
  intro k hk
  obtain ⟨inside,old,prior,trio,prev⟩ := extra_status k (List.mem_toFinset.mp hk)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr inside,fun h => old (List.mem_toFinset.mp h)⟩,
    fun h => prior (List.mem_toFinset.mp h)⟩,fun h => trio (List.mem_toFinset.mp h)⟩,
    fun h => prev (List.mem_toFinset.mp h)⟩

theorem extra_subset : extra.toFinset ⊆ ProgressPair.extraLeft := by
  intro k hk
  refine Finset.mem_sdiff.mpr ⟨extra_fresh hk,fun h => ?_⟩
  have mem : k ∈ keys := by
    rw [aligned.1]
    exact List.mem_append.mpr (.inr (List.mem_toFinset.mp hk))
  apply (separate k mem).2.2.2.1
  rw [WallPair.split]
  exact List.mem_append.mpr (.inr (List.mem_toFinset.mp h))

theorem added_subset : added ⊆ LastThreePoints.pending := by
  intro k hk
  have h : k ∈ keys := List.mem_toFinset.mp hk
  obtain ⟨a,b,c,d,e⟩ := separate k h
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,fun hm => a (List.mem_toFinset.mp hm)⟩,
    fun hm => b (List.mem_toFinset.mp hm)⟩,fun hm => c (List.mem_toFinset.mp hm)⟩,
    fun hm => d (List.mem_toFinset.mp hm)⟩,fun hm => e (List.mem_toFinset.mp hm)⟩
  rw [aligned.1] at h
  rcases List.mem_append.mp h with l|r
  · have incl : ∀ j ∈ LastThreePoints.remaining, j ∈ Portfolio2028.remaining := by decide +kernel
    exact Progress1435.earlier (List.mem_toFinset.mpr (incl k l))
  · have old := (Finset.mem_sdiff.mp (extra_fresh (List.mem_toFinset.mpr r))).1
    obtain ⟨ins,notOld⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp old).1
    exact Finset.mem_sdiff.mpr ⟨Progress159.extra_subset ins,notOld⟩

theorem pending_count : pending.card = 920 := by
  rw [pending,Finset.card_sdiff_of_subset added_subset,LastThreePoints.pending_count,added_count]

theorem extra_count : extraLeft.card = 408 := by
  rw [extraLeft,Finset.card_sdiff_of_subset extra_subset,ProgressPair.extra_count,
    List.toFinset_card_of_nodup aligned.2.2.2,aligned.2.2.1]

theorem required_iff_pending :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [GuardedEight.required_iff_pending]
  constructor
  · exact fun r k hk => r k (Finset.mem_sdiff.mp hk).1
  · intro r k hk
    by_cases mem : k ∈ added
    · exact resolved k (List.mem_toFinset.mp mem)
    exact r k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem classification_of_pending
    (other : Assembly.Checked FirstStrongSix.otherLeft)
    (points : ∀ k ∈ pending, PermanentKey k) :
    Classification :=
  ProgressFirstSix.classification_of_pending other
    (GuardedEight.required_iff_pending.mp (required_iff_pending.mpr points))

theorem classification_of_groups
    (other : Assembly.Checked FirstStrongSix.otherLeft)
    (additional : ∀ k ∈ extraLeft, PermanentKey k)
    (cohort : ∀ k ∈ Progress030.rest, PermanentKey k)
    (determinants : ∀ k ∈ ProgressTrio.panel, WallOptional.Excludes k)
    (outside : ∀ k ∈ ProgressPair.outer, WallInput.Required k) :
    Classification := by
  refine ProgressFirstSix.classification_of_groups other ?_ cohort determinants outside last_five
  intro k hk
  by_cases mem : k ∈ extra.toFinset
  · apply resolved
    rw [aligned.1]
    exact List.mem_append.mpr (.inr (List.mem_toFinset.mp mem))
  exact additional k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``templates_aligned, ``aligned, ``checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved, ``end_to_end, ``seven, ``last_five, ``outside_ten, ``added_count, ``separate, ``extra_status, ``extra_fresh, ``extra_subset, ``added_subset, ``pending_count, ``extra_count, ``required_iff_pending, ``classification_of_pending, ``classification_of_groups] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.DriverSeven

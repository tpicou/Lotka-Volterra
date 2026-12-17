import Maths.SixSpeciesClassification.Hybrid.ProgressPair

/-! The three point obligations in next10/remaining3.tsv. The arithmetic
inputs remain explicit. Nothing in this file proves these inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.LastThreePoints
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key PermanentKey representative)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def templates : List Key :=
  [(0x5aac21810,0x480421000),
   (0x4e91a8810,0x21100800),
   (0x6a3918810,0x480900010)]

def rows : List (Key × OptionalPilot.Row) :=
  [ ((0x5aac21810,0x480421000),⟨(0x5a8c21810,0x480421000),0x5a8c21810,0x480421000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5aac21810,0x480421000),⟨(0x726860410,0x500840400),0x5aa421810,0x480421000,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩),
    ((0x5aac21810,0x480421000),⟨(0x5aac21810,0x480421000),0x5aac21810,0x480421000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x4e91a8810,0x21100800),⟨(0x5aa160420,0x22060000),0x4e91a0810,0x21100800,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩),
    ((0x4e91a8810,0x21100800),⟨(0x4e91a8810,0x21100800),0x4e91a8810,0x21100800,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x4e91a8810,0x21100800),⟨(0x662198420,0x440100400),0x4a91a8810,0x21100800,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩),
    ((0x6a3918810,0x480900010),⟨(0x662918420,0x440900400),0x6a1918810,0x480900010,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩),
    ((0x6a3918810,0x480900010),⟨(0x6a3918810,0x480900010),0x6a3918810,0x480900010,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩) ]

def keys : List Key := rows.map fun p => p.2.key

theorem templates_aligned :
    templates = [representative 212, representative 680, representative 682] := by
  decide +kernel

theorem aligned :
    keys = [representative 198, representative 206, representative 212,
      representative 467, representative 680, representative 1050,
      representative 591, representative 682] := by decide +kernel

theorem checked : keys.length = 8 ∧ keys.Nodup := by decide +kernel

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
    keys.length = 8 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

theorem resolved
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010)) :
    Extra.Resolves keys := by
  apply Outer66.of_rows assignments cycles
  intro k hk
  simp only [templates, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact h212
  · exact h680
  · exact h682

theorem end_to_end
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010))
    (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved h212 h680 h682 k hk _ signs)

theorem eight
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010)) :
    keys.length = 8 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨checked.1,checked.2,distinct_orbits.2.2.1,orbit_unique,end_to_end h212 h680 h682⟩

def remaining : List Key := Outer66.remaining.filter fun k => decide (k ∉ keys)

theorem remaining_count : Outer66.remaining.length = 10 ∧ remaining.length = 5 ∧
    remaining.Nodup ∧ remaining = [representative 208, representative 530, representative 531,
      representative 532, representative 534] := by decide +kernel

theorem included : ∀ k ∈ keys, k ∈ Portfolio2028.remaining := by decide +kernel

theorem original_five :
    Outer66.remaining.filter (fun k => decide (k ∈ keys)) =
      [representative 206, representative 212, representative 467,
        representative 680, representative 682] := by decide +kernel

theorem remaining_iff
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010)) :
    Extra.Resolves Outer66.remaining ↔ Extra.Resolves remaining := by
  constructor
  · exact fun r k hk => r k (List.mem_filter.mp hk).1
  · intro r k hk
    by_cases h : k ∈ keys
    · exact resolved h212 h680 h682 k h
    exact r k (List.mem_filter.mpr ⟨hk,decide_eq_true h⟩)

def added : Finset Key := keys.toFinset
def pending : Finset Key := ProgressPair.pending \ added

theorem added_count : added.card = 8 :=
  (List.toFinset_card_of_nodup checked.2).trans checked.1

theorem separate : ∀ k ∈ keys, k ∉ WallTrioKeys.keys ∧ k ∉ Wall2028Keys.keys ∧
    k ∉ Wall1435Keys.keys ∧ k ∉ WallPair.keys := by
  decide +kernel

theorem added_subset : added ⊆ ProgressPair.pending := by
  intro k hk
  have h : k ∈ keys := List.mem_toFinset.mp hk
  have hrem := included k h
  obtain ⟨a,b,c,d⟩ := separate k h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Progress1435.earlier (List.mem_toFinset.mpr hrem),
      fun hm => a (List.mem_toFinset.mp hm)⟩,fun hm => b (List.mem_toFinset.mp hm)⟩,
    fun hm => c (List.mem_toFinset.mp hm)⟩,fun hm => d (List.mem_toFinset.mp hm)⟩

theorem pending_count : pending.card = 927 := by
  rw [pending,Finset.card_sdiff_of_subset added_subset,ProgressPair.pending_count,added_count]

theorem required_iff_pending
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010)) :
    Points.Required ↔ ∀ k ∈ pending, PermanentKey k := by
  rw [ProgressPair.required_iff_pending]
  constructor
  · exact fun r k hk => r k (Finset.mem_sdiff.mp hk).1
  · intro r k hk
    by_cases mem : k ∈ added
    · exact resolved h212 h680 h682 k (List.mem_toFinset.mp mem)
    exact r k (Finset.mem_sdiff.mpr ⟨hk,mem⟩)

theorem extend_pending
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010))
    (r : ∀ k ∈ pending, PermanentKey k) :
    ∀ k ∈ ProgressPair.pending, PermanentKey k :=
  ProgressPair.required_iff_pending.mp ((required_iff_pending h212 h680 h682).mpr r)

theorem extend_remaining
    (h212 : WallInput.Required (0x5aac21810,0x480421000))
    (h680 : WallInput.Required (0x4e91a8810,0x21100800))
    (h682 : WallInput.Required (0x6a3918810,0x480900010))
    (r : Extra.Resolves remaining) : Extra.Resolves Outer66.remaining :=
  (remaining_iff h212 h680 h682).mpr r

open Lean Elab Command in
run_cmd do
  for decl in #[``templates_aligned, ``aligned, ``checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved, ``end_to_end, ``eight, ``original_five, ``remaining_count, ``included, ``remaining_iff, ``added_count, ``separate, ``added_subset, ``pending_count, ``required_iff_pending, ``extend_pending, ``extend_remaining] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.LastThreePoints

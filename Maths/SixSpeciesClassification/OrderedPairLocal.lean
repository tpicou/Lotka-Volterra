import Maths.SixSpeciesClassification.JointCriterion
import Maths.SixSpeciesClassification.OrderedPairData

/-! Overlap causes no ambiguity for these two keys. Take a single agreeing
record and bound every occupied support by the union of all scopes
compatible with it. The only signs used are those of the original record. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.OrderedPair
open Maths.Counterexample CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)
open RelayChain.Obstructions (Admissible)

def enlarge (e : Entry) (d : Record) : Record :=
  let ds := e.records.filter fun t =>
    decide (d.high &&& t.low = 0 ∧ t.high &&& d.low = 0)
  ⟨(combine ds).scope,d.high,d.low⟩

def Batch.checked (b : Batch) : Bool :=
  b.work.all fun a => a.2.valid (enlarge b.entry a.1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem inventory : entries.map Entry.key = [(0x7238b0210,0x221020200),
    (0x7638b0210,0x221020200)] ∧ entries.map (fun e => e.records.length) = [15,23] ∧
    entries.all Entry.valid = true ∧ batches.all Batch.checked = true := by
  decide +kernel

variable {e : Entry} {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State}

private theorem signs_of_member (he : e ∈ entries) (h : Realizes e.key.1 e.key.2 B) :
    Selected B := by
  have hk : e.key ∈ entries.map Entry.key := List.mem_map_of_mem he
  rw [inventory.1] at hk
  rcases List.mem_cons.mp hk with a | a
  · rw [a] at h
    exact .inl h
  · rw [List.mem_singleton.mp a] at h
    exact .inr h

private theorem root_agrees {d : Record} {ds : List Record} {P : Mask → Fin 6 → Prop}
    (hd : d ∈ ds) (h : (combine ds).agrees P) : d.agrees P := by
  induction ds with
  | nil => simp at hd
  | cons t ts ih =>
    have split (s i) (off : resident s i = false) := h s i off
    simp only [combine,Nat.testBit_or,Bool.or_eq_true] at split
    rcases List.mem_cons.mp hd with rfl | later
    · intro s i off
      exact ⟨fun bit => (split s i off).1 (.inl bit),fun bit => (split s i off).2 (.inl bit)⟩
    · apply ih later
      intro s i off
      exact ⟨fun bit => (split s i off).1 (.inr bit),fun bit => (split s i off).2 (.inr bit)⟩

/-- Nonmaximal lists and arbitrary overlaps are allowed. We do not need
a second occupation law or closure under sign implication. -/
theorem all_local_exclusions (he : e ∈ entries) (realized : Realizes e.key.1 e.key.2 (relabel σ B))
    {ds : List Record} (ne : ds ≠ []) (sub : ds.Sublist e.records)
    (pairs : ∀ d ∈ ds, ∀ t ∈ ds, Compatible d t)
    (agree : (combine ds).agrees (positive σ B r)) (v : LocalMixture σ B r (combine ds)) :
    False := by
  have selected := signs_of_member he realized
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil ds ne
  have root := root_agrees hd agree
  let w : LocalMixture σ B r (enlarge e d) := {
    toWeightedFaces := v.toWeightedFaces
    inside := by
      intro s hs
      obtain ⟨t,ht,hit⟩ := (combine_scope ds s).mp (v.inside s hs)
      have pair := pairs d hd t ht
      unfold Compatible at pair
      apply (combine_scope (e.records.filter fun u =>
        decide (d.high &&& u.low = 0 ∧ u.high &&& d.low = 0)) s).mpr
      exact ⟨t,List.mem_filter.mpr ⟨sub.subset ht,by simpa only [decide_eq_true_eq] using pair⟩,hit⟩ }
  have member := sub.subset hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp member
  have valid := List.all_eq_true.mp inventory.2.2.2 b hb
  unfold Batch.checked at valid
  have ok := List.all_eq_true.mp valid a ha
  change a.2.valid (enlarge b.entry a.1) = true at ok
  rw [eq] at ok
  exact Plan.excludes (v := w) (agree := root) a.2 ok selected

theorem permanent_of_refutations
    (facets : CondensedCatalogue.Verified (entries.map Entry.key))
    (returns : Verified entries)
    (A : Interaction) (member : ∃ k ∈ entries.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,matchA⟩ := member
  obtain ⟨facet,cycles⟩ := facets.lookup k hk
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hk
  have done : Maths.LotkaVolterra.QualitativelyPermanent (relabel σ A) := by
    refine qualitative_of_joint_exclusion e facet cycles (returns.lookup e mem)
      (List.all_eq_true.mp inventory.2.2.1 e mem) ?_ _ matchA
    intro B r _ realized _ _ _ ds ne sub pairs _ agree v _
    exact all_local_exclusions (σ := Equiv.refl _) (B := B) mem realized ne sub pairs agree v
  have hn (i : Fin 6) : A i i < 0 := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact diagonal matchA j
  have sub : RelayChain.Obstructions.Embeds (graph A hn)
      (graph (relabel σ A) (diagonal matchA)) := by
    refine ⟨σ.symm.toEmbedding,?_⟩
    change ∀ i j : Fin 6, i ≠ j →
      (0 < A i j → 0 < A (σ (σ.symm i)) (σ (σ.symm j))) ∧
      (A i j < 0 → A (σ (σ.symm i)) (σ (σ.symm j)) < 0)
    simp
  have ha : Admissible (graph A hn) :=
    RelayChain.Obstructions.admissible_of_embedding sub (admissible matchA cycles)
  apply (ecological_iff_common A).mp
  apply (ecological_iff_of_admissible hn ha).mpr
  exact (qualitative_relabel_iff σ A).mp (qualitative_of_common done)

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``pair_conflict, ``mean_conflict, ``triple_conflict, ``Plan.excludes, ``inventory,
      ``all_local_exclusions, ``permanent_of_refutations] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.OrderedPair

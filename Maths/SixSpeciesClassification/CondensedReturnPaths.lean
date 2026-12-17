import Maths.SixSpeciesClassification.CondensedResidentEndpoints
import Maths.SixSpeciesClassification.CondensedCandidateScopes
import Maths.SixSpeciesClassification.CondensedReturnInventory
import Maths.SixSpeciesClassification.CondensedReturnFlow

/-! Coverage of actual return paths for all 139 condensed-growth rows.
No assumption on the correctness of the scanner, sign propagation, CNF
generator or SAT solver. Growth exclusions inside an envelope are separate. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores CondensedFacetTransport
open CompactBoxFlow (Box)
open Set Relation

namespace CondensedReturns

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem scanner_agreement : matchesScanner entries = true := by decide +kernel

/-- In this inventory distinct records of the same row always disagree
on a sign. This is a finite fact about the propagated records. -/
theorem separated : ∀ e ∈ entries, ∀ d ∈ e.records, ∀ t ∈ e.records,
    d.high &&& t.low = 0 → t.high &&& d.low = 0 →
      d.scope = t.scope ∧ d.high = t.high ∧ d.low = t.low := by
  decide +kernel

theorem eq_of_compatible {e : Entry} (mem : e ∈ entries) {d t : Record}
    (hd : d ∈ e.records) (ht : t ∈ e.records) (c : Compatible d t) : d = t := by
  obtain ⟨x,y,z⟩ := separated e mem d hd t ht c.1 c.2
  cases d
  cases t
  congr

theorem envelope_eq_scope {e : Entry} (mem : e ∈ entries) (σ : Equiv.Perm (Fin 6))
    {d : Record} (hd : d ∈ e.records) : envelope e σ d = scope σ d := by
  apply Set.Subset.antisymm
  · intro s h
    exact h (scope σ d) Set.Subset.rfl (fun t ht c _ => by rw [eq_of_compatible mem hd ht c])
  · exact fun _ h _ contain _ => contain h

/-- The two rejected candidates each contain a support absent from every
retained record for the same key. The numbers 50 and 52 are support masks. -/
theorem omitted_bits :
    (0x21c000000000000 : Nat).testBit 50 = true ∧
    (0x138000000000000 : Nat).testBit 52 = true ∧
    ∀ e ∈ entries,
      (e.key = (0x3a5992c24,0x810c00) → ∀ d ∈ e.records, d.scope.testBit 50 = false) ∧
      (e.key = (0x3a9530a28,0x430800) → ∀ d ∈ e.records, d.scope.testBit 52 = false) := by
  decide +kernel

theorem for_row (e : Entry) (mem : e ∈ entries) (σ : Equiv.Perm (Fin 6)) (B : Interaction)
    (signs : Realizes e.key.1 e.key.2 (relabel σ B)) (r : State)
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) :
    ReturnFlow e σ B r :=
  return_flow CondensedCatalogue.verified
    (inventory.1 ▸ List.mem_map_of_mem (f := Entry.key) mem : e.key ∈ CondensedCatalogue.keys)
    (List.all_eq_true.mp inventory.2.2 e mem) (verified.lookup e mem) signs equilibrium

/-- One true record covers every step of every return, even in other
boundary sets and boxes of this same realization with this labelling.
The initial returning edge only ensures that a record exists. -/
theorem single_record (e : Entry) (mem : e ∈ entries) (σ : Equiv.Perm (Fin 6)) (B : Interaction)
    (signs : Realizes e.key.1 e.key.2 (relabel σ B)) (r : State)
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    {U : State} {model : CompactBoxFlow.Model (vectorField B r) U}
    (D : Data B r U model) (L : Set (Box U)) (boundary : ∀ x ∈ L, ∃ i, x.val i = 0)
    {u v : Fin 64} (first : connection D L u v) (back : ReflTransGen (connection D L) v u) :
    ∃! d, d ∈ e.records ∧ d.agrees (positive σ B r) ∧
      ∀ {V : State} {m : CompactBoxFlow.Model (vectorField B r) V}
        (F : Data B r V m) (K : Set (Box V)), (∀ x ∈ K, ∃ i, x.val i = 0) →
        ∀ s a b, ReflTransGen (connection F K) s a → connection F K a b →
          ReflTransGen (connection F K) b s → a ∈ scope σ d ∧ b ∈ scope σ d := by
  have cov : AllReturns e σ B r := (for_row e mem σ B signs r equilibrium).all_returns
  have ok := List.all_eq_true.mp inventory.2.2 e mem
  obtain ⟨d,hd,_,_,agrees⟩ := cov D L boundary _ _ first back
  refine ⟨d,⟨hd,agrees,?_⟩,?_⟩
  · intro V m F K inside s a b pre step post
    obtain ⟨t,ht,c,x,y,_⟩ := (cov F K inside).path ok hd agrees pre step post
    rw [eq_of_compatible mem hd ht c]
    exact ⟨x,y⟩
  · rintro t ⟨ht,agree,_⟩
    exact eq_of_compatible mem ht hd (compatible_of_agree ok ht hd agree agrees)

/-- No actual closed walk visits the distinguishing support of either
discarded candidate, even with repeated supports or changes of facet. -/
theorem omitted_impossible (e : Entry) (mem : e ∈ entries) (σ : Equiv.Perm (Fin 6)) (B : Interaction)
    (signs : Realizes e.key.1 e.key.2 (relabel σ B)) (r : State)
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    {U : State} {model : CompactBoxFlow.Model (vectorField B r) U}
    (D : Data B r U model) (L : Set (Box U)) (boundary : ∀ x ∈ L, ∃ i, x.val i = 0)
    {s t : Fin 64} (step : connection D L s t) (back : ReflTransGen (connection D L) t s) :
    (e.key = (0x3a5992c24,0x810c00) → (encode σ s).val ≠ 50) ∧
    (e.key = (0x3a9530a28,0x430800) → (encode σ s).val ≠ 52) := by
  obtain ⟨d,hd,src,_⟩ := (for_row e mem σ B signs r equilibrium).all_returns
    D L boundary s t step back
  unfold Record.contains at src
  have h := omitted_bits.2.2 e mem
  constructor
  · intro key eq
    rw [eq,h.1 key d hd] at src
    contradiction
  · intro key eq
    rw [eq,h.2 key d hd] at src
    contradiction

end CondensedReturns

open CondensedReturns

/-- A single row and labelling work for all positive-equilibrium realizations
of the given matrix, all boxes, paths, boundary sets and invariant measures. -/
theorem condensed_return_paths (B : Interaction) (member : CondensedCatalogue.Member B) :
    ∃ e ∈ entries, ∃ σ : Equiv.Perm (Fin 6), Realizes e.key.1 e.key.2 (relabel σ B) ∧
      ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
        ReturnFlow e σ B r := by
  obtain ⟨k,hk,σ,signs⟩ := member
  rw [← inventory.1] at hk
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hk
  exact ⟨e,mem,σ,signs,for_row e mem σ B signs⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``candidate_count, ``scanner_agreement, ``inventory, ``verified,
      ``Circuit.covered, ``actual_coverage, ``Coverage.path, ``Coverage.enclosed,
      ``Coverage.located, ``for_row, ``separated, ``envelope_eq_scope, ``single_record,
      ``omitted_impossible, ``condensed_return_paths] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    let report := String.intercalate ", " (axioms.toList.map toString)
    logInfo s!"AUDIT {decl}: [{report}]"

end Maths.SixSpeciesClassification

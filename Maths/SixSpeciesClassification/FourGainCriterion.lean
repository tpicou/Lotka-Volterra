import Maths.SixSpeciesClassification.FourGainData
import Maths.SixSpeciesClassification.GroupedCriterion

/-! A separated-record criterion with a local exclusion hypothesis, followed
by the specialization to the four-source plans. The facet and return
refutations must concern exactly the keys and records used by the plans. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample CondensedFacetTransport
open ProfileAUVWMixtures (resident)
open RelayChain.Obstructions (Admissible)

/-- The local task after choosing a single record for the whole sampled
component. The second occupation law can depend on the selected support. -/
def ExcludesLocal (e : Entry) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r q : State),
    Realizes e.key.1 e.key.2 (relabel σ B) →
    (∀ i, 0 < q i) → (∀ i, perCapita B r q i = 0) →
    PrincipalGrowth.PrincipalPositive 6 (-B) →
    ∀ d ∈ e.records, d.agrees (positive σ B r) → ∀ v : LocalMixture σ B r d,
      (∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
        ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0) → False

theorem separated_scope {e : Entry}
    (sep : ∀ d ∈ e.records, ∀ t ∈ e.records,
      d.high &&& t.low = 0 → t.high &&& d.low = 0 → d.scope = t.scope)
    (σ : Equiv.Perm (Fin 6)) (d : Record) (hd : d ∈ e.records) :
    envelope e σ d = scope σ d := by
  apply Set.Subset.antisymm
  · intro s hs
    refine hs (scope σ d) Set.Subset.rfl ?_
    intro t ht c _ x hx
    change d.scope.testBit (CondensedReturns.encode σ x).val = true
    rw [sep d hd t ht c.1 c.2]
    exact hx
  · exact fun _ h _ contain _ => contain h

/-- Equal scopes for compatible records suffice. No equality of their
marked signs is needed. -/
theorem permanent_of_local_exclusion {es : List Entry}
    (facets : CondensedCatalogue.Verified (es.map Entry.key))
    (returns : Verified es) (valid : es.all Entry.valid = true)
    (sep : ∀ e ∈ es, ∀ d ∈ e.records, ∀ t ∈ e.records,
      d.high &&& t.low = 0 → t.high &&& d.low = 0 → d.scope = t.scope)
    (exclude : ∀ e ∈ es, ExcludesLocal e)
    (A : Interaction) (member : ∃ k ∈ es.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,matchA⟩ := member
  obtain ⟨facet,cycles⟩ := facets.lookup k hk
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hk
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
  apply (qualitative_relabel_iff σ A).mp
  intro B same r equilibrium
  have signs : Realizes e.key.1 e.key.2 B := by
    intro i j
    have h := same i j
    refine ⟨?_,fun h₁ => h.2.mpr ((matchA i j).2.1 h₁),fun h₂ => h.1.mpr ((matchA i j).2.2 h₂)⟩
    intro absent
    rw [(matchA i j).1 absent] at h
    exact le_antisymm (le_of_not_gt (mt h.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt h.1.mp (lt_irrefl _)))
  have flow := GroupedRows.return_flow_of_row (e := e) (r := r) facet cycles (returns.lookup e mem)
    (List.all_eq_true.mp valid e mem) signs equilibrium
  have adm : Admissible (graph B (diagonal signs)) := admissible signs cycles
  by_contra bad
  obtain ⟨d,hd,agree,v,zero⟩ := failure_local_mixture (diagonal signs) adm equilibrium flow
    (separated_scope (e := e) (sep e mem) (Equiv.refl _)) bad
  obtain ⟨q,hq,eq⟩ := equilibrium
  exact exclude e mem (Equiv.refl _) B r q signs hq eq
    (principal_of_admissible (diagonal signs) adm) d hd agree v zero

namespace FourGain

theorem excludes_of_bounds (bounds : ∀ k ∈ batches.map Batch.key, Provides k) :
    ∀ e ∈ entries, ExcludesLocal e := by
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  intro σ B r q signs hq eq principal d hd agree v zero
  exact b.excludes (List.all_eq_true.mp plans_valid b hb)
    (bounds _ (List.mem_map_of_mem hb)) signs hq eq principal hd agree v zero

theorem permanent_of_certificates
    (facets : CondensedCatalogue.Verified (entries.map Entry.key))
    (returns : Verified entries) (bounds : ∀ k ∈ batches.map Batch.key, Provides k)
    (A : Interaction) (member : ∃ k ∈ entries.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  permanent_of_local_exclusion facets returns inventory.2.2.2 separated
    (excludes_of_bounds bounds) A member

end FourGain
end Maths.SixSpeciesClassification.CondensedReturns

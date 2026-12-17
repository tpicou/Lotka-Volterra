import Maths.SixSpeciesClassification.CondensedGroupReduction
import Maths.SixSpeciesClassification.PermanenceEquivalence

/-! A criterion for any list of signed rows with separated return records
and certified ring estimates. We construct the flow in catalogue coordinates
and transport the conclusion to arbitrary labels. -/
namespace Maths.SixSpeciesClassification.GroupedRows
open Maths.Counterexample CondensedReturns CondensedFacetTransport
  CondensedResidentCores ProfileACompactFlow
open RelayChain.Obstructions (Admissible)

/-- The two refutations refer to the same signed pair. The return refutation
uses precisely the records in the entry. -/
theorem return_flow_of_row {e : Entry} {B : Interaction} {r : State}
    (facets : ∀ v, ¬ CondensedFacetRules.Valid e.key.1 e.key.2 v)
    (cycles : GraphDecision.cycleAccepts (signed e.key.1 e.key.2) = true)
    (returns : Refuted e.key.1 e.key.2 e.records) (valid : e.valid = true)
    (signs : Realizes e.key.1 e.key.2 B) (equilibrium : HasPositiveEquilibrium B r) :
    ReturnFlow e (Equiv.refl _) B r := by
  obtain ⟨q,hq,eq⟩ := equilibrium
  have hn := diagonal signs
  have ha : Admissible (graph B hn) := admissible signs cycles
  have principal := principal_of_admissible hn ha
  have sinks := facet_sinks signs r q hq eq cycles facets
  obtain ⟨p,hp,d⟩ := display (Equiv.refl _) B r signs cycles principal q hq eq
  have cover : AllReturns e (Equiv.refl _) B r := by
    intro U model D L boundary
    exact actual_coverage d hp returns (endpoint_rates principal D) boundary
  have decompose (U : State) (hU : ∀ i, 0 < U i)
      (model : CompactBoxFlow.Model (vectorField B r) U) :
      Decomposition e (Equiv.refl _) B r U model := by
    obtain ⟨D,ends⟩ := resident_endpoints principal sinks hU model
    refine ⟨D,ends,endpoint_rates principal D,?_⟩
    intro L compact invariant boundary
    have c := cover D L boundary
    have l := localize sinks D ends L compact invariant boundary
    exact ⟨l,c,c.located valid l⟩
  obtain ⟨rank,hr⟩ := positive_rank_of_admissible hn ha
  obtain ⟨U,hU,model,absorbs⟩ := exists_ranked_absorbing_model B r rank hr hn
  exact ⟨(admissible_global_bounds hn ha r).1,cover,
    ⟨U,hU,model,absorbs,decompose U hU model⟩,decompose⟩

private theorem collapse {e : Entry}
    (sep : ∀ d ∈ e.records, ∀ t ∈ e.records, d.high &&& t.low = 0 → t.high &&& d.low = 0 →
      d.scope = t.scope ∧ d.high = t.high ∧ d.low = t.low)
    (σ : Equiv.Perm (Fin 6)) (d : Record) (hd : d ∈ e.records) :
    envelope e σ d = scope σ d := by
  apply Set.Subset.antisymm
  · intro s hs
    refine hs (scope σ d) Set.Subset.rfl ?_
    intro t ht c _
    have eq : d.scope = t.scope := (sep d hd t ht c.1 c.2).1
    intro x hx
    change d.scope.testBit (CondensedReturns.encode σ x).val = true
    rw [eq]
    exact hx
  · exact fun _ h _ contain _ => contain h

/-- Every compatible realization with a positive equilibrium has global
positive solutions from all positive starts and uniform eventual bounds
for all such solutions. The species labels may be chosen independently
of the row data. -/
theorem qualitatively_permanent {es : List Entry} {plans : List (List Grouping)}
    {qs : List RingKey} (facets : CondensedCatalogue.Verified (es.map Entry.key))
    (returns : CondensedReturns.Verified es) (valid : es.all Entry.valid = true)
    (separated : ∀ e ∈ es, ∀ d ∈ e.records, ∀ t ∈ e.records,
      d.high &&& t.low = 0 → t.high &&& d.low = 0 →
        d.scope = t.scope ∧ d.high = t.high ∧ d.low = t.low)
    (checked : groupCheck es plans qs = true) (bounds : ∀ k ∈ qs, Provides k)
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
  have flow := return_flow_of_row (e := e) (r := r) facet cycles (returns.lookup e mem)
    (List.all_eq_true.mp valid e mem) signs equilibrium
  have adm : Admissible (graph B (diagonal signs)) := admissible signs cycles
  by_contra bad
  obtain ⟨d,hd,agree,v,zero⟩ := failure_local_mixture (diagonal signs) adm equilibrium flow
    (collapse (e := e) (separated e mem) (Equiv.refl _)) bad
  obtain ⟨g,hg,hkey⟩ := plan_for_record checked mem hd
  obtain ⟨q,hq,eq⟩ := equilibrium
  exact exclude_grouping (e := e) (σ := Equiv.refl _) (B := B) signs hq eq
    (principal_of_admissible (diagonal signs) adm) agree v zero g hg (bounds _ hkey)

end Maths.SixSpeciesClassification.GroupedRows

import Maths.SixSpeciesClassification.CondensedReturnMixture

/-! Joint localization without a separation assumption. Take all records
whose full sign tests hold simultaneously. The same list works for every
return of the fixed realization, hence also for both occupation laws.
A proof using only pairwise compatibility must check nonmaximal lists too. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores CompactChainLimits
open ProfileAUVWMixtures (Mask resident)
open RelayChain.Obstructions (Admissible)
open CompactBoxFlow (Box)
open Set Relation MeasureTheory Filter

def combine : List Record → Record
  | [] => ⟨0,0,0⟩
  | d :: ds =>
    let t := combine ds
    ⟨d.scope ||| t.scope, d.high ||| t.high, d.low ||| t.low⟩

theorem combine_scope (ds : List Record) (s : Mask) :
    (combine ds).contains s ↔ ∃ d ∈ ds, d.contains s := by
  induction ds with
  | nil => simp [combine, Record.contains]
  | cons d ds ih =>
    simp only [Record.contains] at *
    simp [combine,Nat.testBit_or,ih]

theorem combine_agrees (ds : List Record) (P : Mask → Fin 6 → Prop)
    (ok : ∀ d ∈ ds, d.agrees P) : (combine ds).agrees P := by
  induction ds with
  | nil => simp [combine,Record.agrees]
  | cons d ds ih =>
    have head := ok d List.mem_cons_self
    have tail := ih fun t h => ok t (List.mem_cons_of_mem _ h)
    intro s i h
    simp only [combine,Nat.testBit_or,Bool.or_eq_true]
    exact ⟨Or.rec (head s i h).1 (tail s i h).1, Or.rec (head s i h).2 (tail s i h).2⟩

variable {e : Entry} {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State}

private theorem single_envelope (k : Nat × Nat) (d : Record) :
    envelope ⟨k,[d]⟩ σ d = scope σ d := by
  apply Set.Subset.antisymm
  · intro s h
    exact h _ Set.Subset.rfl fun t ht _ _ => by
      rw [List.mem_singleton.mp ht]
  · exact fun _ h _ contain _ => contain h

/-- This is a singleton interface to the union of true scopes. In the
absence of returning edges the union may be empty. -/
private theorem single_located {U : State}
    {m : CompactBoxFlow.Model (vectorField B r) U} {D : Data B r U m} {L : Set (Box U)}
    (k : Nat × Nat) (d : Record) (loc : Localization D L)
    (cov : Coverage [d] σ B r (connection D L)) : Located ⟨k,[d]⟩ σ D L := by
  classical
  intro inhabited chain
  obtain ⟨s,hs,paths⟩ := loc.component inhabited chain
  have choose : ∃ E : Set Mask,
      (E = {s} ∨ ∃ t ∈ [d], t.agrees (positive σ B r) ∧
        s ∈ scope σ t ∧ E = envelope ⟨k,[d]⟩ σ t) ∧
      ∀ t, (cores D L t).Nonempty → t ∈ E := by
    by_cases only : ∀ t, (cores D L t).Nonempty → t = s
    · exact ⟨{s},Or.inl rfl,only⟩
    push Not at only
    obtain ⟨t,ht,diff⟩ := only
    obtain ⟨out,back⟩ := paths t ht
    obtain ⟨a,step,rest⟩ := out.cases_head.resolve_left diff.symm
    obtain ⟨u,hu,x,_,agree⟩ := cov _ _ step (rest.trans back)
    obtain rfl := List.mem_singleton.mp hu
    refine ⟨scope σ u,Or.inr ⟨u,List.mem_singleton_self _,agree,x,
      (single_envelope k u).symm⟩,?_⟩
    intro j hj
    by_cases same : j = s
    · exact same.symm ▸ x
    obtain ⟨toJ,fromJ⟩ := paths j hj
    obtain ⟨b,first,last⟩ := fromJ.cases_head.resolve_left same
    obtain ⟨v,hv,y,_,_⟩ := cov _ _ first (last.trans toJ)
    rwa [← List.mem_singleton.mp hv]
  obtain ⟨E,shape,all⟩ := choose
  refine ⟨s,hs,E,shape,all,?_⟩
  intro _ _ μ _ f hf inv
  filter_upwards [loc.carried μ f hf inv] with x hx
  obtain ⟨t,ht⟩ := hx
  exact ⟨t,all t ⟨x,ht⟩,ht⟩

theorem ReturnFlow.combine_true (flow : ReturnFlow e σ B r) (ds : List Record)
    (truth : ∀ d, d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r)) :
    ReturnFlow ⟨e.key,[combine ds]⟩ σ B r := by
  have agree := combine_agrees ds (positive σ B r) fun t h => ((truth t).mp h).2
  have cover : AllReturns ⟨e.key,[combine ds]⟩ σ B r := by
    intro U m D L inside i j step back
    obtain ⟨t,ht,x,y,ok⟩ := flow.all_returns D L inside i j step back
    have hit := (truth t).mpr ⟨ht,ok⟩
    exact ⟨combine ds,List.mem_singleton_self _,(combine_scope ds _).mpr ⟨t,hit,x⟩,
      (combine_scope ds _).mpr ⟨t,hit,y⟩,agree⟩
  have extend {U} {m : CompactBoxFlow.Model (vectorField B r) U}
      (h : Decomposition e σ B r U m) : Decomposition ⟨e.key,[combine ds]⟩ σ B r U m := by
    obtain ⟨D,ends,rates,loc⟩ := h
    refine ⟨D,ends,rates,?_⟩
    intro L cmp inv bd
    have c := cover D L bd
    have l := (loc L cmp inv bd).1
    exact ⟨l,c,single_located _ _ l c⟩
  obtain ⟨U,hu,m,absorbs,h⟩ := flow.absorbing
  exact ⟨flow.global_positive,cover,⟨U,hu,m,absorbs,extend h⟩,
    fun V hv model => extend (flow.every_box V hv model)⟩

/-- The same nonempty compatible sublist covers all the mixtures arising
from failure. Every selected sign test holds for the realized parameters.
No maximality or assumption of pairwise separation is needed. -/
theorem failure_joint_mixture (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (equilibrium : HasPositiveEquilibrium B r) (ok : e.valid = true)
    (flow : ReturnFlow e σ B r) (bad : ¬ Permanent B r) :
    ∃ ds : List Record, ds ≠ [] ∧ ds.Sublist e.records ∧
      (∀ d, d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r)) ∧
      (∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) ∧
      (combine ds).agrees (positive σ B r) ∧ ∃ v : LocalMixture σ B r (combine ds),
      ∀ s, 0 < v.w s → ∃ t : LocalMixture σ B r (combine ds),
        ∀ i, resident s i = true → mixtureRate σ B r t.w i = 0 := by
  classical
  let ds := e.records.filter fun d => decide (d.agrees (positive σ B r))
  have truth (d) : d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r) := by
    simp [ds]
  obtain ⟨d,hd,agree,v,laws⟩ := failure_local_mixture hn ha equilibrium
    (flow.combine_true ds truth) (fun t ht => by
      rw [List.mem_singleton.mp ht]
      exact single_envelope _ _) bad
  have eq : d = combine ds := List.mem_singleton.mp hd
  subst d
  refine ⟨ds,?_,List.filter_sublist,truth,?_,agree,v,laws⟩
  · intro h
    have none (s) : v.w s = 0 := by
      apply le_antisymm _ (v.nonneg s)
      apply le_of_not_gt
      intro pos
      obtain ⟨t,ht,_⟩ := (combine_scope ds s).mp (v.inside s pos)
      simp [h] at ht
    have mass := v.mass
    simp [none] at mass
  · intro d hd t ht
    obtain ⟨i,x⟩ := (truth d).mp hd
    obtain ⟨j,y⟩ := (truth t).mp ht
    exact compatible_of_agree ok i j x y

/-- A record whose tests are all present in the combined signs is already
in the true list. This can discard some compatible subsets before any
arithmetic is attempted. Scope bits are not sign tests. -/
theorem closed_under_inclusion (ds : List Record)
    (truth : ∀ d, d ∈ ds ↔ d ∈ e.records ∧ d.agrees (positive σ B r))
    (d : Record) (mem : d ∈ e.records)
    (hi : d.high &&& (combine ds).high = d.high)
    (lo : d.low &&& (combine ds).low = d.low) : d ∈ ds := by
  have liftBit {a b : Nat} (h : a &&& b = a) (n : Nat) (hit : a.testBit n = true) :
      b.testBit n = true := by
    have eq := congrArg (fun x : Nat => x.testBit n) h
    simpa only [Nat.testBit_and,hit,Bool.true_and] using eq
  have all := combine_agrees ds (positive σ B r) fun t ht => ((truth t).mp ht).2
  refine (truth d).mpr ⟨mem,?_⟩
  intro s i h
  exact ⟨fun bit => (all s i h).1 (liftBit hi _ bit),
    fun bit => (all s i h).2 (liftBit lo _ bit)⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``combine_scope, ``combine_agrees, ``ReturnFlow.combine_true,
      ``failure_joint_mixture, ``closed_under_inclusion] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns

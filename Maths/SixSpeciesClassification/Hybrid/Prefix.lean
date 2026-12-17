import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Lean.Util.CollectAxioms

/-! Resident prefixes for one fixed six-species realization. The feasibility
of a support and the invasion rates on that support are parameters.
In particular, no assumption excludes vanishing rates. -/

namespace Maths.SixSpeciesClassification.Hybrid
open Relation

abbrev Species := Fin 6
abbrev Face := Finset Species

variable (feasible : Face → Prop) (rate : Face → Species → ℝ)

/-- A strict invader at every feasible equilibrium over the prefix
where the invader is missing. -/
def Invades (U : Face) (i : Species) : Prop :=
  ∀ S, U ⊆ S → i ∉ S → feasible S → 0 < rate S i

/-- Nonpositive includes equality. The empty face can be a blocker. -/
def Blocked (U : Face) : Prop :=
  ∀ i, i ∉ U → ∃ S, U ⊆ S ∧ i ∉ S ∧ feasible S ∧ rate S i ≤ 0

noncomputable def advance (U : Face) : Face := by
  classical
  exact Finset.univ.filter fun i => i ∈ U ∨ Invades feasible rate U i

noncomputable def prefixAt : ℕ → Face
  | 0 => ∅
  | n + 1 => advance feasible rate (prefixAt n)

theorem mem_advance (U : Face) (i : Species) :
    i ∈ advance feasible rate U ↔ i ∈ U ∨ Invades feasible rate U i := by
  classical
  simp [advance]

theorem invades_mono {U V : Face} (sub : U ⊆ V) {i : Species}
    (inv : Invades feasible rate U i) : Invades feasible rate V i :=
  fun S extendsV => inv S (fun _ h => extendsV (sub h))

theorem subset_advance (U : Face) : U ⊆ advance feasible rate U :=
  fun i h => (mem_advance feasible rate U i).mpr (Or.inl h)

theorem advance_mono {U V : Face} (sub : U ⊆ V) :
    advance feasible rate U ⊆ advance feasible rate V := by
  intro i hi
  apply (mem_advance feasible rate V i).mpr
  rcases (mem_advance feasible rate U i).mp hi with old | inv
  · exact Or.inl (sub old)
  · exact Or.inr (invades_mono feasible rate sub inv)

theorem blocked_iff_fixed (U : Face) :
    Blocked feasible rate U ↔ advance feasible rate U = U := by
  constructor
  · intro blocked
    refine Finset.Subset.antisymm ?_ (subset_advance feasible rate U)
    intro i hi
    rcases (mem_advance feasible rate U i).mp hi with old | inv
    · exact old
    by_contra missing
    obtain ⟨S,sub,absent,phys,nonpos⟩ := blocked i missing
    exact nonpos.not_gt (inv S sub absent phys)
  · intro fixed i missing
    by_contra noBlocker
    apply missing
    rw [← fixed]
    apply (mem_advance feasible rate U i).mpr
    right
    intro S sub absent phys
    exact lt_of_not_ge (fun h => noBlocker ⟨S,sub,absent,phys,h⟩)

/-- The least-prefix property holds at every stage. -/
theorem prefix_subset_blocked (n : ℕ) {U : Face} (blocked : Blocked feasible rate U) :
    prefixAt feasible rate n ⊆ U := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    have step := advance_mono feasible rate ih
    rw [(blocked_iff_fixed feasible rate U).mp blocked] at step
    exact step

private theorem strict_growth (U : Face) (more : ¬ Blocked feasible rate U) :
    U.card < (advance feasible rate U).card := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_advance feasible rate U,
    fun h => more ((blocked_iff_fixed feasible rate U).mpr h.symm)⟩

private theorem blocked_or_growing (n : ℕ) :
    Blocked feasible rate (prefixAt feasible rate n) ∨
      n < (prefixAt feasible rate (n+1)).card := by
  induction n with
  | zero =>
    by_cases h : Blocked feasible rate (prefixAt feasible rate 0)
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt (Nat.zero_le _) (strict_growth feasible rate _ h))
  | succ n ih =>
    rcases ih with fixed | grow
    · left
      have eq : prefixAt feasible rate (n+1) = prefixAt feasible rate n :=
        (blocked_iff_fixed feasible rate _).mp fixed
      rw [eq]
      exact fixed
    by_cases h : Blocked feasible rate (prefixAt feasible rate (n+1))
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt grow)
        (strict_growth feasible rate _ h))

theorem terminal_blocked : Blocked feasible rate (prefixAt feasible rate 6) := by
  rcases blocked_or_growing feasible rate 6 with finished | too_many
  · exact finished
  have bound : (prefixAt feasible rate 7).card ≤ 6 := by
    exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 6))
  exact (Nat.not_lt_of_ge bound too_many).elim

/-- Any property preserved by adjoining a single eligible species holds
through the simultaneous rounds. The intermediate sets need not be
feasible equilibrium supports. -/
theorem prefix_induction (P : Face → Prop) (start : P ∅)
    (adjoin : ∀ (U : Face) (i : Species), P U → i ∉ U →
      Invades feasible rate U i → P (insert i U)) (n : ℕ) :
    P (prefixAt feasible rate n) := by
  have add (U : Face) (hU : P U) (T : Face) (sub : T ⊆ advance feasible rate U) :
      P (T ∪ U) := by
    induction T using Finset.induction_on with
    | empty => simpa using hU
    | insert i T _ ih =>
      have old : P (T ∪ U) := ih (fun _ hj => sub (Finset.mem_insert_of_mem hj))
      rw [Finset.insert_union]
      by_cases present : i ∈ T ∪ U
      · rw [Finset.insert_eq_of_mem present]
        exact old
      apply adjoin _ i old present
      have hit := sub (Finset.mem_insert_self i T)
      rcases (mem_advance feasible rate U i).mp hit with before | inv
      · exact (present (Finset.mem_union.mpr (Or.inr before))).elim
      · exact invades_mono feasible rate (fun _ h => Finset.mem_union.mpr (Or.inr h)) inv
  induction n with
  | zero => exact start
  | succ n ih =>
    have h := add _ ih (advance feasible rate (prefixAt feasible rate n)) (fun _ hi => hi)
    rw [Finset.union_eq_left.mpr (subset_advance feasible rate _)] at h
    exact h

/-- Strict gains at the source and weak losses at the target. -/
def Edge (S T : Face) : Prop :=
  S ≠ T ∧ feasible S ∧ feasible T ∧ S ≠ Finset.univ ∧ T ≠ Finset.univ ∧
  (∀ i, i ∈ T → i ∉ S → 0 < rate S i) ∧
  (∀ i, i ∈ S → i ∉ T → rate T i ≤ 0)

def Restricted (U S T : Face) : Prop :=
  U ⊆ S ∧ U ⊆ T ∧ Edge feasible rate S T

/-- A nonempty closed walk. No edge may be a loop. -/
def Cycle (U : Face) : Prop :=
  ∃ S, TransGen (Restricted feasible rate U) S S

def NoHybrid : Prop :=
  ¬ ∃ U, Blocked feasible rate U ∧ Cycle feasible rate U

theorem edge_preserves_prefix {S T : Face} (edge : Edge feasible rate S T) (n : ℕ) :
    prefixAt feasible rate n ⊆ S → prefixAt feasible rate n ⊆ T := by
  induction n with
  | zero => exact fun _ => Finset.empty_subset _
  | succ n ih =>
    intro src
    have carried : prefixAt feasible rate n ⊆ T :=
      ih (fun _ h => src (subset_advance feasible rate _ h))
    intro i hi
    rcases (mem_advance feasible rate (prefixAt feasible rate n) i).mp hi with old | inv
    · exact carried old
    by_contra missing
    have loss := edge.2.2.2.2.2.2 i (src hi) missing
    exact loss.not_gt (inv T carried missing edge.2.2.1)

/-- A path entering the prefix region stays there. -/
theorem restrict_path (n : ℕ) {S T : Face} (source : prefixAt feasible rate n ⊆ S)
    (path : TransGen (Edge feasible rate) S T) :
    TransGen (Restricted feasible rate (prefixAt feasible rate n)) S T := by
  revert source
  induction path with
  | single edge =>
    intro source
    exact .single ⟨source,edge_preserves_prefix feasible rate edge n source,edge⟩
  | tail _ edge ih =>
    intro source
    have prev := ih source
    obtain ⟨_,_,last⟩ := TransGen.tail'_iff.mp prev
    exact prev.tail ⟨last.2.1,edge_preserves_prefix feasible rate edge n last.2.1,edge⟩

theorem cycle_antitone {U V : Face} (sub : U ⊆ V) (cycle : Cycle feasible rate V) :
    Cycle feasible rate U := by
  have lift {S T : Face} (h : Restricted feasible rate V S T) :
      Restricted feasible rate U S T :=
    ⟨fun _ hs => h.1 (sub hs),fun _ ht => h.2.1 (sub ht),h.2.2⟩
  have paths {S T : Face} (p : TransGen (Restricted feasible rate V) S T) :
      TransGen (Restricted feasible rate U) S T := by
    induction p with
    | single h => exact .single (lift h)
    | tail _ h ih => exact ih.tail (lift h)
  obtain ⟨S,p⟩ := cycle
  exact ⟨S,paths p⟩

/-- Testing all blocked prefixes and checking just the sixth round give
exactly the same criterion, without assuming that blockers are reachable. -/
theorem noHybrid_iff : NoHybrid feasible rate ↔
    ¬ Cycle feasible rate (prefixAt feasible rate 6) := by
  constructor
  · exact fun h cycle => h ⟨_,terminal_blocked feasible rate,cycle⟩
  · rintro h ⟨U,blocked,cycle⟩
    exact h (cycle_antitone feasible rate (prefix_subset_blocked feasible rate 6 blocked) cycle)

theorem terminal_acyclic (h : NoHybrid feasible rate) :
    ¬ Cycle feasible rate (prefixAt feasible rate 6) :=
  (noHybrid_iff feasible rate).mp h

/-- The strict-invader property for two nested feasible supports. For
Lotka–Volterra, this is where the principal-minor argument enters. -/
def SubfaceInvader : Prop :=
  ∀ S T, feasible S → feasible T → T ⊂ S →
    ∃ i, i ∈ S ∧ i ∉ T ∧ 0 < rate T i

theorem edge_gains (invader : SubfaceInvader feasible rate)
    {S T : Face} (edge : Edge feasible rate S T) : ∃ i, i ∈ T ∧ i ∉ S := by
  by_contra no
  have sub : T ⊆ S := by
    intro i hi
    by_contra absent
    exact no ⟨i,hi,absent⟩
  obtain ⟨i,inside,outside,gain⟩ := invader S T edge.2.1 edge.2.2.1
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm edge.1⟩)
  exact (edge.2.2.2.2.2.2 i inside outside).not_gt gain

/-- The marked cycle query in invasion_query.py only uses nonempty
proper supports and refuses edges to subsets. These extra restrictions
follow from the subface invader property. Empty blockers are still legal. -/
def Marked (U : Face) : Prop :=
  ∃ active : Face → Prop, (∃ S, active S) ∧ ∀ S, active S →
    S ≠ ∅ ∧ S ≠ Finset.univ ∧ U ⊆ S ∧ feasible S ∧
      ∃ T, active T ∧ (∃ i, i ∈ T ∧ i ∉ S) ∧ Edge feasible rate S T

theorem marked_of_cycle (invader : SubfaceInvader feasible rate)
    {U : Face} (cycle : Cycle feasible rate U) : Marked feasible rate U := by
  let R := Restricted feasible rate U
  refine ⟨fun S => TransGen R S S,cycle,?_⟩
  intro S loop
  obtain ⟨_,_,last⟩ := TransGen.tail'_iff.mp loop
  obtain ⟨i,hi,_⟩ := edge_gains feasible rate invader last.2.2
  have nonempty : S ≠ ∅ := fun h => Finset.notMem_empty i (h ▸ hi)
  obtain ⟨T,first,back⟩ := TransGen.head'_iff.mp loop
  have other : TransGen R T T := TransGen.tail'_iff.mpr ⟨S,back,first⟩
  exact ⟨nonempty,first.2.2.2.2.2.1,first.1,first.2.2.2.1,T,other,
    edge_gains feasible rate invader first.2.2,first.2.2⟩

theorem noHybrid_of_no_marked (invader : SubfaceInvader feasible rate)
    (excluded : ¬ ∃ U, Blocked feasible rate U ∧ Marked feasible rate U) :
    NoHybrid feasible rate := by
  rintro ⟨U,blocked,cycle⟩
  exact excluded ⟨U,blocked,marked_of_cycle feasible rate invader cycle⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``advance_mono, ``blocked_iff_fixed, ``prefix_subset_blocked,
      ``terminal_blocked, ``prefix_induction, ``edge_preserves_prefix, ``restrict_path,
      ``noHybrid_iff, ``terminal_acyclic, ``edge_gains, ``marked_of_cycle, ``noHybrid_of_no_marked] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid

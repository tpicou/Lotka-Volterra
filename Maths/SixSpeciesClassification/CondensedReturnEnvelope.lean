import Maths.SixSpeciesClassification.CondensedReturnTransport
import Maths.SixSpeciesClassification.CondensedReturnIndex

/-! The compatibility test in check_condensed_growth.py compares all six
words. A true record is compatible with every other true record for the
same realization. This includes words for supports outside its scope. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAUVWMixtures ProfileAAmbientResidentCores
  CondensedResidentCores CompactChainLimits
open Set Relation MeasureTheory Filter
open CompactBoxFlow (Box)

def Compatible (d t : Record) : Prop := d.high &&& t.low = 0 ∧ t.high &&& d.low = 0

set_option exponentiation.threshold 512 in
private theorem disjoint_words {e : Entry} (ok : e.valid = true)
    {P : Mask → Fin 6 → Prop} {d t : Record} (mem : d ∈ e.records)
    (a : d.agrees P) (b : t.agrees P) : d.high &&& t.low = 0 := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 d mem
  obtain ⟨_,_,_,bound,_,_,clear⟩ := of_decide_eq_true check
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hn : n < 384
  · let s : Mask := ⟨n%64,by omega⟩
    let i : Fin 6 := ⟨n/64,by omega⟩
    have eq : n = 64*i.val+s.val := by dsimp [i,s]; omega
    rw [eq]
    by_cases h : d.high.testBit (64*i.val+s.val) = true
    · have absent : resident s i = false := by
        have bit := congrArg (fun x : Nat => x.testBit (64*i.val+s.val)) clear
        simpa only [Nat.testBit_and,h,Bool.true_and,residentBits_spec,Nat.zero_testBit] using bit
      have no := mt (b s i absent).2 (not_not.mpr ((a s i absent).1 h))
      simp [no]
    · simp [h]
  · have h : d.high < 2^n :=
      lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (le_of_not_gt hn))
    simp [Nat.testBit_lt_two_pow h]

theorem compatible_of_agree {e : Entry} (ok : e.valid = true) {d t : Record}
    (hd : d ∈ e.records) (ht : t ∈ e.records) {P : Mask → Fin 6 → Prop}
    (a : d.agrees P) (b : t.agrees P) : Compatible d t :=
  ⟨disjoint_words ok hd a b,disjoint_words ok ht b a⟩

variable {B : Interaction} {r U : State} {e : Entry} {σ : Equiv.Perm (Fin 6)}
  {edge : Mask → Mask → Prop} {root : Record}

def scope (σ : Equiv.Perm (Fin 6)) (d : Record) : Set Mask :=
  {s | d.contains (encode σ s)}

/-- Least set containing the root and closed under adjoining any
overlapping scope compatible with that fixed root. -/
def envelope (e : Entry) (σ : Equiv.Perm (Fin 6)) (root : Record) : Set Mask :=
  {s | ∀ E : Set Mask, scope σ root ⊆ E →
    (∀ t ∈ e.records, Compatible root t → (scope σ t ∩ E).Nonempty → scope σ t ⊆ E) → s ∈ E}

/-- Mark *any* step of *any* finite return, allowing repeated vertices.
All such steps admit records compatible with the same root. -/
theorem Coverage.path (cov : Coverage e.records σ B r edge)
    (ok : e.valid = true) (mem : root ∈ e.records) (agree : root.agrees (positive σ B r))
    {s a b : Mask} (pre : ReflTransGen edge s a) (step : edge a b)
    (post : ReflTransGen edge b s) :
    ∃ t ∈ e.records, Compatible root t ∧ a ∈ scope σ t ∧ b ∈ scope σ t ∧
      t.agrees (positive σ B r) := by
  obtain ⟨t,ht,x,y,good⟩ := cov _ _ step (post.trans pre)
  exact ⟨t,ht,compatible_of_agree ok mem ht agree good,x,y,good⟩

theorem Coverage.enclosed (cov : Coverage e.records σ B r edge)
    (ok : e.valid = true) (mem : root ∈ e.records) (agree : root.agrees (positive σ B r))
    {s t : Mask} (start : s ∈ scope σ root)
    (out : ReflTransGen edge s t) (back : ReflTransGen edge t s) :
    t ∈ envelope e σ root := by
  intro E contains closed
  let ρ := {d // d ∈ e.records}
  refine CondensedBoundaryLocalization.mem_envelope_of_mutual_reachability edge
    (fun d : ρ => scope σ d.val) (fun a b => Compatible a.val b.val)
    ⟨root,mem⟩ E contains (fun d => closed _ d.property) start ?_ out back
  intro a b pre step post
  obtain ⟨d,hd,h,x,y,_⟩ := cov.path ok mem agree pre step post
  exact ⟨⟨d,hd⟩,h,x,y⟩

variable {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}
  {D : Data B r U model} {L : Set (Box U)}

/-- The root and envelope are chosen once for the entire component,
before the invariant measure. A singleton needs no return record. -/
def Located (e : Entry) (σ : Equiv.Perm (Fin 6)) (D : Data B r U model) (L : Set (Box U)) : Prop :=
  L.Nonempty → InternallyChainTransitive (model.flow 1) L →
    ∃ s : Mask, (cores D L s).Nonempty ∧ ∃ E : Set Mask,
      (E = {s} ∨ ∃ d ∈ e.records, d.agrees (positive σ B r) ∧
        s ∈ scope σ d ∧ E = envelope e σ d) ∧
      (∀ t, (cores D L t).Nonempty → t ∈ E) ∧
      ∀ [MeasurableSpace L] [OpensMeasurableSpace L]
        (μ : Measure L) [IsFiniteMeasure μ] (f : L → L),
        (∀ x, (f x).val = model.flow 1 x.val) → MeasurePreserving f μ μ →
        ∀ᵐ x ∂μ, ∃ t ∈ E, x ∈ cores D L t

theorem Coverage.located (cov : Coverage e.records σ B r (connection D L))
    (ok : e.valid = true) (loc : Localization D L) : Located e σ D L := by
  classical
  intro inhabited chain
  obtain ⟨s,hs,paths⟩ := loc.component inhabited chain
  have choose : ∃ E : Set Mask,
      (E = {s} ∨ ∃ d ∈ e.records, d.agrees (positive σ B r) ∧
        s ∈ scope σ d ∧ E = envelope e σ d) ∧ ∀ t, (cores D L t).Nonempty → t ∈ E := by
    by_cases only : ∀ t, (cores D L t).Nonempty → t = s
    · exact ⟨{s},Or.inl rfl,only⟩
    push Not at only
    obtain ⟨t,ht,diff⟩ := only
    obtain ⟨out,back⟩ := paths t ht
    obtain ⟨a,step,rest⟩ := out.cases_head.resolve_left diff.symm
    obtain ⟨d,hd,x,_,agree⟩ := cov _ _ step (rest.trans back)
    exact ⟨envelope e σ d,Or.inr ⟨d,hd,agree,x,rfl⟩,fun j hj =>
      cov.enclosed ok hd agree (s := s) x (paths j hj).1 (paths j hj).2⟩
  obtain ⟨E,shape,all⟩ := choose
  refine ⟨s,hs,E,shape,all,?_⟩
  intro _ _ μ _ f hf inv
  filter_upwards [loc.carried μ f hf inv] with x hx
  obtain ⟨t,ht⟩ := hx
  exact ⟨t,all t ⟨x,ht⟩,ht⟩

end Maths.SixSpeciesClassification.CondensedReturns

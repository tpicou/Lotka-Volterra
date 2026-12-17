import Maths.SixSpeciesClassification.Hybrid.Reducible
import Maths.SixSpeciesClassification.Hybrid.Coverage

/-! The shortest-path argument of StrongForm on a strong restriction D.
An isolated species is placed last in the topological order. -/
namespace Maths.SixSpeciesClassification.Hybrid.Five
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)
open Coverage (Vertex Forward)
open Block (StrongOn Supported)

set_option maxHeartbeats 0

private def Walk (A : Interaction) (a b : Vertex) (n : ℕ) : Prop :=
  ∃ x : ℕ → Vertex, x 0 = a ∧ x n = b ∧ ∀ k < n, A (x (k+1)) (x k) ≠ 0

private theorem exists_walk {A : Interaction} {D : Face} (strong : StrongOn A D)
    (a b : Vertex) (ha : a ∈ D) (hb : b ∈ D) :
    ∃ n, Walk A a b n := by
  classical
  let S := D.filter fun i => ¬ ∃ n, Walk A a i n
  have mem (i) : i ∈ S ↔ i ∈ D ∧ ¬ ∃ n, Walk A a i n := by simp [S]
  have out : a ∉ S := fun h => ((mem a).mp h).2 ⟨0,fun _ => a,rfl,rfl,by simp⟩
  by_contra bad
  refine strong S ⟨b,(mem b).mpr ⟨hb,bad⟩⟩ ⟨Finset.filter_subset _ _,fun h => out (h ha)⟩ ?_
  intro i hi j inside hj
  by_contra edge
  apply ((mem i).mp hi).2
  obtain ⟨n,x,start,stop,steps⟩ := not_not.mp (fun no => hj ((mem j).mpr ⟨inside,no⟩))
  let y k := if k ≤ n then x k else i
  refine ⟨n+1,y,by simp [y,start],by simp [y],?_⟩
  intro k hk
  by_cases early : k < n
  · simpa only [y,ite_eq_left early.le,ite_eq_left (Nat.succ_le_of_lt early)] using steps k early
  · have eq : k = n := by omega
    subst k
    simpa [y,stop] using edge

/-- Shortening the walk removes every repeated vertex, including either
endpoint. We keep the time index in ℕ so the last edge can be closed explicitly. -/
private theorem simple_walk {A : Interaction} {D : Face} (strong : StrongOn A D)
    (a b : Vertex) (ha : a ∈ D) (hb : b ∈ D) :
    ∃ (m : ℕ) (x : ℕ → Vertex), x 0 = a ∧ x m = b ∧
      (∀ k < m, A (x (k+1)) (x k) ≠ 0) ∧
      ∀ u v, u < v → v ≤ m → x u ≠ x v := by
  classical
  have paths := exists_walk strong a b ha hb
  let m := Nat.find paths
  obtain ⟨x,start,stop,step⟩ : Walk A a b m := Nat.find_spec paths
  refine ⟨m,x,start,stop,step,?_⟩
  intro u v uv vm dup
  let y k := if k ≤ u then x k else x (k+(v-u))
  have before (k : ℕ) (h : k ≤ u) : y k = x k := ite_eq_left h
  have after (k : ℕ) (h : u ≤ k) : y k = x (k+(v-u)) := by
    by_cases eq : k = u
    · subst k
      rw [before _ le_rfl, show u+(v-u) = v by omega]
      exact dup
    · exact ite_eq_right (show ¬ k ≤ u by omega)
  have shorter : m-(v-u) < m := by omega
  apply Nat.find_min paths shorter
  refine ⟨y,(before 0 (Nat.zero_le _)).trans start,?_,?_⟩
  · rw [after _ (by omega), Nat.sub_add_cancel (by omega)]
    exact stop
  intro k hk
  by_cases early : k < u
  · rw [before _ (by omega),before _ (by omega)]
    exact step k (by omega)
  · rw [after _ (by omega),after _ (by omega),add_right_comm k 1 (v-u)]
    exact step _ (by omega)

/-- If j → i is negative then i precedes j in any positive topological order. -/
theorem negative_rank_on {A : Interaction} {rank : Vertex → ℕ} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) {D : Face} (strong : StrongOn A D) (supp : Supported A D)
    (hr : DissipativeBounds.PositiveRanked A rank)
    {i j : Vertex} (ne : i ≠ j) (neg : A i j < 0) : rank i < rank j := by
  obtain ⟨m,x,start,stop,step,distinct⟩ :=
    simple_walk strong i j (supp i j ne neg.ne).1 (supp i j ne neg.ne).2
  have length : 0 < m := Nat.pos_of_ne_zero (fun z => ne
    (start.symm.trans ((congrArg x z.symm).trans stop)))
  let v : Fin (m+1) ↪ Vertex := ⟨fun a => x a.val,by
    intro a b eq
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (distinct _ _ h (Nat.le_of_lt_succ b.isLt) eq).elim
    · exact h
    · exact (distinct _ _ h (Nat.le_of_lt_succ a.isLt) eq.symm).elim⟩
  let p := finRotate (m+1)
  have orbit (a b : Fin (m+1)) : ∃ n : ℕ, p^[n] a = b := by
    refine ⟨(b-a).val,?_⟩
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    abel
  have last : A (v (p (Fin.last m))) (v (Fin.last m)) < 0 := by
    change A (x (finRotate _ (Fin.last m)).val) (x (Fin.last m).val) < 0
    rw [coe_finRotate,ite_eq_left rfl, Fin.val_last,start,stop]
    exact neg
  have next (a : Fin (m+1)) (h : a ≠ Fin.last m) : v (p a) = x (a.val+1) := by
    change x (finRotate _ a).val = _
    rw [coe_finRotate, ite_eq_right h]
  have early (a : Fin (m+1)) (h : a ≠ Fin.last m) : a.val < m := by
    exact lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (fun eq => h (Fin.ext eq))
  have edges (a) : v a ≠ v (p a) ∧ A (v (p a)) (v a) ≠ 0 := by
    by_cases h : a = Fin.last m
    · subst a
      refine ⟨?_,last.ne⟩
      change x (Fin.last m).val ≠ x (finRotate _ (Fin.last m)).val
      rw [coe_finRotate,ite_eq_left rfl, Fin.val_last,start,stop]
      exact ne.symm
    · rw [next a h]
      exact ⟨distinct _ _ (Nat.lt_succ_self _) (early a h),step _ (early a h)⟩
  obtain ⟨a,_,unique⟩ := ha v p orbit edges
  have rising (k : ℕ) (hk : k < m) : rank (x k) < rank (x (k+1)) := by
    apply hr _ _ (distinct k (k+1) (Nat.lt_succ_self _) hk)
    rcases lt_or_gt_of_ne (step k hk) with h | h
    · let b : Fin (m+1) := ⟨k,by omega⟩
      have notLast : b ≠ Fin.last m := fun eq => hk.ne (congrArg Fin.val eq)
      have bad : A (v (p b)) (v b) < 0 := by rw [next b notLast]; exact h
      exact (notLast ((unique b bad).trans (unique _ last).symm)).elim
    · exact h
  have rise (k : ℕ) (hk : k < m) : rank (x 0) < rank (x (k+1)) := by
    induction k with
    | zero => exact rising 0 hk
    | succ k ih => exact (ih (by omega)).trans (rising _ hk)
  have h := rise (m-1) (by omega)
  rw [Nat.sub_add_cancel length,start,stop] at h
  exact h

/-- Break equal ranks by the old vertex label. Ranking by the number of
strict predecessors gives a bijection, even when the ranks have gaps. -/
private theorem sort_rank (rank : Vertex → ℕ) :
    ∃ σ : Equiv.Perm Vertex, ∀ i j, rank (σ i) < rank (σ j) → i < j := by
  let key (i : Vertex) := 6 * rank i + i.val
  have inj : Function.Injective key := by
    intro i j eq
    apply Fin.ext
    dsimp [key] at eq
    omega
  let below (i : Vertex) := Finset.univ.filter fun j => key j < key i
  have mem (i j : Vertex) : j ∈ below i ↔ key j < key i := by simp [below]
  have bound (i) : (below i).card < 6 := by
    have sub : below i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,fun h => ?_⟩
      exact (lt_irrefl _ ((mem i i).mp (h (Finset.mem_univ _))))
    simpa [Vertex] using Finset.card_lt_card sub
  let idx (i : Vertex) : Vertex := ⟨(below i).card,bound i⟩
  have mono (i j) (h : key i < key j) : idx i < idx j := by
    change (below i).card < (below j).card
    apply Finset.card_lt_card
    refine ⟨fun k hk => (mem j k).mpr (((mem i k).mp hk).trans h),fun sub => ?_⟩
    exact lt_irrefl _ ((mem i i).mp (sub ((mem j i).mpr h)))
  have index : Function.Injective idx := by
    intro i j eq
    rcases lt_trichotomy (key i) (key j) with h | h | h
    · exact ((mono _ _ h).ne eq).elim
    · exact inj h
    · exact ((mono _ _ h).ne eq.symm).elim
  let e := Equiv.ofBijective idx ⟨index,Finite.surjective_of_injective index⟩
  refine ⟨e.symm,fun i j h => ?_⟩
  have lt : key (e.symm i) < key (e.symm j) := by dsimp [key]; omega
  have sorted : e (e.symm i) < e (e.symm j) := mono _ _ lt
  simpa using sorted

theorem ordered_five (A : Interaction) (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (k : Vertex)
    (supp : Supported A ({k}ᶜ)) (strong : StrongOn A ({k}ᶜ)) :
    ∃ σ : Equiv.Perm Vertex, σ 5 = k ∧ Forward (relabel σ A) := by
  obtain ⟨rank,hr⟩ := positive_rank_of_admissible hn ha
  let top := Finset.univ.sup rank + 1
  let rank' (i : Vertex) := if i = k then top else rank i
  obtain ⟨σ,sorted⟩ := sort_rank rank'
  have last : σ 5 = k := by
    by_contra ne
    obtain ⟨i,hi⟩ := σ.surjective k
    have lt : rank (σ 5) < top :=
      Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ _))
    have impossible := sorted 5 i (by simpa [rank',ne,hi] using lt)
    exact (show ∀ j : Vertex, ¬ (5 : Vertex) < j from by decide) i impossible
  have stays (i : Vertex) (mem : i ∈ ({k}ᶜ : Face)) : rank' i = rank i := by
    exact ite_eq_right (by simpa using mem)
  refine ⟨σ,last,?_⟩
  intro i j ne
  have diff := σ.injective.ne ne
  constructor
  · intro pos
    obtain ⟨a,b⟩ := supp (σ i) (σ j) diff pos.ne'
    apply sorted
    rw [stays _ a,stays _ b]
    exact hr _ _ diff.symm pos
  · intro neg
    obtain ⟨a,b⟩ := supp (σ i) (σ j) diff neg.ne
    apply sorted
    rw [stays _ a,stays _ b]
    exact negative_rank_on hn ha strong supp hr diff neg

open Lean Elab Command in
run_cmd do
  for decl in #[``negative_rank_on, ``ordered_five] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Five

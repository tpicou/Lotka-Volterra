import Maths.SixSpeciesClassification.ClassificationObligations
import Maths.SixSpeciesClassification.HKS.Common
import Lean.Util.CollectAxioms

/-! Forward coordinates for a strongly connected admissible host.
Each negative edge has a shortest return path, and all edges on this path
must be positive. Hence every positive topological order reads every
off-diagonal sign directly from the direction of the arrow. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)

abbrev Vertex := Fin 6

/-- Rows receive interactions from columns. The set S has no outside input. -/
def SourceCut (A : Interaction) (S : Finset Vertex) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ i ∈ S, ∀ j ∉ S, A i j = 0

def Strong (A : Interaction) : Prop := ∀ S, ¬ SourceCut A S

def ReducibleSuffices : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Criterion (graph A hn) →
    ∀ S, SourceCut A S → Maths.LotkaVolterra.QualitativelyPermanent A

/-- Large blocks only need separate treatment when a source or sink is a
singleton. Every other proper source cut has both sides of size at most four. -/
theorem reducible_of_singleton_and_middle
    (single : ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Criterion (graph A hn) →
      ∀ k, ((∀ j, j ≠ k → A k j = 0) ∨ (∀ i, i ≠ k → A i k = 0)) →
        Maths.LotkaVolterra.QualitativelyPermanent A)
    (middle : ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Criterion (graph A hn) →
      ∀ S, SourceCut A S → 2 ≤ S.card → S.card ≤ 4 →
        Maths.LotkaVolterra.QualitativelyPermanent A) :
    ReducibleSuffices := by
  intro A hn criterion S cut
  have pos := Finset.card_pos.mpr cut.1
  have lt : S.card < 6 := by
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S,cut.2.1⟩)
    simpa [Vertex] using h
  by_cases one : S.card = 1
  · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
    exact single A hn criterion k (Or.inl (fun j hj =>
      cut.2.2 k (by simp [hk]) j (by simp [hk,hj])))
  by_cases five : S.card = 5
  · have h : (Sᶜ).card = 1 := by rw [Finset.card_compl]; simp [Vertex,five]
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h
    have mem (i : Vertex) : i ∉ S ↔ i = k := by
      rw [← Finset.mem_compl, hk, Finset.mem_singleton]
    refine single A hn criterion k (Or.inr (fun i hi => ?_))
    exact cut.2.2 i (Classical.byContradiction fun h => hi ((mem i).mp h)) k ((mem k).mpr rfl)
  exact middle A hn criterion S cut (by omega) (by omega)

private def Walk (A : Interaction) (a b : Vertex) (n : ℕ) : Prop :=
  ∃ x : ℕ → Vertex, x 0 = a ∧ x n = b ∧ ∀ k < n, A (x (k+1)) (x k) ≠ 0

private theorem exists_walk {A : Interaction} (strong : Strong A) (a b : Vertex) :
    ∃ n, Walk A a b n := by
  classical
  let S := Finset.univ.filter fun i => ¬ ∃ n, Walk A a i n
  have mem (i) : i ∈ S ↔ ¬ ∃ n, Walk A a i n := by simp [S]
  have out : a ∉ S := fun h => (mem a).mp h ⟨0,fun _ => a,rfl,rfl,by simp⟩
  by_contra bad
  apply strong S
  refine ⟨⟨b,(mem b).mpr bad⟩,fun e => out (e.symm ▸ Finset.mem_univ _),?_⟩
  intro i hi j hj
  by_contra edge
  apply (mem i).mp hi
  obtain ⟨n,x,start,stop,steps⟩ := not_not.mp (mt (mem j).mpr hj)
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
private theorem simple_walk {A : Interaction} (strong : Strong A) (a b : Vertex) :
    ∃ (m : ℕ) (x : ℕ → Vertex), x 0 = a ∧ x m = b ∧
      (∀ k < m, A (x (k+1)) (x k) ≠ 0) ∧
      ∀ u v, u < v → v ≤ m → x u ≠ x v := by
  classical
  have paths := exists_walk strong a b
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
theorem negative_rank {A : Interaction} {rank : Vertex → ℕ} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (strong : Strong A)
    (hr : DissipativeBounds.PositiveRanked A rank)
    {i j : Vertex} (ne : i ≠ j) (neg : A i j < 0) : rank i < rank j := by
  obtain ⟨m,x,start,stop,step,distinct⟩ := simple_walk strong i j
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

def Forward (A : Interaction) : Prop :=
  ∀ i j, i ≠ j → (0 < A i j → j < i) ∧ (A i j < 0 → i < j)

theorem normal_coordinates (A : Interaction) (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (strong : Strong A) :
    ∃ σ : Equiv.Perm Vertex, Forward (relabel σ A) := by
  obtain ⟨rank,hr⟩ := positive_rank_of_admissible hn ha
  obtain ⟨σ,sorted⟩ := sort_rank rank
  exact ⟨σ, fun i j ne => ⟨fun pos => sorted j i (hr _ _ (σ.injective.ne ne.symm) pos),
    fun neg => sorted i j (negative_rank hn ha strong hr (σ.injective.ne ne) neg)⟩⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``reducible_of_singleton_and_middle, ``negative_rank, ``normal_coordinates] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage

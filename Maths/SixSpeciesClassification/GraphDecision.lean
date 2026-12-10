import Maths.SixSpeciesClassification.Classification
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! A finite, executable decision for the graph side of the classification.
An integer matrix represents its signs, with rows indexing recipients.
Correctness is relative to the mathematical graph predicate in the paper. -/
namespace Maths.SixSpeciesClassification.GraphDecision
open Maths.Counterexample Function
open RelayChain.Obstructions (Admissible Embeds)

abbrev Input := Fin 6 → Fin 6 → ℤ

private def cycleTest (B : Input) (d : Fin 6) (v : Fin (d.val+1) → Fin 6) : Prop :=
  Injective v → (∀ i, v i ≠ v (finRotate _ i) ∧ B (v (finRotate _ i)) (v i) ≠ 0) →
    ∃! i, B (v (finRotate _ i)) (v i) < 0

private def placement (s : Seed) (B : Input) (f : Fin s.rows.length → Fin 6) : Prop :=
  Injective f ∧ ∀ i j : Fin s.rows.length, i ≠ j →
    (0 < s.integerEntry i j → 0 < B (f i) (f j)) ∧
    (s.integerEntry i j < 0 → B (f i) (f j) < 0)

instance (B : Input) (d : Fin 6) (v : Fin (d.val+1) → Fin 6) : Decidable (cycleTest B d v) := by
  unfold cycleTest ExistsUnique
  infer_instance

private instance (s : Seed) (B : Input) (f : Fin s.rows.length → Fin 6) : Decidable (placement s B f) := by
  unfold placement
  infer_instance

private def copyTest (s : Seed) (B : Input) : Prop := ∃ f, placement s B f

/-- Enumerate placements by prepending only unused vertices. At order six
there are 720 candidates, one for each permutation of the six labels. -/
private def maps : (n : ℕ) → List (Fin n → Fin 6)
  | 0 => [Fin.elim0]
  | n+1 => (maps n).flatMap fun rest =>
    ((List.finRange 6).filter fun a => decide (∀ j, a ≠ rest j)).map fun a => Fin.cons a rest

private theorem mem_maps {n : ℕ} (f : Fin n → Fin 6) (inj : Injective f) : f ∈ maps n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    let rest (j : Fin n) := f j.succ
    apply List.mem_flatMap.mpr
    refine ⟨rest, ih rest (inj.comp (Fin.succ_injective n)), List.mem_map.mpr ⟨f 0,?_,?_⟩⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true fun j h =>
        j.succ_ne_zero (inj h).symm⟩
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i

private def walks (B : Input) : (d : ℕ) → List (Fin (d+1) → Fin 6)
  | 0 => maps 1
  | d+1 => (walks B d).flatMap fun rest =>
    ((List.finRange 6).filter fun a => B (rest 0) a != 0 && decide (∀ j, a ≠ rest j)).map
      fun a => Fin.cons a rest

private theorem mem_walks (B : Input) {d : ℕ} (v : Fin (d+1) → Fin 6) (inj : Injective v)
    (path : ∀ j : Fin d, B (v j.succ) (v j.castSucc) ≠ 0) : v ∈ walks B d := by
  induction d with
  | zero => exact mem_maps v inj
  | succ d ih =>
    let rest (j : Fin (d+1)) := v j.succ
    apply List.mem_flatMap.mpr
    refine ⟨rest, ih rest (inj.comp (Fin.succ_injective _)) (fun j => path j.succ),
      List.mem_map.mpr ⟨v 0,?_,?_⟩⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true fun j h =>
        j.succ_ne_zero (inj h).symm⟩⟩
      exact bne_iff_ne.mpr (path 0)
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i

def cycleAccepts (B : Input) : Bool :=
  (List.finRange 6).all fun d => (walks B d.val).all fun v => decide (cycleTest B d v)

private theorem cycleAccepts_spec (B : Input) : cycleAccepts B = true ↔ ∀ d v, cycleTest B d v := by
  simp only [cycleAccepts, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  refine ⟨fun h d v inj edges => h d v (mem_walks B v inj ?_) inj edges, fun h d v _ => h d v⟩
  intro j
  have edge := (edges j.castSucc).2
  rwa [show finRotate _ j.castSucc = j.succ from finRotate_of_lt j.isLt] at edge

private def hasCopy (s : Seed) (B : Input) : Bool :=
  (maps s.rows.length).any fun f => decide (placement s B f)

private theorem hasCopy_spec (s : Seed) (B : Input) : hasCopy s B = true ↔ copyTest s B := by
  simp only [hasCopy, List.any_eq_true, decide_eq_true_eq, copyTest]
  exact ⟨fun ⟨f,_,h⟩ => ⟨f,h⟩, fun ⟨f,h⟩ => ⟨f,mem_maps f h.1,h⟩⟩

/-- Finite decision on signed integer data. All nonempty cycle lengths through
six are tested, and length one is excluded by the distinct-endpoints test. -/
def accepts (B : Input) : Bool :=
  cycleAccepts B && catalogue.all (fun s => !(hasCopy s B))

/-- A transitive permutation has cyclic coordinates beginning at any vertex. -/
private theorem cyclic_coordinates {I : Type} [Fintype I] [Nonempty I] (p : Equiv.Perm I)
    (orbit : ∀ i j, ∃ n : ℕ, p^[n] i = j) :
    ∃ d : ℕ, ∃ e : Fin (d+1) ≃ I, ∀ i, e (finRotate _ i) = p (e i) := by
  classical
  let a : I := Classical.arbitrary _
  have periodic : a ∈ periodicPts p := by
    rw [injective_iff_periodicPts_eq_univ.mp p.injective]
    trivial
  obtain ⟨d, size⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts periodic).ne'
  let f (i : Fin (d+1)) := p^[i.val] a
  have inj : Injective f := by
    intro i j h
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (by simpa [size] using i.isLt)
      (by simpa [size] using j.isLt) h)
  have sur : Surjective f := by
    intro j
    obtain ⟨n, eq⟩ := orbit a j
    refine ⟨⟨n % minimalPeriod p a, by have h := Nat.mod_lt n (minimalPeriod_pos_of_mem_periodicPts periodic); omega⟩, ?_⟩
    exact iterate_mod_minimalPeriod_eq.trans eq
  refine ⟨d, Equiv.ofBijective f ⟨inj, sur⟩, fun i => ?_⟩
  change p^[(finRotate _ i).val] a = p (p^[i.val] a)
  rw [coe_finRotate]
  split_ifs with hi
  · subst i
    simpa only [iterate_zero_apply, Fin.val_last, ← iterate_succ_apply', ← size] using
      (iterate_minimalPeriod (f := (p : I → I)) (x := a)).symm
  · exact iterate_succ_apply' _ _ _

private theorem cycles_iff (B : Input) (A : Interaction) (hn : ∀ i, A i i < 0)
    (signs : SameSigns (fun i j => (B i j : ℝ)) A) :
    (∀ d v, cycleTest B d v) ↔ Admissible (graph A hn) := by
  have neg (i j) : B i j < 0 ↔ A i j < 0 := (Int.cast_lt_zero (R := ℝ)).symm.trans (signs i j).1
  have pos (i j) : 0 < B i j ↔ 0 < A i j := (Int.cast_pos (R := ℝ)).symm.trans (signs i j).2
  have nz (i j) : B i j ≠ 0 ↔ A i j ≠ 0 := by
    rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, neg, pos]
  constructor
  · intro tests I _ _ v p orbit edges
    obtain ⟨d,e,next⟩ := cyclic_coordinates p orbit
    have bd := Fintype.card_le_of_injective _ (v.injective.comp e.injective)
    change Fintype.card (Fin (d+1)) ≤ Fintype.card (Fin 6) at bd
    simp only [Fintype.card_fin] at bd
    let idx : Fin 6 := ⟨d, by omega⟩
    obtain ⟨i, hi, unique⟩ := tests idx (fun j => v (e j)) (v.injective.comp e.injective)
      (fun j => by
        change v (e j) ≠ v (e (finRotate _ j)) ∧ B (v (e (finRotate _ j))) (v (e j)) ≠ 0
        erw [next j]
        exact ⟨(edges _).1, (nz _ _).mpr (edges _).2⟩)
    refine ⟨e i, ?_, ?_⟩
    · change B (v (e (finRotate _ i))) (v (e i)) < 0 at hi
      erw [next i] at hi
      exact (neg _ _).mp hi
    · intro j hj
      obtain ⟨k,rfl⟩ := e.surjective j
      apply congrArg e
      exact unique k (by change B (v (e (finRotate _ k))) (v (e k)) < 0; erw [next k]; exact (neg _ _).mpr hj)
  · intro ha d v inj edges
    have orbit (i j : Fin (d.val+1)) : ∃ n : ℕ, (finRotate _)^[n] i = j := by
      refine ⟨(j-i).val, ?_⟩
      rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
      abel
    obtain ⟨i, hi, unique⟩ := ha ⟨v,inj⟩ (finRotate _) orbit
      (fun j => ⟨(edges j).1, (nz _ _).mp (edges j).2⟩)
    exact ⟨i, (neg _ _).mpr hi, fun j h => unique j ((neg _ _).mp h)⟩

private theorem copies_iff (s : Seed) (B : Input) (A : Interaction) (hn : ∀ i, A i i < 0)
    (signs : SameSigns (fun i j => (B i j : ℝ)) A) :
    copyTest s B ↔ Embeds s.graph (graph A hn) := by
  have neg (i j) : B i j < 0 ↔ A i j < 0 := (Int.cast_lt_zero (R := ℝ)).symm.trans (signs i j).1
  have pos (i j) : 0 < B i j ↔ 0 < A i j := (Int.cast_pos (R := ℝ)).symm.trans (signs i j).2
  constructor
  · rintro ⟨f, inj, ok⟩
    refine ⟨⟨f,inj⟩, fun i j ne => ?_⟩
    erw [matrix_eq_code s i j]
    exact ⟨fun h => (pos _ _).mp ((ok i j ne).1 (by exact_mod_cast h)),
      fun h => (neg _ _).mp ((ok i j ne).2 (by exact_mod_cast h))⟩
  · rintro ⟨f, ok⟩
    refine ⟨f, f.injective, fun i j ne => ?_⟩
    have h := ok i j ne
    erw [matrix_eq_code s i j] at h
    exact ⟨fun hp => (pos _ _).mpr (h.1 (by exact_mod_cast hp)),
      fun hm => (neg _ _).mpr (h.2 (by exact_mod_cast hm))⟩

theorem cycleAccepts_iff (B : Input) (A : Interaction) (hn : ∀ i, A i i < 0)
    (signs : SameSigns (fun i j => (B i j : ℝ)) A) :
    cycleAccepts B = true ↔ Admissible (graph A hn) :=
  (cycleAccepts_spec B).trans (cycles_iff B A hn signs)

/-- The decision returns the mathematical graph criterion for every sign
realization, including every placement of every one of the 49 generators. -/
theorem accepts_iff (B : Input) (A : Interaction) (hn : ∀ i, A i i < 0)
    (signs : SameSigns (fun i j => (B i j : ℝ)) A) :
    accepts B = true ↔ Criterion (graph A hn) := by
  simp only [accepts, Bool.and_eq_true_iff, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, hasCopy_spec, Criterion, cycleAccepts_iff B A hn signs,
    copies_iff _ B A hn signs]

end Maths.SixSpeciesClassification.GraphDecision

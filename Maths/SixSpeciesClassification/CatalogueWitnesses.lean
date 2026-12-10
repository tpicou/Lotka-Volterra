import Maths.SixSpeciesClassification.Classification

/-! The three explicit failure theorems apply to the exact sign rows of
their named catalogue entries, including all zeros in those rows. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample

private def named (s : Seed) := s.name = "M1-out2-5-pos".toList ∨
  s.name = "T1".toList ∨ s.name = "T2".toList

private def exactSigns (s : Seed) (Q : Fin 6 → Fin 6 → ℚ) : Prop :=
  ∀ i j : Fin 6, (((s.integerEntry i j : ℤ) : ℚ) < 0 ↔ Q i j < 0) ∧
    (0 < ((s.integerEntry i j : ℤ) : ℚ) ↔ 0 < Q i j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem table_matches : ∀ s ∈ catalogue, named s →
    s.rows.length = 6 ∧
    (exactSigns s (fun i j => (witnessA i j : ℚ)) ∨ exactSigns s (SchurCycle.six 1).A ∨
      exactSigns s (SchurCycle.six (-1)).A) := by
  unfold named exactSigns
  decide +kernel

private theorem real_matches {s : Seed} {Q : Fin 6 → Fin 6 → ℚ} {M : Interaction}
    (hm : exactSigns s Q) (eq : ∀ i j, (Q i j : ℝ) = M i j) :
    SameSigns (fun i j => (s.integerEntry i j : ℝ)) M := by
  intro i j
  change (((s.integerEntry i j : ℤ) : ℝ) < 0 ↔ M i j < 0) ∧
    (0 < ((s.integerEntry i j : ℤ) : ℝ) ↔ 0 < M i j)
  rw [← eq]
  exact_mod_cast hm i j

/-- Nonpermanence for the actual named rows in the published table. The
permutation can be any simultaneous relabeling. The predicate is qualitative,
so each obstructed sign class has a failing realization. -/
theorem named_catalogue_witnesses {s : Seed} (hs : s ∈ catalogue)
    (which : s.name = "M1-out2-5-pos".toList ∨ s.name = "T1".toList ∨ s.name = "T2".toList)
    (σ : Equiv.Perm (Fin 6)) :
    ¬ QualitativelyPermanent (relabel σ (fun i j => (s.integerEntry i j : ℝ))) := by
  let A : Interaction := fun i j => (s.integerEntry i j : ℝ)
  have alt : SameSigns A realWitness ∨ SameSigns A (SchurCycle.six 1).A ∨
      SameSigns A (SchurCycle.six (-1)).A := by
    obtain ⟨_,hw | ht | ht⟩ := table_matches s hs which
    · exact Or.inl (real_matches hw (fun _ _ => by simp [realWitness]))
    · exact Or.inr (Or.inl (real_matches ht (fun i j => by
        fin_cases i <;> fin_cases j <;> norm_num [SchurCycle.six])))
    · exact Or.inr (Or.inr (real_matches ht (fun i j => by
        fin_cases i <;> fin_cases j <;> norm_num [SchurCycle.six])))
  intro h
  exact (three_catalogued_failures (A := A) (fun i => by simp [A,Seed.integerEntry]) alt).1
    ((qualitative_relabel_iff σ A).mp h)

end Maths.SixSpeciesClassification

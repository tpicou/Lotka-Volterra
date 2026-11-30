import Maths.SixSpeciesClassification.PrincipalGrowth

/-! Positivity of arbitrary principal restrictions of a recursively
principal-positive matrix, including the empty restriction. -/
namespace Maths.SixSpeciesClassification.PrincipalRestriction
open Matrix PrincipalGrowth
noncomputable section

/-- The recursive deletion property covers every injectively indexed
principal submatrix, with no nonemptiness assumption on its index type. -/
theorem det_submatrix_pos {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Square n) (hA : PrincipalPositive n A)
    (e : ι → Fin n) (he : Function.Injective e) :
    0 < (A.submatrix e e).det := by
  induction n with
  | zero =>
    letI : IsEmpty ι := ⟨fun i => Fin.elim0 (e i)⟩
    simp
  | succ n ih =>
    by_cases hs : Function.Surjective e
    · let eqv : ι ≃ Fin (n+1) := Equiv.ofBijective e ⟨he, hs⟩
      change 0 < (A.submatrix eqv eqv).det
      rw [Matrix.det_submatrix_equiv_self]
      exact hA.1
    · simp only [Function.Surjective, not_forall, not_exists] at hs
      obtain ⟨i, hi⟩ := hs
      have hex (j : ι) : ∃ k : Fin n, i.succAbove k = e j :=
        Fin.exists_succAbove_eq (hi j)
      choose f hf using hex
      have hinj : Function.Injective f := by
        intro j k h
        apply he
        rw [← hf j, ← hf k, h]
      have hmatrix : A.submatrix e e =
          (A.submatrix i.succAbove i.succAbove).submatrix f f := by
        ext j k
        simp only [Matrix.submatrix_apply]
        rw [hf j, hf k]
      rw [hmatrix]
      exact ih (A.submatrix i.succAbove i.succAbove) (hA.2 i) f hinj

/-- Face subtypes retain a positive determinant, also for the empty face. -/
theorem det_finset_pos {n : ℕ} (A : Square n)
    (hA : PrincipalPositive n A) (S : Finset (Fin n)) :
    0 < (A.submatrix (fun i : S => (i : Fin n))
      (fun i : S => (i : Fin n))).det :=
  det_submatrix_pos A hA (fun i : S => (i : Fin n)) Subtype.val_injective

end
end Maths.SixSpeciesClassification.PrincipalRestriction

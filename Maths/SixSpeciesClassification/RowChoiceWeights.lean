import Maths.SixSpeciesClassification.PrincipalGrowth

/-! A common strictly positive vector for finitely many choices at each row.
A choice of one inequality per target gives a matrix with nonpositive
off-diagonal entries. If every such matrix has positive principal minors,
one vector satisfies all inequalities with right hand side one. -/
namespace Maths.SixSpeciesClassification.RowChoiceWeights
open PrincipalGrowth
open scoped Matrix

theorem reflects_nonnegative {n : ℕ} (M : Square n) (principal : PrincipalPositive n M)
    (off : ∀ i j, i ≠ j → M i j ≤ 0) (x : Fin n → ℝ)
    (image : ∀ i, 0 ≤ (M *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  let y : Fin n → ℝ := fun i => min (x i) 0
  have nonpos (i) : y i ≤ 0 := min_le_right _ _
  intro k
  by_contra! neg
  have nz : y ≠ 0 := by
    intro h
    have hk : y k < 0 := lt_of_le_of_lt (min_le_left _ _) neg
    exact hk.ne (congrFun h k)
  obtain ⟨i,hit⟩ := sign_of_nonzero M principal y nz
  have h : y i ≠ 0 := fun e => by simp [e] at hit
  have he : y i = x i := min_eq_left (le_of_not_gt (fun a => h (min_eq_right a.le)))
  have comp : (M *ᵥ x) i ≤ (M *ᵥ y) i := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · subst j
      rw [he]
    exact mul_le_mul_of_nonpos_left (min_le_left _ _) (off i j e)
  exact hit.not_ge (mul_nonpos_of_nonpos_of_nonneg (nonpos i) ((image i).trans comp))

/-- The choices may depend on the target row. The vector p is common to
all choices, including choices made at different rows simultaneously. -/
theorem common_weights {n : ℕ} {S : Fin (n+1) → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (a : (i : Fin (n+1)) → S i → Fin (n+1) → ℝ)
    (off : ∀ i s j, i ≠ j → a i s j ≤ 0)
    (principal : ∀ σ : ∀ i, S i,
      PrincipalPositive (n+1) (fun i j => a i (σ i) j)) :
    ∃ p : Fin (n+1) → ℝ, (∀ i, 0 < p i) ∧
      ∀ i s, 1 ≤ ∑ j, a i s j * p j := by
  classical
  let M (σ : ∀ i, S i) : Square (n+1) := fun i j => a i (σ i) j
  let one : Fin (n+1) → ℝ := fun _ => 1
  let x (σ : ∀ i, S i) := (M σ)⁻¹ *ᵥ one
  have solve (σ : ∀ i, S i) : M σ *ᵥ x σ = one := by
    have pos : 0 < (M σ).det := (principal σ).1
    unfold x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr pos.ne'),
      Matrix.one_mulVec]
  have nn (σ : ∀ i, S i) := reflects_nonnegative (M σ) (principal σ)
    (fun i j => off i (σ i) j) (x σ) (fun i => by rw [solve]; exact zero_le_one)
  let total (σ : ∀ i, S i) := ∑ i, x σ i
  obtain ⟨σ,_,best⟩ := Finset.exists_max_image Finset.univ total Finset.univ_nonempty
  refine ⟨x σ,?_,?_⟩
  · intro i
    by_contra! hi
    have zero : x σ i = 0 := le_antisymm hi (nn σ i)
    have h : (M σ *ᵥ x σ) i ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_nonpos
      intro j _
      by_cases e : i = j
      · subst j
        rw [zero, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (off i (σ i) j e) (nn σ j)
    rw [solve] at h
    exact one_pos.not_ge h
  · intro i s
    by_contra! small
    let τ := Function.update σ i s
    have bad : (M τ *ᵥ x σ) i < 1 := by
      change (∑ j, a i (τ i) j * x σ j) < 1
      simpa only [τ, Function.update_self] using small
    have order : ∀ j, (M τ *ᵥ x σ) j ≤ 1 := by
      intro j
      by_cases e : j = i
      · subst j
        exact bad.le
      have eq : M τ j = M σ j := by
        funext k
        change a j (τ j) k = a j (σ j) k
        rw [show τ j = σ j from Function.update_of_ne e _ _]
      exact le_of_eq ((congrArg (fun r => r ⬝ᵥ x σ) eq).trans (congrFun (solve σ) j))
    have diff := reflects_nonnegative (M τ) (principal τ) (fun j k => off j (τ j) k)
      (x τ - x σ) (fun j => by
        rw [Matrix.mulVec_sub, solve, Pi.sub_apply]
        exact sub_nonneg.mpr (order j))
    have le (j) : x σ j ≤ x τ j := sub_nonneg.mp (diff j)
    have ne : x σ ≠ x τ := by
      intro e
      rw [e,solve] at bad
      exact (lt_irrefl (1 : ℝ)) bad
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    exact (best τ (Finset.mem_univ _)).not_gt
      (Finset.sum_lt_sum (fun j _ => le j) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (le j) hj⟩)

end Maths.SixSpeciesClassification.RowChoiceWeights

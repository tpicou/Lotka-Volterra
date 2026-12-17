import Maths.SixSpeciesClassification.AdmissibleFlow
import Maths.SixSpeciesClassification.PrincipalGrowth

/-! The one-negative-edge condition implies positive principal minors of
the negative interaction matrix. A nonzero kernel vector would select a
cycle of sign-aligned terms. A nonpositive determinant could be made zero
by increasing a single diagonal entry. -/
namespace Maths.SixSpeciesClassification
open Maths.Counterexample Matrix PrincipalGrowth
open RelayChain.Obstructions (Admissible)

private theorem no_aligned_cycle {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (u : State) (x : ℕ → Fin 6)
    (steps : ∀ k < 6, 0 < B (x (k+1)) (x k) * u (x (k+1)) * u (x k)) : False := by
  classical
  obtain ⟨d,v,step⟩ := cycle_of_six_steps (fun i j => 0 < B i j * u i * u j) x steps
  let p := finRotate (d+1)
  have orbit (i j : Fin (d+1)) : ∃ n : ℕ, p^[n] i = j := by
    refine ⟨(j-i).val, ?_⟩
    unfold p
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    abel
  let a := fun i => B (v (p i)) (v i)
  have aligned (i) : 0 < a i * u (v (p i)) * u (v i) := step i
  have nz (i) : a i ≠ 0 := by
    intro z
    simpa [z] using aligned i
  obtain ⟨i,negative,unique⟩ := ha v p orbit (fun i => ⟨by
    intro eq
    have h := step i
    change v i = v (p i) at eq
    change 0 < B (v (p i)) (v i) * u (v (p i)) * u (v i) at h
    rw [eq,mul_assoc] at h
    exact (mul_nonpos_of_nonpos_of_nonneg (hn _).le (mul_self_nonneg _)).not_gt h,nz i⟩)
  have rest : 0 < ∏ j ∈ Finset.univ.erase i, a j := by
    apply Finset.prod_pos
    intro j hj
    exact lt_of_le_of_ne (le_of_not_gt (fun neg => (Finset.mem_erase.mp hj).1 (unique j neg))) (nz j).symm
  have negprod : (∏ j, a j) < 0 := by
    rw [← Finset.mul_prod_erase _ a (Finset.mem_univ i)]
    exact mul_neg_of_neg_of_pos negative rest
  have pos := Finset.prod_pos (s := Finset.univ) (fun j _ => aligned j)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Equiv.prod_comp p (fun j => u (v j)),mul_assoc] at pos
  exact (mul_nonpos_of_nonpos_of_nonneg negprod.le (mul_self_nonneg _)).not_gt pos

private theorem det_shift {n : ℕ} (A : Square (n+1)) (i : Fin (n+1)) (u : ℝ) :
    (A + diagonal (fun j => if j = i then u else 0)).det =
      A.det + u * (A.submatrix i.succAbove i.succAbove).det := by
  let C := A + diagonal (fun j => if j = i then u else 0)
  have minor (j : Fin (n+1)) :
      C.submatrix i.succAbove j.succAbove = A.submatrix i.succAbove j.succAbove := by
    ext k l
    simp [C,submatrix_apply,diagonal_apply,Fin.succAbove_ne]
  have sign : (-1:ℝ)^((i:ℕ)+i) = 1 := by rw [← two_mul, pow_mul]; norm_num
  rw [det_succ_row C i,det_succ_row A i]
  simp_rw [minor,C,Matrix.add_apply,mul_add,add_mul]
  rw [Finset.sum_add_distrib]
  simp [diagonal_apply,mul_ite,ite_mul,sign]

private theorem nonsingular_restriction {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) {n : ℕ} (e : Fin n ↪ Fin 6)
    (δ : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ δ i) :
    ((Matrix.submatrix (-B) e e) + diagonal δ).det ≠ 0 := by
  classical
  let C := (Matrix.submatrix (-B) e e) + diagonal δ
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro y z eq
  by_contra ne
  let u := y-z
  have kernel : C *ᵥ u = 0 := by rw [show u = y-z from rfl,mulVec_sub,show C *ᵥ y = C *ᵥ z from eq,sub_self]
  let S := {i : Fin n // u i ≠ 0}
  have start : Nonempty S := by
    by_contra! empty
    apply ne
    funext i
    exact sub_eq_zero.mp (show u i = 0 from by_contra (fun h => isEmptyElim (⟨i,h⟩ : S)))
  have previous (i : S) : ∃ j : S, 0 < B (e i.val) (e j.val) * u i.val * u j.val := by
    have h := congrFun kernel i.val
    simp only [C,add_mulVec,Pi.add_apply,mulVec_diagonal,Pi.zero_apply] at h
    have neg : ((Matrix.submatrix (-B) e e) *ᵥ u) i.val * u i.val ≤ 0 := by
      rw [eq_neg_of_add_eq_zero_left h,neg_mul,mul_assoc]
      exact neg_nonpos.mpr (mul_nonneg (nonneg _) (mul_self_nonneg _))
    change (∑ j, -B (e i.val) (e j) * u j) * u i.val ≤ 0 at neg
    rw [Finset.sum_mul] at neg
    by_contra! no
    apply neg.not_gt
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : u j = 0
      · simp [hj]
      · have le := no ⟨j,hj⟩
        rw [neg_mul,neg_mul,mul_right_comm]
        exact neg_nonneg.mpr le
    · exact ⟨i.val,Finset.mem_univ _,by
        rw [mul_assoc]
        exact mul_pos (neg_pos.mpr (hn _)) (mul_self_pos.mpr i.property)⟩
  choose prev hit using previous
  let path (k : ℕ) : S := prev^[6-k] (Classical.choice start)
  let label : State := Function.extend e u (fun _ => 0)
  apply no_aligned_cycle hn ha label (fun k => e (path k).val)
  intro k hk
  have step : path k = prev (path (k+1)) := by
    unfold path
    rw [show 6-k = (6-(k+1))+1 by omega,Function.iterate_succ_apply']
  simp only [label,e.injective.extend_apply]
  rw [step]
  exact hit _

theorem principal_of_admissible {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) : PrincipalPositive 6 (-B) := by
  have all (n : ℕ) (e : Fin n ↪ Fin 6) : PrincipalPositive n ((Matrix.submatrix (-B) e e)) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      let A := (Matrix.submatrix (-B) e e)
      have minors (i : Fin (n+1)) :
          PrincipalPositive n (A.submatrix i.succAbove i.succAbove) :=
        ih (Function.Embedding.trans ⟨i.succAbove,Fin.succAbove_right_injective⟩ e)
      refine ⟨?_,minors⟩
      let i : Fin (n+1) := 0
      let D := (A.submatrix i.succAbove i.succAbove).det
      have pos : 0 < D := by
        cases n with
        | zero => simp [D]
        | succ m => exact (minors i).1
      by_contra! le
      let u := -A.det / D
      have nn : 0 ≤ u := div_nonneg (neg_nonneg.mpr le) pos.le
      apply nonsingular_restriction hn ha e (fun j => if j = i then u else 0)
        (fun j => by split <;> first | exact nn | exact le_rfl)
      rw [det_shift]
      change A.det + (-A.det / D) * D = 0
      rw [div_mul_cancel₀ _ pos.ne',add_neg_cancel]
  exact all 6 (Function.Embedding.refl _)

end Maths.SixSpeciesClassification

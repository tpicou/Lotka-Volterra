import Maths.SixSpeciesClassification.CondensedGroupRing
import Maths.SixSpeciesClassification.PrincipalRestriction

/-! Transport a strict ring estimate under a simultaneous relabelling,
or a relabelling followed by transposition and reversal of the ring. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Matrix PrincipalGrowth
noncomputable section

/-- σ takes the original catalogue labels to the given realization.
π takes the same catalogue labels to the template labels. -/
def mapped (A : Matrix (Fin 6) (Fin 6) ℝ) (σ π : Equiv.Perm (Fin 6)) (rev : Bool) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if rev then A (σ (π.symm j)) (σ (π.symm i)) else A (σ (π.symm i)) (σ (π.symm j))

private theorem principal_on {n : Nat} (A : Square 6) (h : PrincipalPositive 6 A)
    (f : Fin n → Fin 6) (inj : Function.Injective f) (rev : Bool) :
    PrincipalPositive n ((if rev then Aᵀ else A).submatrix f f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,fun i => ih (f ∘ i.succAbove) (inj.comp Fin.succAbove_right_injective)⟩
    cases rev
    · exact PrincipalRestriction.det_submatrix_pos A h f inj
    · change 0 < (A.submatrix f f)ᵀ.det
      rw [Matrix.det_transpose]
      exact PrincipalRestriction.det_submatrix_pos A h f inj

theorem mapped_principal (A : Matrix (Fin 6) (Fin 6) ℝ) (σ π : Equiv.Perm (Fin 6))
    (rev : Bool) (h : PrincipalPositive 6 A) :
    PrincipalPositive 6 (mapped A σ π rev) := by
  let e := π.symm.trans σ
  cases rev
  · exact principal_on A h e e.injective false
  · exact principal_on A h e e.injective true

theorem mapped_inverse (A : Matrix (Fin 6) (Fin 6) ℝ) (σ π : Equiv.Perm (Fin 6))
    (rev : Bool) : (mapped A σ π rev)⁻¹ = mapped A⁻¹ σ π rev := by
  let e := π.symm.trans σ
  cases rev
  · exact Matrix.inv_submatrix_equiv A e e
  · change (Aᵀ.submatrix e e)⁻¹ = (A⁻¹)ᵀ.submatrix e e
    rw [Matrix.inv_submatrix_equiv,Matrix.transpose_nonsing_inv]

variable {R : Type*} [Fintype R]

/-- When the order is reversed the image of the edge i → step i starts
at ρ (step i). Transposition then restores the forward crossing entry.
Both products use this same edge permutation. -/
private theorem reindex_estimate (C D : Fin 6 → Fin 6 → ℝ)
    (r t : R ↪ Fin 6) (step ρ : Equiv.Perm R) (rev : Bool)
    (entries : ∀ i j, D (t (ρ i)) (t (ρ j)) =
      if rev then C (r j) (r i) else C (r i) (r j))
    (matchStep : ∀ i, ρ (step i) = (if rev then step.symm else step) (ρ i))
    (bounds : RingEstimate t step D) : RingEstimate r step C := by
  let edge := if rev then step.trans ρ else ρ
  let a (i) := C (r i) (r i) * C (r (step i)) (r (step i))
  let b (i) := C (r i) (r (step i))
  let c (i) := C (r (step i)) (r i)
  let x (i) := D (t i) (t i) * D (t (step i)) (t (step i))
  let y (i) := D (t i) (t (step i))
  let z (i) := D (t (step i)) (t i)
  have mapped_edges (i : R) : x (edge i) = a i ∧ y (edge i) = b i ∧ z (edge i) = c i := by
    cases rev with
    | false =>
      have he : step (ρ i) = ρ (step i) := (matchStep i).symm
      simp only [edge,Bool.false_eq_true,ite_false, x,y,z,a,b,c,he,entries,and_self]
    | true =>
      have he : step (ρ (step i)) = ρ i := by
        rw [matchStep]
        exact step.apply_symm_apply _
      simp only [edge,ite_true,Equiv.trans_apply,x,y,z,a,b,c,he,entries,mul_comm,and_self]
  have ha (i) := (mapped_edges i).1
  have hb (i) := (mapped_edges i).2.1
  have hc (i) := (mapped_edges i).2.2
  constructor
  · intro i
    have h := bounds.diag (ρ i)
    rw [entries] at h
    simpa using h
  · intro i
    have h := bounds.minor (edge i)
    change 0 ≤ x (edge i) - y (edge i) * z (edge i) at h
    rw [ha,hb,hc] at h
    exact h
  · intro pos
    have crossing (i) : 0 < y i := by
      obtain ⟨j,rfl⟩ := edge.surjective i
      rw [hb]
      exact pos j
    have h := bounds.strict crossing
    change (∏ i, (y i)^2) < ∏ i, (Real.sqrt (x i) + Real.sqrt (x i - y i * z i))^2 at h
    rw [← Equiv.prod_comp edge (fun i => (y i)^2),
      ← Equiv.prod_comp edge (fun i => (Real.sqrt (x i) + Real.sqrt (x i - y i * z i))^2)] at h
    simp only [ha,hb,hc] at h
    exact h

theorem transport_ring (A : Matrix (Fin 6) (Fin 6) ℝ)
    (r t : R ↪ Fin 6) (step : Equiv.Perm R) (σ π : Equiv.Perm (Fin 6))
    (ρ : Equiv.Perm R) (rev : Bool)
    (matchRows : ∀ i, π (r i) = t (ρ i))
    (matchStep : ∀ i, ρ (step i) = (if rev then step.symm else step) (ρ i))
    (bounds : RingEstimate t step (fun i j => (mapped A σ π rev)⁻¹ i j)) :
    RingEstimate r step (fun i j => A⁻¹ (σ i) (σ j)) := by
  refine reindex_estimate _ _ r t step ρ rev ?_ matchStep bounds
  intro i j
  rw [mapped_inverse]
  simp only [← matchRows,mapped,Matrix.of_apply,Equiv.symm_apply_apply]

end
end Maths.SixSpeciesClassification.CondensedReturns

import Maths.Counterexample.Counterexample
import Maths.SixSpeciesClassification.PrincipalGrowth

/-! The inverse balance used in the grouped ring proof, in the given units
of population and time and with catalogue coordinates mapped by σ. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample
open scoped Matrix

/-- The affine identity holds for every population vector. In particular x
may be a formal equilibrium restricted to any face. -/
theorem equilibrium_balance (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r q x : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∀ i, perCapita B r q i = 0) (i : Fin 6) :
    q (σ i) - x (σ i) = ∑ j,
      (Matrix.of (-B))⁻¹ (σ i) (σ j) * perCapita B r x (σ j) := by
  let M : Matrix (Fin 6) (Fin 6) ℝ := -B
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr principal.1.ne'
  have rates : perCapita B r x = M *ᵥ (q-x) := by
    funext j
    have h := eq j
    unfold perCapita at h ⊢
    change _ = ∑ k, (-B j k) * (q k - x k)
    simp only [neg_mul,mul_sub,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
    linarith only [h]
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun j => M⁻¹ (σ i) j * perCapita B r x j)).symm
  change (q - x) (σ i) = (M⁻¹ *ᵥ perCapita B r x) (σ i)
  rw [rates,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec]

end Maths.SixSpeciesClassification.CondensedReturns

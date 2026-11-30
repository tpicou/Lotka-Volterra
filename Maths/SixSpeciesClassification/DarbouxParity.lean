import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Even support for a homogeneous Lotka–Volterra Darboux form

The index type is split into the support and its complement. The equilibrium
identity below is obtained by subtracting the common cofactor from the
per-capita growth on each resident row.
-/
namespace Maths.SixSpeciesClassification.DarbouxParity

open Matrix
open scoped Matrix

/-- Full row independence forces the support skew matrix to be invertible
when the equilibrium cofactor is nonzero. -/
theorem support_isUnit {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J]
    [DecidableEq E] (A : Matrix (J ⊕ E) (J ⊕ E) ℝ) (K : Matrix J J ℝ)
    (c z : J → ℝ) (l : J ⊕ E → ℝ) (h : ℝ) (full : IsUnit A)
    (coeff : ∀ i, c i ≠ 0) (hn : h ≠ 0) (skew : Kᵀ = -K)
    (inside : ∀ i j, c i * A (.inl i) (.inl j) = c i * l (.inl j) + K i j)
    (outside : ∀ i j, A (.inl i) (.inr j) = l (.inr j))
    (steady : K *ᵥ z = (-h) • c) : IsUnit K := by
  have kernel (v : J → ℝ) (hv : K *ᵥ v = 0) : v = 0 := by
    have left : v ᵥ* K = 0 := by
      rw [← vecMul_transpose] at hv
      simpa [skew, vecMul_neg] using hv
    have orth : v ⬝ᵥ c = 0 := by
      have a := dotProduct_mulVec v K z
      rw [left, zero_dotProduct, steady, dotProduct_smul] at a
      exact (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr hn)
    let w : (J ⊕ E) → ℝ := Sum.elim (fun i => v i * c i) (fun _ => 0)
    have annih : w ᵥ* A = 0 := by
      funext t
      change (∑ i, w i * A i t) = 0
      rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      cases t with
      | inl j =>
        have L := congrFun left j
        change (∑ i, v i * K i j) = 0 at L
        calc
          _ = ∑ i, ((v i * c i) * l (.inl j) + v i * K i j) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [mul_assoc, inside]
            ring
          _ = 0 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, L, add_zero]
            change (v ⬝ᵥ c) * _ = 0
            rw [orth, zero_mul]
      | inr j =>
        simp_rw [outside]
        rw [← Finset.sum_mul]
        change (v ⬝ᵥ c) * _ = 0
        rw [orth, zero_mul]
    have wz : w = 0 := (vecMul_injective_iff_isUnit.mpr full) (by simpa using annih)
    funext i
    exact (mul_eq_zero.mp (congrFun wz (.inl i))).resolve_right (coeff i)
  apply mulVec_injective_iff_isUnit.mp
  intro u v huv
  exact sub_eq_zero.mp (kernel (u-v) (by rw [mulVec_sub, huv, sub_self]))

/-- An invertible real skew matrix has even order. -/
theorem even_of_skew_unit {J : Type*} [Fintype J] [DecidableEq J]
    (K : Matrix J J ℝ) (skew : Kᵀ = -K) (unit : IsUnit K) : Even (Fintype.card J) := by
  rcases Nat.even_or_odd (Fintype.card J) with e | o
  · exact e
  · have d := K.det_transpose
    rw [skew, det_neg, o.neg_one_pow] at d
    exact False.elim ((isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det K).mp unit)) (by linarith))

/-- Applied to a positive equilibrium, the signed-cut theorem supplies the
nonvanishing cofactor here. The equilibrium rows on the support and the
Darboux coefficient identities then force even support. -/
theorem support_even {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J]
    [DecidableEq E] (A : Matrix (J ⊕ E) (J ⊕ E) ℝ) (K : Matrix J J ℝ)
    (c : J → ℝ) (l z : J ⊕ E → ℝ) (a : ℝ) (full : IsUnit A)
    (coeff : ∀ i, c i ≠ 0) (hn : a + ∑ t, l t * z t ≠ 0) (skew : Kᵀ = -K)
    (inside : ∀ i j, c i * A (.inl i) (.inl j) = c i * l (.inl j) + K i j)
    (outside : ∀ i j, A (.inl i) (.inr j) = l (.inr j))
    (steady : ∀ i, a + ∑ t, A (.inl i) t * z t = 0) : Even (Fintype.card J) := by
  apply even_of_skew_unit K skew
  apply support_isUnit A K c (fun j => z (.inl j)) l _ full coeff hn skew inside outside
  funext i
  change (∑ j, K i j * z (.inl j)) = -(a + ∑ t, l t * z t) * c i
  have sums : c i * (∑ t, A (.inl i) t * z t) =
      c i * (∑ t, l t * z t) + ∑ j, K i j * z (.inl j) := by
    simp only [Fintype.sum_sum_type, mul_add, Finset.mul_sum]
    simp_rw [outside]
    have insideSum : (∑ j, c i * (A (.inl i) (.inl j) * z (.inl j))) =
        (∑ j, c i * (l (.inl j) * z (.inl j))) + ∑ j, K i j * z (.inl j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, inside]
      ring
    rw [insideSum]
    ring
  linarith only [sums, congrArg (fun t : ℝ => c i * t) (steady i)]


end Maths.SixSpeciesClassification.DarbouxParity

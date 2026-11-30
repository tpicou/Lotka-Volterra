import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Maths.SixSpeciesClassification.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pricing identities and complementary slackness for a finite occupation mixture. -/
namespace Maths.SixSpeciesClassification.OptimalMixtures

variable {I S : Type*} [Fintype I] [Fintype S]

/-- The sum of the nonnegative state and species slacks equals the primal-dual gap. -/
theorem price_gap (w : S → ℝ) (priceSlack : I → ℝ) (g : I → S → ℝ) (β : ℝ)
    (hw : ∑ s, w s = 1) :
    (∑ s, w s * ((∑ i, (1 + priceSlack i) * g i s) - β)) +
      (∑ i, priceSlack i * (-(∑ s, w s * g i s))) = (∑ i, ∑ s, w s * g i s) - β := by
  have hb : (∑ s, w s * β) = β := by rw [← Finset.sum_mul, hw, one_mul]
  have h : (∑ s, w s * ∑ i, (1 + priceSlack i) * g i s) =
      ∑ i, (1 + priceSlack i) * ∑ s, w s * g i s := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hb, h]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Positive state weights and negative species means force their respective
complementary multipliers to vanish when the primal-dual gap is zero. -/
theorem complementary (w slack : S → ℝ) (priceSlack b : I → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hs : ∀ s, 0 ≤ slack s)
    (hl : ∀ i, 0 ≤ priceSlack i) (hb : ∀ i, b i ≤ 0)
    (hgap : (∑ s, w s * slack s) + (∑ i, priceSlack i * (-b i)) = 0) :
    (∀ s, 0 < w s → slack s = 0) ∧ (∀ i, b i < 0 → priceSlack i = 0) := by
  have hS (s : S) := mul_nonneg (hw s) (hs s)
  have hI (i : I) := mul_nonneg (hl i) (neg_nonneg.mpr (hb i))
  have a := Finset.sum_nonneg (s := Finset.univ) (fun s _ => hS s)
  have c := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hI i)
  constructor
  · intro s hws
    have k := Finset.single_le_sum (fun j _ => hS j) (Finset.mem_univ s)
    have hz : w s * slack s = 0 := by linarith [hS s]
    exact (mul_eq_zero.mp hz).resolve_left hws.ne'
  · intro i hbi
    have k := Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)
    have hz : priceSlack i * (-b i) = 0 := by linarith [hI i]
    exact (mul_eq_zero.mp hz).resolve_right (neg_pos.mpr hbi).ne'

/-- A positive price can multiply a growth row while the matching coordinate
rescaling preserves the normalized self-interaction. -/
theorem scaled_growth (p x a : I → ℝ) (r c : ℝ) (hp : ∀ j, 0 < p j) :
    c*r + (∑ j, (c*a j/p j)*(p j*x j)) = c*(r + ∑ j, a j*x j) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  field_simp [(hp j).ne']

/-- On one nonzero supporting-price hyperplane, a convex mean uses at most
the dimension of the ambient rate space many original columns. -/
theorem exposed_support_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) (β : ℝ)
    (s : Set E) (hprice : ∀ x ∈ s, L x = β) {y : E} (hy : y ∈ convexHull ℝ s) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧ y ∈ convexHull ℝ (t : Set E) ∧
      t.card ≤ Module.finrank ℝ E := by
  classical
  let t := Caratheodory.minCardFinsetOfMemConvexHull hy
  have hsub : (t : Set E) ⊆ s := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hy
  have hi : AffineIndependent ℝ ((↑) : t → E) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hy
  have hspan : vectorSpan ℝ (Set.range ((↑) : t → E)) ≤ LinearMap.ker L := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    change L ((u : E) - (v : E)) = 0
    rw [map_sub, hprice _ (hsub u.property), hprice _ (hsub v.property), sub_self]
  have hproper : LinearMap.ker L ≠ ⊤ := fun h => hL (LinearMap.ker_eq_top.mp h)
  have hd := Submodule.finrank_lt hproper
  have hle := Submodule.finrank_mono hspan
  have hc := hi.card_le_finrank_succ
  rw [Fintype.card_coe] at hc
  exact ⟨t,hsub,Caratheodory.mem_minCardFinsetOfMemConvexHull hy,
    by omega⟩

/-- A sum of receiver inputs in one donor column is one common signed
multiple of that donor's abundance at every node. -/
theorem receiver_column_difference (coeff : I → ℝ) (x y : ℝ) :
    (∑ i, coeff i*x) - (∑ i, coeff i*y) = (∑ i, coeff i)*(x-y) := by
  rw [mul_sub, Finset.sum_mul, Finset.sum_mul]

/-- In any principal chart the replacement-row determinants give the exact
coordinate relation before division by the nonzero basis determinant. -/
theorem replacement_row_identity [DecidableEq I] (Q : Matrix I I ℝ) (v x : I → ℝ) :
    (∑ j, (Q.updateRow j v).det * (Q.mulVec x) j) =
      Q.det * (∑ j, v j*x j) := by
  have cof (k : I) : (∑ j, Q j k*(Q.updateRow j v).det) = Q.det*v k := by
    have h := congrFun (Matrix.mulVec_cramer Q.transpose v) k
    simpa [Matrix.mulVec, dotProduct, Matrix.cramer_transpose_apply] using h
  change (∑ j, (Q.updateRow j v).det * ∑ k, Q j k*x k) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (∑ j, (Q.updateRow j v).det * (Q j k*x k)) =
        (∑ j, Q j k*(Q.updateRow j v).det)*x k := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = Q.det*(v k*x k) := by rw [cof]; ring

end Maths.SixSpeciesClassification.OptimalMixtures

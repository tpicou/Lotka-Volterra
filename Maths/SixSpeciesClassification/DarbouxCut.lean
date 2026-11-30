import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Invariant homogeneous hyperplanes at positive Lotka–Volterra equilibria -/
namespace Maths.SixSpeciesClassification.DarbouxCut

/-- A positive and a negative coefficient force a strictly positive skew
entry across their cut, since the opposite sign would force two negative
off-diagonal interactions. -/
theorem cross_positive {ci cj di dj bij bji : ℝ} (hi : 0 < ci) (hj : cj < 0)
    (hdi : di < 0) (hdj : dj < 0) (hpair : 0 ≤ bij ∨ 0 ≤ bji)
    (hskew : ci * (bij - dj) = -(cj * (bji - di))) : 0 < ci * (bij - dj) := by
  rcases hpair with h | h
  · exact mul_pos hi (sub_pos.mpr (hdj.trans_le h))
  · rw [hskew]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hj (sub_pos.mpr (hdi.trans_le h)))

/-- Summing a skew kernel over the square of any finite set gives zero. -/
theorem sum_skew_square {ι : Type*} (s : Finset ι) (K : ι → ι → ℝ)
    (hk : ∀ i j, K i j = -K j i) : ∑ i ∈ s, ∑ j ∈ s, K i j = 0 := by
  have rev : (∑ i ∈ s, ∑ j ∈ s, K i j) = -(∑ i ∈ s, ∑ j ∈ s, K i j) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, -K j i := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hk i j
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith

/-- In a partial row sum of a skew kernel, only pairs leaving the set remain. -/
theorem sum_skew_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (K : ι → ι → ℝ) (hk : ∀ i j, K i j = -K j i) :
    (∑ i ∈ S, ∑ j, K i j) = ∑ i ∈ S, ∑ j ∈ Sᶜ, K i j := by
  calc
    _ = ∑ i ∈ S, ((∑ j ∈ S, K i j) + ∑ j ∈ Sᶜ, K i j) :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S (K i)).symm
    _ = _ := by rw [Finset.sum_add_distrib, sum_skew_square S K hk, zero_add]

/-- Weighted growth for any part of a homogeneous Darboux form is its
cofactor times that part plus the skew flux across the cut. -/
theorem partial_growth {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (A : ι → ι → ℝ) (r c l x : ι → ℝ) (a : ℝ)
    (linear : ∀ i, c i * r i = c i * a)
    (skew : ∀ i j, c i * (A i j - l j) = -(c j * (A j i - l i))) :
    (∑ i ∈ S, c i * x i * (r i + ∑ j, A i j * x j)) =
      (a + ∑ j, l j * x j) * (∑ i ∈ S, c i * x i) +
        ∑ i ∈ S, ∑ j ∈ Sᶜ, x i * (c i * (A i j - l j)) * x j := by
  let K (i j : ι) := x i * (c i * (A i j - l j)) * x j
  have kskew (i j : ι) : K i j = -K j i := by dsimp [K]; rw [skew i j]; ring
  rw [← sum_skew_rows S K kskew, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have row : ∑ j, K i j = (x i*c i) * ((∑ j, A i j*x j) - ∑ j, l j*x j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [K]; ring
  rw [row]
  nlinarith only [congrArg (fun t : ℝ => t*x i) (linear i)]


/-- The coefficient identities of a homogeneous Darboux polynomial force a
strictly negative cofactor at a positive equilibrium. Zero coefficients in
the linear form are allowed. -/
theorem cofactor_negative {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (r c l z : ι → ℝ)
    (a : ℝ) (hp : ∃ i, 0 < c i) (hn : ∃ j, c j < 0) (hz : ∀ i, 0 < z i)
    (diag : ∀ i, A i i < 0) (pairs : ∀ i j, i ≠ j → 0 ≤ A i j ∨ 0 ≤ A j i)
    (linear : ∀ i, c i * r i = c i * a) (square : ∀ i, c i * A i i = c i * l i)
    (skew : ∀ i j, c i * (A i j - l j) = -(c j * (A j i - l i)))
    (steady : ∀ i, r i + ∑ j, A i j * z j = 0) : a + ∑ j, l j * z j < 0 := by
  classical
  let P := Finset.univ.filter fun i => 0 < c i
  let K (i j : ι) := z i * (c i * (A i j - l j)) * z j
  have kskew (i j : ι) : K i j = -K j i := by
    dsimp [K]; rw [skew i j]; ring
  have active (i : ι) (hi : c i ≠ 0) : l i = A i i := (mul_left_cancel₀ hi (square i)).symm
  have crossing (i j : ι) (hi : 0 < c i) (hj : c j < 0) : 0 < K i j := by
    have hne : i ≠ j := fun he => (he ▸ hi).not_gt hj
    have h := cross_positive hi hj ((active i hi.ne') ▸ diag i) ((active j hj.ne) ▸ diag j)
      (pairs i j hne) (skew i j)
    exact mul_pos (mul_pos (hz i) h) (hz j)
  have cut (i : ι) (hi : i ∈ P) : 0 < ∑ j ∈ Pᶜ, K i j := by
    have hip := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := hn
    have hjP : j ∈ Pᶜ := by simpa [P] using hj.le
    apply Finset.sum_pos' _ ⟨j, hjP, crossing i j hip hj⟩
    intro k hk
    have hle : c k ≤ 0 := by simpa [P] using hk
    rcases hle.lt_or_eq with h | h
    · exact (crossing i k hip h).le
    · rw [kskew i k]; simp [K, h]
  obtain ⟨i, hi⟩ := hp
  have hiP : i ∈ P := by simp [P, hi]
  have positive : 0 < ∑ i ∈ P, ∑ j, K i j := by
    calc
      0 < ∑ i ∈ P, ∑ j ∈ Pᶜ, K i j := Finset.sum_pos' (fun i hi => (cut i hi).le)
        ⟨i, hiP, cut i hiP⟩
      _ = ∑ i ∈ P, ∑ j, K i j := (sum_skew_rows P K kskew).symm
  by_contra! hnonneg
  apply positive.not_ge
  apply Finset.sum_nonpos
  intro i hi
  have hc : 0 < c i := (Finset.mem_filter.mp hi).2
  have hr : r i = a := mul_left_cancel₀ hc.ne' (linear i)
  have hrow : ∑ j, A i j * z j - ∑ j, l j * z j ≤ 0 := by linarith [steady i]
  calc
    _ = (z i * c i) * (∑ j, A i j * z j - ∑ j, l j * z j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp [K]; ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (hz i) hc).le hrow

/-- A homogeneous Darboux identity on the nonnegative orthant, read on
individual axes and their pairwise sums, gives the linear, square and
skew mixed coefficient identities. -/
theorem coefficients {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (r c l : ι → ℝ) (a : ℝ)
    (tangent : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, c i * x i * (r i + ∑ j, A i j * x j)) =
        (∑ i, c i * x i) * (a + ∑ j, l j * x j)) :
    (∀ i, c i * r i = c i * a) ∧ (∀ i, c i * A i i = c i * l i) ∧
      ∀ i j, c i * (A i j - l j) = -(c j * (A j i - l i)) := by
  classical
  have axis (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      c i*t*(r i + A i i*t) = c i*t*(a+l i*t) := by
    let e : ι → ℝ := fun j => if i = j then t else 0
    have h := tangent e (fun j => by dsimp [e]; split <;> simp_all)
    simpa [e, mul_ite, ite_mul] using h
  have facts (i : ι) : c i * r i = c i * a ∧ c i * A i i = c i * l i := by
    constructor <;> nlinarith only [axis i 1 (by norm_num), axis i 2 (by norm_num)]
  refine ⟨fun i => (facts i).1, fun i => (facts i).2, fun i j => ?_⟩
  let e : ι → ℝ := fun k => (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have eval (v : ι → ℝ) : ∑ k, v k * e k = v i + v j := by
    simp [e, mul_add, mul_ite, Finset.sum_add_distrib]
  have ht := tangent e (fun k => by dsimp [e]; positivity)
  simp_rw [eval, mul_right_comm (c _) (e _) _] at ht
  rw [eval] at ht
  nlinarith only [ht, (facts i).1, (facts i).2, (facts j).1, (facts j).2]

/-- Every positive equilibrium lies on the mixed-sign invariant hyperplane
and has strictly negative cofactor. Both conclusions follow from the
polynomial identity; no invariance or attraction at the equilibrium is assumed. -/
theorem at_positive_equilibrium {ι : Type*} [Fintype ι] (A : ι → ι → ℝ)
    (r c l z : ι → ℝ) (a : ℝ) (hp : ∃ i, 0 < c i) (hn : ∃ j, c j < 0)
    (hz : ∀ i, 0 < z i) (diag : ∀ i, A i i < 0)
    (pairs : ∀ i j, i ≠ j → 0 ≤ A i j ∨ 0 ≤ A j i)
    (steady : ∀ i, r i + ∑ j, A i j * z j = 0)
    (tangent : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, c i * x i * (r i + ∑ j, A i j * x j)) =
        (∑ i, c i * x i) * (a + ∑ j, l j * x j)) :
    (a + ∑ j, l j * z j < 0) ∧ ∑ i, c i * z i = 0 := by
  obtain ⟨linear, square, skew⟩ := coefficients A r c l a tangent
  have neg := cofactor_negative A r c l z a hp hn hz diag pairs linear square skew steady
  refine ⟨neg, ?_⟩
  have eq := (tangent z fun i => (hz i).le).symm
  simp only [steady, mul_zero, Finset.sum_const_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right neg.ne

/-- For positive cross entries the flux bounds the product of the two
weighted abundances, uniformly over all nonnegative states. -/
theorem uniform_flux_bound {ι : Type*} (P N : Finset ι) (p n : ι → ℝ) (B : ι → ι → ℝ)
    (hP : P.Nonempty) (hN : N.Nonempty) (hp : ∀ i ∈ P, 0 < p i) (hn : ∀ j ∈ N, 0 < n j)
    (hB : ∀ i ∈ P, ∀ j ∈ N, 0 < B i j) :
    ∃ κ > (0:ℝ), ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      κ * ((∑ i ∈ P, p i * x i) * ∑ j ∈ N, n j * x j) ≤
          ∑ i ∈ P, ∑ j ∈ N, x i * B i j * x j := by
  classical
  let ratio (ij : ι × ι) := B ij.1 ij.2 / (p ij.1 * n ij.2)
  obtain ⟨ij, hij, least⟩ := (P ×ˢ N).exists_min_image ratio (hP.product hN)
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  refine ⟨ratio ij, div_pos (hB _ hi _ hj) (mul_pos (hp _ hi) (hn _ hj)), fun x hx => ?_⟩
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have bound := (le_div_iff₀ (mul_pos (hp i hi) (hn j hj))).mp
    (least (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩))
  calc
    _ = (ratio ij * (p i * n j)) * (x i * x j) := by ring
    _ ≤ B i j * (x i * x j) := mul_le_mul_of_nonneg_right bound (mul_nonneg (hx i) (hx j))
    _ = _ := by ring

end Maths.SixSpeciesClassification.DarbouxCut

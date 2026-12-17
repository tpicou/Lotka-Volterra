import Maths.SixSpeciesClassification.CondensedReturnMixture
import Maths.SixSpeciesClassification.CondensedGroupBalance
import Maths.SixSpeciesClassification.RowChoiceWeights

/-! An exclusion criterion using nonnegative linear combinations of the
inverse equations for absent species. A group may have several of them.
A rate with unknown sign can be matched by equality of coefficients.
Zero totals from the second occupation law allow auxiliary species. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)

/-- A nonzero nonnegative combination of absent rows has strictly positive
value at any occupied support. The same combination works for every support
in the group. After grouping by source its coefficients are dominated in
the weighted growth sum by a single common price vector p. -/
theorem grouped_dual_excludes {G S I : Type*} [Fintype G] [Fintype S] [Fintype I]
    (C : I → I → ℝ) (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (mass : 0 < ∑ s, w s)
    (x f : S → I → ℝ)
    (balance : ∀ s, 0 < w s → ∀ i, z i - x s i = ∑ k, C i k * f s k)
    (group : S → G) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (u : G → I → ℝ) (hu : ∀ g i, 0 ≤ u g i)
    (nonzero : ∀ g, ∃ i, 0 < u g i)
    (empty : ∀ s i, 0 < w s → 0 < u (group s) i → x s i = 0)
    (cover : ∀ g k,
      (∀ s, group s = g → 0 < w s →
        (∑ i, u g i * C i k) * f s k ≤ p k * f s k) ∨
      ((∑ s, w s * f s k) = 0 ∧ ∀ s, group s ≠ g → 0 < w s → f s k = 0))
    (sat : ∀ k, (∑ s, w s * f s k) ≤ 0) : False := by
  classical
  let a (g : G) (k : I) := ∑ i, u g i * C i k
  have localPos (s) (pos : 0 < w s) : 0 < ∑ k, a (group s) k * f s k := by
    have term (i) : u (group s) i * (z i - x s i) = u (group s) i * z i := by
      rcases (hu (group s) i).eq_or_lt with e | h
      · rw [← e,zero_mul,zero_mul]
      rw [empty s i pos h, sub_zero]
    have identity : (∑ k, a (group s) k * f s k) = ∑ i, u (group s) i * z i := by
      simp only [a,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← balance s pos i, term]
    rw [identity]
    obtain ⟨i,hi⟩ := nonzero (group s)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hu _ _) (hz j).le)
      ⟨i,Finset.mem_univ _,mul_pos hi (hz i)⟩
  have vanish (s) (h : ¬ 0 < w s) : w s = 0 := le_antisymm (le_of_not_gt h) (hw s)
  have someMass : ∃ s, 0 < w s := by
    by_contra h
    exact mass.not_ge (Finset.sum_nonpos fun s _ => le_of_not_gt fun hs => h ⟨s,hs⟩)
  obtain ⟨s,hs⟩ := someMass
  have pos : 0 < ∑ t, w t * ∑ k, a (group t) k * f t k := by
    refine Finset.sum_pos' (fun t _ => ?_) ⟨s,Finset.mem_univ _,mul_pos hs (localPos s hs)⟩
    by_cases h : 0 < w t
    · exact (mul_pos h (localPos t h)).le
    rw [vanish t h,zero_mul]
  let parts (g) := Finset.univ.filter (fun t => group t = g)
  have cmp (g : G) (k : I) :
      (∑ t ∈ parts g, w t * (a g k * f t k)) ≤ ∑ t ∈ parts g, w t * (p k * f t k) := by
    rcases cover g k with yes | ⟨total,outside⟩
    · refine Finset.sum_le_sum fun t ht => ?_
      by_cases h : 0 < w t
      · exact mul_le_mul_of_nonneg_left (yes t (Finset.mem_filter.mp ht).2 h) (hw t)
      rw [vanish t h,zero_mul,zero_mul]
    have zero : (∑ t ∈ parts g, w t * f t k) = 0 := by
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ (parts g)) ?_) total
      intro t mt nt
      by_cases h : 0 < w t
      · rw [outside t (fun e => nt (Finset.mem_filter.mpr ⟨mt,e⟩)) h,mul_zero]
      rw [vanish t h,zero_mul]
    have one (b : ℝ) : (∑ t ∈ parts g, w t * (b * f t k)) = 0 := by
      simp_rw [mul_left_comm (w _) b, ← Finset.mul_sum,zero,mul_zero]
    rw [one,one]
  apply pos.not_ge
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun k _ => ?_
  calc
    (∑ t, w t * (a (group t) k * f t k)) =
        ∑ g, ∑ t ∈ parts g, w t * (a g k * f t k) := by
      rw [← Finset.sum_fiberwise Finset.univ group]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    _ ≤ ∑ g, ∑ t ∈ parts g, w t * (p k * f t k) := Finset.sum_le_sum fun g _ => cmp g k
    _ = ∑ t, w t * (p k * f t k) := Finset.sum_fiberwise Finset.univ group _
    _ = p k * ∑ t, w t * f t k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_left_comm ..
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp k) (sat k)

end Maths.SixSpeciesClassification.CondensedReturns

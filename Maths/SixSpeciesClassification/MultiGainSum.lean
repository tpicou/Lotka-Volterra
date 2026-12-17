import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A weighted sum excludes saturation when a group may have several gains.
The comparison weights apply to directed edges between source species.
A group may have zero mass. A species outside the sources may be absent
from several supports in one group, provided its total rate is zero and
every other group contributes zero on that species.
-/

namespace Maths.SixSpeciesClassification.MultiGainSum

variable {R I S : Type*} [Fintype R] [Fintype I] [Fintype S]

/-- The grouped rate sums are rows of Λ. The diagonal entries are unrestricted.
The diagonal coefficient comparison is an equality, so even negative diagonal
rates are allowed. Only the sum of the group masses must be positive. -/
theorem summed_excludes (E : R → R → Prop) (C : R → R → ℝ)
    (diag : ∀ i, 0 < C i i) (p : R → ℝ) (hp : ∀ i, 0 < p i)
    (potential : ∀ i j, E i j → p i * (max (C i j) 0 / C i i) ≤ p j)
    (z Q : R → ℝ) (hz : ∀ i, 0 < z i) (hQ : ∀ i, 0 ≤ Q i)
    (mass : 0 < ∑ i, Q i) (Λ : R → R → ℝ)
    (balance : ∀ i, Q i * z i = ∑ j, C i j * Λ i j)
    (gain : ∀ i j, i ≠ j → Λ i j = 0 ∨ (E i j ∧ 0 ≤ Λ i j))
    (sat : ∀ j, (∑ i, Λ i j) ≤ 0) : False := by
  have scale (i) : 0 < p i / C i i := div_pos (hp i) (diag i)
  have compare (i j) :
      p i / C i i * (C i j * Λ i j) ≤ p j * Λ i j := by
    rw [← mul_assoc]
    by_cases h : i = j
    · subst j
      rw [div_mul_cancel₀ _ (diag i).ne']
    rcases gain i j h with zero | ⟨edge,nonneg⟩
    · rw [zero,mul_zero,mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ nonneg
    calc
      p i / C i i * C i j ≤ p i / C i i * max (C i j) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (scale i).le
      _ = p i * (max (C i j) 0 / C i i) := by rw [div_mul_eq_mul_div,mul_div_assoc]
      _ ≤ p j := potential i j edge
  have used : ∃ i, 0 < Q i := by
    by_contra no
    exact mass.not_ge (Finset.sum_nonpos fun i _ => le_of_not_gt fun hi => no ⟨i,hi⟩)
  obtain ⟨t,ht⟩ := used
  have pos : 0 < ∑ i, p i / C i i * (Q i * z i) :=
    Finset.sum_pos'
      (fun i _ => mul_nonneg (scale i).le (mul_nonneg (hQ i) (hz i).le))
      ⟨t, Finset.mem_univ t, mul_pos (scale t) (mul_pos ht (hz t))⟩
  apply pos.not_ge
  calc
    (∑ i, p i / C i i * (Q i * z i)) ≤ ∑ i, ∑ j, p j * Λ i j := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [balance i,Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => compare i j
    _ = ∑ j, p j * ∑ i, Λ i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hp j).le (sat j)

/-- Form the sums from an arbitrary grouping of supports. All pointwise
assumptions concern supports of positive mass only. The three alternatives
in `rates` allow a resident zero, a zero total confined to this group, or a
nonnegative rate on one of the allowed arcs. -/
theorem grouped_excludes (row : R ↪ I) (E : R → R → Prop) (C : I → I → ℝ)
    (diag : ∀ t, 0 < C (row t) (row t)) (p : R → ℝ) (hp : ∀ t, 0 < p t)
    (potential : ∀ t u, E t u →
      p t * (max (C (row t) (row u)) 0 / C (row t) (row t)) ≤ p u)
    (z : I → ℝ) (hz : ∀ k, 0 < z k)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (mass : 0 < ∑ s, w s)
    (x f : S → I → ℝ)
    (balance : ∀ s, 0 < w s → ∀ k, z k - x s k = ∑ j, C k j * f s j)
    (group : S → R)
    (empty : ∀ t s, group s = t → 0 < w s → x s (row t) = 0)
    (rates : ∀ t k, k ≠ row t →
      (∀ s, group s = t → 0 < w s → f s k = 0) ∨
      ((∑ s, w s * f s k) = 0 ∧ ∀ s, group s ≠ t → 0 < w s → f s k = 0) ∨
      ((∃ u, E t u ∧ row u = k) ∧ ∀ s, group s = t → 0 < w s → 0 ≤ f s k))
    (sat : ∀ k, (∑ s, w s * f s k) ≤ 0) : False := by
  classical
  let sets (t : R) := Finset.univ.filter (fun s => group s = t)
  let Q (t : R) := ∑ s ∈ sets t, w s
  let agg (t : R) (k : I) := ∑ s ∈ sets t, w s * f s k
  have mem (s t) : s ∈ sets t ↔ group s = t := by simp [sets]
  have vanish (s) (h : ¬ 0 < w s) : w s = 0 := le_antisymm (le_of_not_gt h) (hw s)
  have weighted (s k) (h : 0 < w s → f s k = 0) : w s * f s k = 0 := by
    by_cases pos : 0 < w s
    · rw [h pos,mul_zero]
    · rw [vanish s pos,zero_mul]
  have shape (t k) (hne : k ≠ row t) :
      agg t k = 0 ∨ ((∃ u, E t u ∧ row u = k) ∧ 0 ≤ agg t k) := by
    rcases rates t k hne with inside | ⟨total,outside⟩ | ⟨edge,nonneg⟩
    · exact Or.inl (Finset.sum_eq_zero fun s hs => weighted s k (inside s ((mem s t).mp hs)))
    · left
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ (sets t)) ?_) total
      exact fun s _ hs => weighted s k (outside s (mt (mem s t).mpr hs))
    · refine Or.inr ⟨edge, Finset.sum_nonneg ?_⟩
      intro s hs
      by_cases pos : 0 < w s
      · exact mul_nonneg (hw s) (nonneg s ((mem s t).mp hs) pos)
      · rw [vanish s pos,zero_mul]
  have off (t k) (hk : k ∉ Set.range row) : agg t k = 0 := by
    rcases shape t k (fun h => hk ⟨t,h.symm⟩) with h | ⟨⟨u,_,hu⟩,_⟩
    · exact h
    · exact (hk ⟨u,hu⟩).elim
  refine summed_excludes E (fun t u => C (row t) (row u)) diag p hp potential
    (fun t => z (row t)) Q (fun t => hz (row t)) ?_ ?_ (fun t u => agg t (row u)) ?_ ?_ ?_
  · exact fun t => Finset.sum_nonneg fun s _ => hw s
  · exact lt_of_lt_of_eq mass (Finset.sum_fiberwise Finset.univ group w).symm
  · intro t
    calc
      Q t * z (row t) = ∑ s ∈ sets t, w s * (z (row t) - x s (row t)) := by
        unfold Q
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        by_cases pos : 0 < w s
        · rw [empty t s ((mem s t).mp hs) pos,sub_zero]
        · rw [vanish s pos,zero_mul,zero_mul]
      _ = ∑ s ∈ sets t, w s * ∑ k, C (row t) k * f s k := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases pos : 0 < w s
        · rw [balance s pos (row t)]
        · rw [vanish s pos,zero_mul,zero_mul]
      _ = ∑ k, C (row t) k * agg t k := by
        simp only [agg,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => mul_left_comm ..
      _ = ∑ u, C (row t) (row u) * agg t (row u) := by
        symm
        refine Fintype.sum_of_injective row row.injective _ _ ?_ (fun _ => rfl)
        intro k hk
        rw [off t k hk,mul_zero]
  · intro t u hne
    rcases shape t (row u) (fun h => hne (row.injective h.symm)) with h | ⟨⟨v,e,hv⟩,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨row.injective hv ▸ e,h⟩
  · intro u
    exact le_of_eq_of_le
      (Finset.sum_fiberwise Finset.univ group (fun s => w s * f s (row u))) (sat (row u))

end Maths.SixSpeciesClassification.MultiGainSum

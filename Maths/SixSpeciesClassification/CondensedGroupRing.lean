import Maths.SixSpeciesClassification.PairCycle

/-! A ring of groups of boundary supports. The grouped columns are sums with
their actual weights. No mass is added to a support and no feasibility
condition is needed for any support of zero mass. -/

namespace Maths.SixSpeciesClassification.CondensedReturns

variable {I S R : Type*} [Fintype R]

/-- The inverse block inequalities for a ring. A signed polynomial
certificate can use positivity of every crossing cofactor, since the
local rate equations imply that sign in any saturated mixture. -/
structure RingEstimate (row : R ↪ I) (step : Equiv.Perm R) (C : I → I → ℝ) : Prop where
  diag : ∀ t, 0 < C (row t) (row t)
  minor : ∀ t, 0 ≤ C (row t) (row t) * C (row (step t)) (row (step t)) -
    C (row t) (row (step t)) * C (row (step t)) (row t)
  strict : (∀ t, 0 < C (row t) (row (step t))) →
    (∏ t, (C (row t) (row (step t)))^2) <
    ∏ t, (Real.sqrt (C (row t) (row t) * C (row (step t)) (row (step t))) +
      Real.sqrt (C (row t) (row t) * C (row (step t)) (row (step t)) -
        C (row t) (row (step t)) * C (row (step t)) (row t)))^2

private theorem sum_at_pair {κ : Type*} [Fintype κ] (g : κ → ℝ) (a b : κ)
    (ne : a ≠ b) (off : ∀ k, k ≠ a → k ≠ b → g k = 0) :
    (∑ k, g k) = g a + g b := by
  classical
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ a)]
  congr 1
  exact Finset.sum_eq_single_of_mem b (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)
    (fun k hk h => off k (Finset.mem_erase.mp hk).1 h)

variable [Fintype I]

/-- Each group has mass Q, population sum X and growth sum F. Its
designated loss species is absent. Its designated gain species has
strictly positive total growth and may be a resident on some supports.
Saturation forces strict loss and positive crossing entries. -/
theorem summed_ring_excludes
    (row : R ↪ I) (step : Equiv.Perm R) (moves : ∀ t, t ≠ step t)
    (C : I → I → ℝ) (bounds : RingEstimate row step C)
    (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (Q : R → ℝ) (X F : R → I → ℝ)
    (mass : ∀ t, 0 < Q t)
    (empty : ∀ t, X t (row t) = 0)
    (pop : ∀ t, 0 ≤ X t (row (step t)))
    (incoming : ∀ t, 0 < F t (row (step t)))
    (off : ∀ t k, k ≠ row t → k ≠ row (step t) → F t k = 0)
    (balance : ∀ t k, Q t * z k - X t k = ∑ j, C k j * F t j)
    (sat : ∀ i, (∑ t, F t i) ≤ 0) : False := by
  let loss (t : R) := -F t (row t)
  let gain (t : R) := F t (row (step t))
  have hg (t) : 0 < gain t := incoming t
  have compare (t) : gain t ≤ loss (step t) := by
    have h := sat (row (step t))
    rw [sum_at_pair _ t (step t) (moves t) (fun k ht hs =>
      off k _ (fun h => hs (row.injective h).symm)
        (fun h => ht (step.injective (row.injective h)).symm))] at h
    unfold gain loss
    linarith only [h]
  have hl (t) : 0 ≤ loss t := by
    obtain ⟨u,rfl⟩ := step.surjective t
    exact (hg u).le.trans (compare u)
  have local_eq (t k) : Q t * z k - X t k =
      C k (row (step t)) * gain t - C k (row t) * loss t := by
    rw [balance,sum_at_pair _ (row t) (row (step t)) (row.injective.ne (moves t))
      (fun i hi hj => by rw [off _ _ hi hj,mul_zero])]
    simp only [loss,gain,mul_neg,sub_neg_eq_add,add_comm]
  have source (t) : Q t * z (row t) =
      C (row t) (row (step t)) * gain t - C (row t) (row t) * loss t := by
    simpa only [empty,sub_zero] using local_eq t (row t)
  have crossing (t) : 0 < C (row t) (row (step t)) := by
    have p := mul_pos (mass t) (hz (row t))
    rw [source] at p
    exact pos_of_mul_pos_left (lt_of_le_of_lt
      (mul_nonneg (bounds.diag t).le (hl t)) (sub_pos.mp p)) (hg t).le
  have hprod := PairCycle.circuit_bound step (fun t => z (row t)) loss gain _ _
    (fun _ => hz _) hl hg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun t => by
      have h := PairCycle.local_bound_mean (bounds.diag t)
        (mul_nonneg (bounds.diag t).le (bounds.diag (step t)).le) (bounds.minor t)
        (source t) (local_eq t (row (step t))) (hg t).le (pop t)
      apply (mul_le_mul_iff_right₀ (mass t)).mp
      convert h using 1 <;> ring) (bounds.strict crossing)
  obtain ⟨t,h⟩ := PairCycle.circuit_repels step (fun _ => 1) loss gain
    (fun _ => zero_lt_one) (fun _ => (hg _).le) hprod
  rw [one_mul,one_mul] at h
  exact (compare t).not_gt h

variable [Fintype S]

/-- It suffices to group the original weights and rates. The weights need
not be positive on every support. For a species outside a group's pair,
the last alternative in `rest` uses a prescribed zero total, with every
other group contributing zero because that species is resident there. -/
theorem grouped_ring_excludes
    (row : R ↪ I) (step : Equiv.Perm R) (moves : ∀ t, t ≠ step t)
    (C : I → I → ℝ) (bounds : RingEstimate row step C)
    (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (x f : S → I → ℝ)
    (balance : ∀ s, 0 < w s → ∀ i, z i - x s i = ∑ j, C i j * f s j)
    (group : S → R)
    (empty : ∀ t s, group s = t → 0 < w s → x s (row t) = 0)
    (pop : ∀ t s, group s = t → 0 < w s → 0 ≤ x s (row (step t)))
    (incoming : ∀ t s, group s = t → 0 < w s → 0 ≤ f s (row (step t)))
    (hit : ∀ t, ∃ s, group s = t ∧ 0 < w s ∧ 0 < f s (row (step t)))
    (rest : ∀ t k, k ≠ row t → k ≠ row (step t) →
      (∀ s, group s = t → 0 < w s → f s k = 0) ∨
      ((∑ s, w s * f s k) = 0 ∧ ∀ s, group s ≠ t → 0 < w s → f s k = 0))
    (sat : ∀ k, (∑ s, w s * f s k) ≤ 0) : False := by
  classical
  let sets (t : R) := Finset.univ.filter (fun s => group s = t)
  let Q (t) := ∑ s ∈ sets t, w s
  let avg (v : S → I → ℝ) (t) (k) := ∑ s ∈ sets t, w s * v s k
  have mem (s t) : s ∈ sets t ↔ group s = t := by simp [sets]
  have vanish (s) (h : ¬ 0 < w s) : w s = 0 := le_antisymm (le_of_not_gt h) (hw _)
  have weighted (s) (v : ℝ) (h : 0 < w s → v = 0) : w s * v = 0 := by
    by_cases pos : 0 < w s
    · rw [h pos,mul_zero]
    · rw [vanish _ pos,zero_mul]
  have weak (s) (v : ℝ) (h : 0 < w s → 0 ≤ v) : 0 ≤ w s * v := by
    by_cases pos : 0 < w s
    · exact mul_nonneg (hw _) (h pos)
    · rw [vanish _ pos,zero_mul]
  refine summed_ring_excludes row step moves C bounds z hz Q (avg x) (avg f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    obtain ⟨s,hs,pos,_⟩ := hit t
    exact Finset.sum_pos' (fun s _ => hw s) ⟨s,(mem _ _).mpr hs,pos⟩
  · intro t
    exact Finset.sum_eq_zero fun s hs => weighted s _ (empty t s ((mem _ _).mp hs))
  · intro t
    exact Finset.sum_nonneg fun s hs => weak s _ (pop t s ((mem _ _).mp hs))
  · intro t
    obtain ⟨s,hs,pos,gain⟩ := hit t
    exact Finset.sum_pos' (fun u hu => weak u _ (incoming t u ((mem _ _).mp hu)))
      ⟨s,(mem _ _).mpr hs,mul_pos pos gain⟩
  · intro t k hi hj
    rcases rest t k hi hj with inside | ⟨total,outside⟩
    · exact Finset.sum_eq_zero fun s hs => weighted s _ (inside s ((mem _ _).mp hs))
    · refine Eq.trans (Finset.sum_subset (Finset.subset_univ (sets t)) ?_) total
      exact fun s _ hs => weighted s _ (outside s (mt (mem s t).mpr hs))
  · intro t i
    calc
      Q t * z i - avg x t i = ∑ s ∈ sets t, w s * (z i - x s i) := by
        simp only [Q,avg,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
      _ = ∑ s ∈ sets t, w s * ∑ j, C i j * f s j := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases pos : 0 < w s
        · rw [balance s pos i]
        · rw [vanish s pos,zero_mul,zero_mul]
      _ = ∑ j, C i j * avg f t j := by
        simp only [avg,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => mul_left_comm ..
  · intro k
    exact le_of_eq_of_le (Finset.sum_fiberwise Finset.univ group (fun s => w s * f s k)) (sat k)

end Maths.SixSpeciesClassification.CondensedReturns

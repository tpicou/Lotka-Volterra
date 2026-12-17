import Maths.SixSpeciesClassification.TwoLossPotential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The four ordinary groups and the joint group. The row map records
the four labels, in template order, in whichever coordinates carry C. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.TwoLoss

abbrev Loss (g : Fin 5) (i : Fin 4) : Prop :=
  g = i.castSucc ∨ (g = 4 ∧ (i = 0 ∨ i = 3))

abbrev Gain (g : Fin 5) (j : Fin 4) : Prop :=
  (∃ i : Fin 4, g = i.castSucc ∧ E i j) ∨ (g = 4 ∧ j = 1)

structure Multipliers (row : Fin 4 → Fin 6) (C : Fin 6 → Fin 6 → ℝ)
    (p : Fin 6 → ℝ) (u : Fin 5 → Fin 6 → ℝ) : Prop where
  positive : ∀ i, 0 < p i
  nonneg : ∀ g i, 0 ≤ u g i
  nonzero : ∀ g, ∃ i, 0 < u g i
  support : ∀ g i, 0 < u g i → ∃ t, Loss g t ∧ row t = i
  source : ∀ g t, Loss g t → (∑ i, u g i * C i (row t)) = p (row t)
  target : ∀ g t, Gain g t → (∑ i, u g i * C i (row t)) ≤ p (row t)

/-- The permutation maps the original labels into the template order.
The profile, including both sums, transports back to the original labels. -/
theorem Multipliers.reindex {row : Fin 4 → Fin 6} {C' : Fin 6 → Fin 6 → ℝ}
    {p : Fin 6 → ℝ} {u : Fin 5 → Fin 6 → ℝ} (h : Multipliers row C' p u)
    (π : Equiv.Perm (Fin 6)) (C : Fin 6 → Fin 6 → ℝ)
    (eq : ∀ i j, C' i j = C (π.symm i) (π.symm j)) :
    ∃ p u, Multipliers (π.symm ∘ row) C p u := by
  have weighted (g : Fin 5) (t : Fin 4) :
      (∑ i, u g (π i) * C i ((π.symm ∘ row) t)) = ∑ j, u g j * C' j (row t) := by
    rw [← Equiv.sum_comp π.symm]
    simp only [π.apply_symm_apply,Function.comp_apply,eq]
  refine ⟨fun i => p (π i),fun g i => u g (π i),fun _ => h.positive _,fun _ _ => h.nonneg _ _,
    ?_,?_,?_,?_⟩
  · intro g
    obtain ⟨i,hi⟩ := h.nonzero g
    exact ⟨π.symm i,by rwa [π.apply_symm_apply]⟩
  · intro g i hi
    obtain ⟨t,ht,he⟩ := h.support g (π i) hi
    exact ⟨t,ht,by rw [Function.comp_apply,he,π.symm_apply_apply]⟩
  · intro g t ht
    rw [weighted,h.source g t ht,Function.comp_apply,π.apply_symm_apply]
  · intro g t ht
    rw [weighted,Function.comp_apply,π.apply_symm_apply]
    exact h.target g t ht

end Maths.SixSpeciesClassification.CondensedReturns.TwoLoss

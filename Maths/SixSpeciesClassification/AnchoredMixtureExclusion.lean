import Maths.SixSpeciesClassification.SaturatedCompensation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A nonnegative growth certificate suffices when it is strict at every
loss in a row having a positive-mass positive anchor. This retains the full
original mixture and does not require its nonnegative certificate to be
strict at every face. -/
namespace Maths.SixSpeciesClassification.AnchoredMixtureExclusion
noncomputable section

-- Keep the original instance arguments explicit for callers of the published lemmas.

theorem weighted_certificate_nonpositive {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (w : K → ℝ) (g : K → I → ℝ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hrows : ∀ i, ∑ s, w s * g s i ≤ 0) :
    ∑ s, w s * (∑ i, p i * g s i) ≤ 0 := by
  calc
    (∑ s, w s * (∑ i, p i * g s i)) = ∑ i, p i * (∑ s, w s * g s i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ 0 := Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) (hrows i))

theorem exclusion {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (w : K → ℝ) (g : K → I → ℝ) (p : I → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hp : ∀ i, 0 ≤ p i)
    (hrows : ∀ i, ∑ s, w s * g s i ≤ 0)
    (j : I) (anchor : K) (hweight : 0 < w anchor) (hrate : 0 < g anchor j)
    (hnonneg : ∀ s, 0 < w s → 0 ≤ ∑ i, p i * g s i)
    (hstrict : ∀ s, 0 < w s → g s j < 0 → 0 < ∑ i, p i * g s i) : False := by
  obtain ⟨s,hs,hg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w (fun s => g s j) hw (hrows j) anchor hweight hrate
  have hterms (t : K) : 0 ≤ w t * (∑ i, p i * g t i) := by
    by_cases hz : w t = 0
    · simp only [hz, zero_mul, le_refl]
    · exact mul_nonneg (hw t) (hnonneg t (lt_of_le_of_ne (hw t) (Ne.symm hz)))
  have hpos : 0 < ∑ t, w t * (∑ i, p i * g t i) :=
    Finset.sum_pos' (fun t _ => hterms t)
      ⟨s, Finset.mem_univ _, mul_pos hs (hstrict s hs hg)⟩
  exact (not_lt_of_ge (weighted_certificate_nonpositive w g p hp hrows)) hpos

end
end Maths.SixSpeciesClassification.AnchoredMixtureExclusion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Exact sign consequences of a saturated finite mixture. These lemmas retain
the supplied nonnegative weights and row sum; they do not replace a saturated
mixture by a merely sign-compensated subfamily. -/
namespace Maths.SixSpeciesClassification.SaturatedCompensation

-- Keep the original instance arguments explicit for callers of the published lemmas.

theorem exists_positive_weight_of_sum_pos {K : Type*} [Fintype K] [DecidableEq K]
    (w : K → ℝ)
    (htotal : 0 < ∑ s, w s) : ∃ s, 0 < w s := by
  by_contra! h
  have hnonpos : ∑ s, w s ≤ 0 := Finset.sum_nonpos (fun s _ => h s)
  linarith

theorem exists_negative_of_positive_weighted_rate {K : Type*} [Fintype K] [DecidableEq K]
    (w f : K → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hsaturated : ∑ s, w s * f s ≤ 0)
    (k : K) (hweight : 0 < w k) (hrate : 0 < f k) :
    ∃ s, 0 < w s ∧ f s < 0 := by
  by_contra! h
  have hterms (s : K) : 0 ≤ w s * f s := by
    by_cases hz : w s = 0
    · simp [hz]
    · exact mul_nonneg (hw s) (h s (lt_of_le_of_ne (hw s) (Ne.symm hz)))
  have hsum : 0 < ∑ s, w s * f s :=
    Finset.sum_pos' (fun s _ => hterms s)
      ⟨k, Finset.mem_univ _, mul_pos hweight hrate⟩
  linarith

end Maths.SixSpeciesClassification.SaturatedCompensation

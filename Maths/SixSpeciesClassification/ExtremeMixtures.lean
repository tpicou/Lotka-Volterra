import Maths.SixSpeciesClassification.OptimalMixtures

/-! Kernel identities for an extreme saturated probability.

The hypothesis `rigid` is the linear consequence of extremality: there is no
nonzero direction preserving the total mass and the tight growth equations.
The finite perturbation argument deriving it from an optimizer is given in the
written proof. The lemmas here verify the projection and strict sign steps.
-/
namespace Maths.SixSpeciesClassification.ExtremeMixtures

variable {S I : Type*} [Fintype S]

/-- Once total mass removes every tight-row null direction, the remaining
kernel is exactly the line through the probability vector. -/
theorem kernel_multiple (H : I → S → ℝ) (w v : S → ℝ)
    (hw : ∑ s, w s = 1)
    (hHw : ∀ i, ∑ s, H i s * w s = 0)
    (rigid : ∀ d : S → ℝ, (∑ s, d s) = 0 →
      (∀ i, ∑ s, H i s * d s = 0) → ∀ s, d s = 0)
    (hHv : ∀ i, ∑ s, H i s * v s = 0) :
    ∀ s, v s = (∑ t, v t) * w s := by
  let c := ∑ t, v t
  let d := fun s => v s - c * w s
  have hd : ∑ s, d s = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
    exact sub_self c
  have hHd (i : I) : ∑ s, H i s * d s = 0 := by
    calc
      _ = (∑ s, H i s * v s) - c * (∑ s, H i s * w s) := by
        simp only [d, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = 0 := by rw [hHv i, hHw i]; ring
  intro s
  exact sub_eq_zero.mp (rigid d hd hHd s)

/-- Every proper set of active columns is independent: a null vector that
vanishes at one positive probability coordinate vanishes everywhere. -/
theorem proper_support_independent (H : I → S → ℝ) (w v : S → ℝ)
    (hw : ∑ s, w s = 1) (hpositive : ∀ s, 0 < w s)
    (hHw : ∀ i, ∑ s, H i s * w s = 0)
    (rigid : ∀ d : S → ℝ, (∑ s, d s) = 0 →
      (∀ i, ∑ s, H i s * d s = 0) → ∀ s, d s = 0)
    (hHv : ∀ i, ∑ s, H i s * v s = 0)
    (missing : ∃ s, v s = 0) : ∀ s, v s = 0 := by
  have hv := kernel_multiple H w v hw hHw rigid hHv
  obtain ⟨s, hs⟩ := missing
  have hc : (∑ t, v t) = 0 := by
    have heq : (∑ t, v t) * w s = 0 := (hv s).symm.trans hs
    exact (mul_eq_zero.mp heq).resolve_right (hpositive s).ne'
  intro t
  rw [hv t, hc, zero_mul]

/-- Apply this to the signed maximal cofactors of any independent tight-row
basis. Their null-vector identity and one nonzero minor force every cofactor
to have the same strict sign. -/
theorem kernel_strict_orientation (H : I → S → ℝ) (w D : S → ℝ)
    (hw : ∑ s, w s = 1) (hpositive : ∀ s, 0 < w s)
    (hHw : ∀ i, ∑ s, H i s * w s = 0)
    (rigid : ∀ d : S → ℝ, (∑ s, d s) = 0 →
      (∀ i, ∑ s, H i s * d s = 0) → ∀ s, d s = 0)
    (hHD : ∀ i, ∑ s, H i s * D s = 0)
    (nonzero : ∃ s, D s ≠ 0) :
    (∀ s, 0 < D s) ∨ (∀ s, D s < 0) := by
  have hD := kernel_multiple H w D hw hHw rigid hHD
  have hc : (∑ t, D t) ≠ 0 := by
    intro hc
    obtain ⟨s, hs⟩ := nonzero
    apply hs
    rw [hD s, hc, zero_mul]
  rcases lt_or_gt_of_ne hc with hn | hp
  · right
    intro s
    rw [hD s]
    exact mul_neg_of_neg_of_pos hn (hpositive s)
  · left
    intro s
    rw [hD s]
    exact mul_pos hp (hpositive s)

end Maths.SixSpeciesClassification.ExtremeMixtures

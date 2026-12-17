import Maths.SixSpeciesClassification.ProfileARowCollapse
import Maths.SixSpeciesClassification.SaturatedCompensation

/-! The row collapse is applied to all original mixture weights. A positive
mass physical27 anchor forces an actual physical57 negative-growth1 anchor.
No active point or saturated row is deleted. -/
namespace Maths.SixSpeciesClassification.ProfileACollapseMixture
open ProfileAExclusion ProfileAMatrix ProfileARowCollapse SaturatedCompensation
-- Keep the original instance arguments explicit for callers of the published lemmas.

theorem weighted_L_nonpos {I : Type*} [Fintype I] [DecidableEq I]
    (p : Parameters) (hp : Positive p)
    (w : I → ℝ) (x : I → State)
    (hs : ∀ i, ∑ s, w s*growth p (x s) i ≤ 0) :
    ∑ s, w s*L p (x s) ≤ 0 := by
  have hP : 0 < p.P := by
    have ha := hp.a; have hd := hp.d
    dsimp [Parameters.P]
    positivity
  have he : ∑ s, w s*L p (x s) =
      p.i*(p.j*((∑ s, w s*growth p (x s) 0)+
        p.a*(∑ s, w s*growth p (x s) 1))+
        p.P*(∑ s, w s*growth p (x s) 4))+
        p.a*p.d*(∑ s, w s*growth p (x s) 3) := by
    simp only [L,K,H,mul_add,Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  rw [he]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hp.i.le (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp.j.le (add_nonpos (hs 0)
        (mul_nonpos_of_nonneg_of_nonpos hp.a.le (hs 1))))
      (mul_nonpos_of_nonneg_of_nonpos hP.le (hs 4))))
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hp.a hp.d).le (hs 3))

theorem exists_negative57 {I : Type*} [Fintype I] [DecidableEq I]
    (p : Parameters) (hp : Positive p)
    (w : I → ℝ) (x : I → State) (hw : ∀ s, 0 ≤ w s)
    (hn : ∀ s, 0 < w s → ∀ i, 0 ≤ x s i)
    (hstationary : ∀ s, 0 < w s → ∀ i, x s i*growth p (x s) i=0)
    (hsaturated : ∀ i, ∑ s, w s*growth p (x s) i ≤ 0)
    (b : I) (hbw : 0 < w b) (hb : FacePhysical p 27 (x b)) :
    ∃ d, 0 < w d ∧ FacePhysical p 57 (x d) ∧
      growth p (x d) 1 < 0 ∧ 0 < growth p (x d) 2 := by
  have hb5 := reference_growth5_positive p hp (x b) hb
  obtain ⟨v,hvw,hv5⟩ := exists_negative_of_positive_weighted_rate
    w (fun s => growth p (x s) 5) hw (hsaturated 5) b hbw hb5
  have hvL := positive_L_of_negative_growth5 p hp (x b) (x v) hb
    (hn v hvw) (hstationary v hvw) hv5
  obtain ⟨d,hdw,hdL⟩ := exists_negative_of_positive_weighted_rate
    w (fun s => L p (x s)) hw (weighted_L_nonpos p hp w x hsaturated) v hvw hvL
  have hd := negative_L_physical57 p hp (x b) (x d) hb
    (hn d hdw) (hstationary d hdw) hdL
  have hg1 : growth p (x d) 1 < 0 := by
    have hr0 := hd.resident 0 (by decide)
    have hr3 := hd.resident 3 (by decide)
    have hr4 := hd.resident 4 (by decide)
    simp only [L,K,H,hr0,hr3,hr4,mul_zero,zero_add,add_zero] at hdL
    by_contra! hh
    have := mul_nonneg hp.i.le (mul_nonneg hp.j.le (mul_nonneg hp.a.le hh))
    linarith
  refine ⟨d,hdw,hd,hg1,?_⟩
  have heq (i : Fin 6) :
      PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) (fun _ => 1) i=0 := by
    change intrinsic p i + ∑ j, matrix p i j * 1 = 0
    rw [← growth_eq_perCapita]
    fin_cases i <;> simp [growth]
  have hstat (i : Fin 6) : x d i *
      PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) (x d) i=0 := by
    change x d i * (intrinsic p i + ∑ j, matrix p i j * x d j) = 0
    rw [← growth_eq_perCapita]
    exact hstationary d hdw i
  obtain ⟨i,hi,hg⟩ := ProfileAInvaders.missing_invader_of_principal_positive
    (matrix p) (ProfileAPrincipalMinors.principal_positive p hp) (intrinsic p)
    (fun _ => 1) (x d) (fun _ => zero_lt_one) heq hstat
    ⟨1,hd.absent 1 (by decide)⟩
  change 0 < intrinsic p i + ∑ j, matrix p i j * x d j at hg
  rw [← growth_eq_perCapita] at hg
  fin_cases i
  · exact False.elim ((hd.positive 0 (by decide)).ne' hi)
  · change 0 < growth p (x d) 1 at hg
    exact False.elim (lt_asymm hg hg1)
  · exact hg
  · exact False.elim ((hd.positive 3 (by decide)).ne' hi)
  · exact False.elim ((hd.positive 4 (by decide)).ne' hi)
  · exact False.elim ((hd.positive 5 (by decide)).ne' hi)

end Maths.SixSpeciesClassification.ProfileACollapseMixture

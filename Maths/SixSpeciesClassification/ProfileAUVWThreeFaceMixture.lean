import Maths.SixSpeciesClassification.ProfileAUVWThreeFace
import Maths.SixSpeciesClassification.ProfileAUVWMixtures

namespace Maths.SixSpeciesClassification.ProfileAUVWThreeFace
open ProfileAUVWExclusion ProfileAUVWMixtures
noncomputable section

def terminals : Finset Mask := {44,45,46}
def scope : Finset Mask := {39,44,45,46,53}

/-- The two missing rows at each of 39 and 53 and the three remaining rows at
the pooled terminal give a strict circuit of weighted growth inequalities. -/
theorem ring_exclusion (p : Parameters) (hp : Positive p) (A E C : State)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (a3 : A 3 = 0) (a0 : growth p A 0 = 0) (a1 : growth p A 1 = 0)
    (a2 : growth p A 2 = 0) (a5 : growth p A 5 = 0) (a4 : 0 < growth p A 4)
    (e1 : E 1 = 0) (e0 : growth p E 0 = 0) (e2 : growth p E 2 = 0)
    (e4 : growth p E 4 = 0) (e5 : growth p E 5 = 0) (e3 : 0 < growth p E 3)
    (c4 : C 4 = 0) (c2 : growth p C 2 = 0) (c3 : growth p C 3 = 0)
    (c5 : growth p C 5 = 0)
    (sat : ∀ i, α*growth p A i + β*growth p E i + γ*growth p C i ≤ 0) : False := by
  have c0 : growth p C 0 ≤ 0 := by
    by_contra! h
    have := sat 0
    simp only [a0,e0,mul_zero,zero_add] at this
    exact (not_lt_of_ge this) (mul_pos hγ h)
  have za := identity3 p A
  have ze := identity1 p E
  have zc := identity4 p C
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.reduceSucc, a3,a0,a1,a2,a5,mul_zero,
    zero_add,add_zero,sub_zero,mul_one] at za
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.reduceSucc, e1,e0,e2,e4,e5,mul_zero,
    zero_add,add_zero,sub_zero,mul_one] at ze
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.reduceSucc, c4,c2,c3,c5,mul_zero,
    zero_add,add_zero,sub_zero,mul_one,bound41] at zc
  have detpos := det_pos p hp
  have iA : -(row3 p 3 * growth p A 3) < upper34 p * growth p A 4 := by
    linarith only [detpos,za,mul_le_mul_of_nonneg_right (bound34 p hp) a4.le]
  have iE : -(row1 p 1 * growth p E 1) < upper13 p * growth p E 3 := by
    linarith only [detpos,ze,mul_le_mul_of_nonneg_right (bound13 p hp) e3.le]
  have iC : -(row4 p 4 * growth p C 4) < upper41 p * growth p C 1 := by
    linarith only [detpos,zc,mul_nonpos_of_nonneg_of_nonpos (row40_pos p hp).le c0]
  let x := α*growth p A 4
  let y := β*growth p E 3
  let z := γ*growth p C 1
  have hx : 0 < x := mul_pos hα a4
  have hy : 0 < y := mul_pos hβ e3
  have h3 := sat 3
  have h1 := sat 1
  have h4 := sat 4
  simp only [c3,mul_zero,add_zero] at h3
  simp only [a1,mul_zero,zero_add] at h1
  simp only [e4,mul_zero,add_zero] at h4
  have d1 := diag1_pos p hp
  have d3 := diag3_pos p hp
  have d4 := diag4_pos p hp
  have boundA : row3 p 3*y < upper34 p*x := by
    dsimp [x,y]
    linarith only [mul_lt_mul_of_pos_left iA hα,mul_nonpos_of_nonneg_of_nonpos d3.le h3]
  have boundE : row1 p 1*z < upper13 p*y := by
    dsimp [z,y]
    linarith only [mul_lt_mul_of_pos_left iE hβ,mul_nonpos_of_nonneg_of_nonpos d1.le h1]
  have boundC : row4 p 4*x < upper41 p*z := by
    dsimp [x,z]
    linarith only [mul_lt_mul_of_pos_left iC hγ,mul_nonpos_of_nonneg_of_nonpos d4.le h4]
  have hz : 0 < z := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (upper41_nonneg p hp) hn))
      ((mul_pos d4 hx).trans boundC)
  have prod : (row3 p 3*y)*(row1 p 1*z)*(row4 p 4*x) <
      (upper34 p*x)*(upper13 p*y)*(upper41 p*z) := by
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right boundA (mul_pos d1 hz) |>.trans
        (mul_lt_mul_of_pos_left boundE ((mul_pos d3 hy).trans boundA))) (mul_pos d4 hx) |>.trans
        (mul_lt_mul_of_pos_left boundC (mul_pos ((mul_pos d3 hy).trans boundA) ((mul_pos d1 hz).trans boundE)))
  linarith only [prod,mul_le_mul_of_nonneg_right (product_bound p hp) (mul_pos (mul_pos hx hy) hz).le]

theorem family_excludes {p : Parameters} (hp : Positive p) (L : Law p)
    (support : ∀ s, 0 < L.w s → s ∈ scope)
    (ha : 0 < L.w 39) (he : 0 < L.w 53) (hc : 0 < L.mass terminals)
    (ga : 0 < growth p (L.x 39) 4) (ge : 0 < growth p (L.x 53) 3)
    (sat : ∀ i, ∑ s, L.w s * growth p (L.x s) i ≤ 0) : False := by
  apply ring_exclusion p hp (L.x 39) (L.x 53) (L.mean terminals) _ _ _ ha he hc
    (L.absent _ ha _ (by decide)) (L.present _ ha _ (by decide)).2
    (L.present _ ha _ (by decide)).2 (L.present _ ha _ (by decide)).2
    (L.present _ ha _ (by decide)).2 ga (L.absent _ he _ (by decide))
    (L.present _ he _ (by decide)).2 (L.present _ he _ (by decide)).2
    (L.present _ he _ (by decide)).2 (L.present _ he _ (by decide)).2 ge
    (L.coord_zero _ _ (by decide)) (L.resident_growth _ hc _ (by decide))
    (L.resident_growth _ hc _ (by decide)) (L.resident_growth _ hc _ (by decide))
  · intro i
    rw [L.weighted_growth]
    apply le_trans _ (sat i)
    apply le_of_eq
    trans ∑ s ∈ scope, L.w s * growth p (L.x s) i
    · simp (disch := decide) only [scope,terminals,Finset.sum_insert,Finset.sum_singleton]
      ring
    · apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have hz := le_antisymm (le_of_not_gt (fun h => hs (support s h))) (L.nonneg s)
      rw [hz,zero_mul]

end
end Maths.SixSpeciesClassification.ProfileAUVWThreeFace

import Maths.SixSpeciesClassification.ProfileACertificate

/-! The repaired functional on the stationary sector where growth rows3 and4
vanish. This sector result does not assert universal certificate positivity. -/
namespace Maths.SixSpeciesClassification.ProfileACertificateResident
open ProfileAExclusion ProfileAMatrix ProfileARowCollapse ProfileACertificate
noncomputable section

private theorem resident {p : Parameters} {x : State}
    (hs : ∀ i, x i * growth p x i = 0) (i : Fin 6) (hi : x i ≠ 0) :
    growth p x i = 0 := (mul_eq_zero.mp (hs i)).resolve_left hi

private theorem invader (p : Parameters) (hp : Positive p) (x : State)
    (hs : ∀ i, x i * growth p x i = 0) (missing : ∃ i, x i = 0) :
    ∃ i, x i = 0 ∧ 0 < growth p x i := by
  have heq (i : Fin 6) :
      PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) (fun _ => 1) i = 0 := by
    change intrinsic p i + ∑ j, matrix p i j * 1 = 0
    rw [← growth_eq_perCapita]
    fin_cases i <;> simp [growth]
  have hstat (i : Fin 6) : x i *
      PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) x i = 0 := by
    change x i * (intrinsic p i + ∑ j, matrix p i j * x j) = 0
    rw [← growth_eq_perCapita]
    exact hs i
  obtain ⟨i,hi,hg⟩ := ProfileAInvaders.missing_invader_of_principal_positive
    (matrix p) (ProfileAPrincipalMinors.principal_positive p hp) (intrinsic p)
    (fun _ => 1) x (fun _ => zero_lt_one) heq hstat missing
  refine ⟨i,hi,?_⟩
  change 0 < intrinsic p i + ∑ j, matrix p i j * x j at hg
  rwa [← growth_eq_perCapita] at hg

private theorem invader_one_or_two (p : Parameters) (hp : Positive p) (x : State)
    (hs : ∀ i, x i * growth p x i = 0) (missing : ∃ i, x i = 0)
    (hx0 : x 0 ≠ 0) (hx5 : x 5 ≠ 0)
    (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) :
    (x 1 = 0 ∧ 0 < growth p x 1) ∨ (x 2 = 0 ∧ 0 < growth p x 2) := by
  obtain ⟨i,hi,hg⟩ := invader p hp x hs missing
  fin_cases i
  · exact False.elim (hx0 hi)
  · exact Or.inl ⟨hi,hg⟩
  · exact Or.inr ⟨hi,hg⟩
  · change 0 < growth p x 3 at hg
    rw [h3] at hg
    exact False.elim (lt_irrefl _ hg)
  · change 0 < growth p x 4 at hg
    rw [h4] at hg
    exact False.elim (lt_irrefl _ hg)
  · exact False.elim (hx5 hi)

private theorem difference3 (p : Parameters) (b x : State) (hb : FacePhysical p 27 b)
    (hx2 : x 2 = 0) (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) :
    x 3-b 3 = p.i*p.j*(x 0-b 0) := by
  have hb3 := hb.resident 3 (by decide)
  have hb4 := hb.resident 4 (by decide)
  have hb2 := hb.absent 2 (by decide)
  simp [growth,hx2] at h3 h4
  simp [growth,hb2] at hb3 hb4
  linear_combination -h3+hb3-p.i*h4+p.i*hb4

private theorem difference0 (p : Parameters) (b x : State) (hb : FacePhysical p 27 b)
    (hx1 : x 1 = 0) (hx5 : x 5 = 0)
    (h0 : growth p x 0 = 0) (h4 : growth p x 4 = 0) :
    (1+p.b*p.j)*(x 0-b 0) = -p.a*b 1 := by
  have hb0 := hb.resident 0 (by decide)
  have hb4 := hb.resident 4 (by decide)
  have hb5 := hb.absent 5 (by decide)
  simp [growth,hx1,hx5] at h0 h4
  simp [growth,hb5] at hb0 hb4
  linear_combination hb0-h0+p.b*h4-p.b*hb4

private theorem beta_coordinates (p : Parameters) (hp : Positive p) (b x : State)
    (hb : FacePhysical p 27 b) (hx2 : x 2 = 0) (hx5 : x 5 = 0)
    (h0 : growth p x 0 = 0) (h1 : growth p x 1 = 0)
    (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) :
    x 0 = b 0 ∧ x 3 = b 3 := by
  have hH := H_identity p b x hb
  simp only [H,h0,h1,mul_zero,add_zero,hx2,hx5] at hH
  have hb4 := hb.resident 4 (by decide)
  have hx4 := h4
  simp [growth] at hb4 hx4
  have hQ : 0 < p.Q := by
    have ha := hp.a; have hd := hp.d; have hb' := hp.b; have hj := hp.j
    dsimp [Parameters.Q,Parameters.P]
    positivity
  have he : p.Q*(x 0-b 0) = 0 := by
    dsimp [Parameters.Q]
    linear_combination hH+p.b*(hx4-hb4)
  have he0 : x 0 = b 0 := by nlinarith
  have he3 := difference3 p b x hb hx2 h3 h4
  exact ⟨he0,by rw [he0] at he3; linarith⟩

private theorem delta_coordinates (p : Parameters) (hp : Positive p) (d x : State)
    (hd : FacePhysical p 57 d) (hx1 : x 1 = 0) (hx2 : x 2 = 0)
    (h0 : growth p x 0 = 0) (h3 : growth p x 3 = 0)
    (h4 : growth p x 4 = 0) (h5 : growth p x 5 = 0) :
    x 3 = d 3 ∧ x 5 = d 5 := by
  have hd0 := hd.resident 0 (by decide)
  have hd3 := hd.resident 3 (by decide)
  have hd4 := hd.resident 4 (by decide)
  have hd5 := hd.resident 5 (by decide)
  have hd1 := hd.absent 1 (by decide)
  have hd2 := hd.absent 2 (by decide)
  simp [growth,hx1,hx2] at h0 h3 h4 h5
  simp [growth,hd1,hd2] at hd0 hd3 hd4 hd5
  have e4 : x 4-d 4 = p.j*(x 0-d 0) := by linear_combination -h4+hd4
  have e3 : x 3-d 3 = p.i*p.j*(x 0-d 0) := by
    linear_combination -h3+hd3+p.i*e4
  have e5 : x 5-d 5 = -(p.k+p.l*p.i*p.j)*(x 0-d 0) := by
    linear_combination -h5+hd5-p.l*e3
  have e0 : (1+p.b*p.j+p.c*(p.k+p.l*p.i*p.j))*(x 0-d 0) = 0 := by
    linear_combination -h0+hd0-p.b*e4+p.c*e5
  have hc : 0 < 1+p.b*p.j+p.c*(p.k+p.l*p.i*p.j) := by
    have hb := hp.b; have hj := hp.j; have hc := hp.c
    have hk := hp.k; have hl := hp.l; have hi := hp.i
    positivity
  have he0 : x 0 = d 0 := by nlinarith
  rw [he0,sub_self,mul_zero] at e3 e5
  constructor <;> linarith

private theorem functional_resident (p : Parameters) (b d x : State)
    (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) :
    functional p b d x = lam p b d*p.i*p.j*H p x+
      u p b d*growth p x 2+v p b d*growth p x 5 := by
  simp only [functional,L,K,h3,h4,mul_zero,add_zero]
  ring

private theorem functional_delta_coordinates (p : Parameters) (hp : Positive p)
    (b d x : State) (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d)
    (hx2 : x 2 = 0) (he3 : x 3 = d 3) (he5 : x 5 = d 5) :
    functional p b d x = 0 := by
  rw [functional_eq p hp b d x hb hd,hx2,he3,he5,mul_zero,add_zero]
  have hd5 := (hd.positive 5 (by decide)).ne'
  rw [gamma,div_mul_cancel₀ _ hd5]
  ring

private theorem sector (p : Parameters) (hp : Positive p) (b d x : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d)
    (hID : 0 < ID p d) (hEB : 0 < EB p b)
    (hn : ∀ i, 0 ≤ x i) (hs : ∀ i, x i * growth p x i = 0)
    (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) :
    0 ≤ functional p b d x ∧ (growth p x 5 < 0 → 0 < functional p b d x) := by
  have hscale := scale_positive p hp b d hb hd hID hEB
  have hα := alpha_positive p hp b d hb hd hID
  have hlam := lam_positive p hp b d hb hd
  have hu := u_positive p hp b d hb hID
  have ha := hp.a; have hi := hp.i; have hj := hp.j
  by_cases hx2 : x 2 = 0
  · by_cases hx5 : x 5 = 0
    · have e3 := difference3 p b x hb hx2 h3 h4
      by_cases hx0 : x 0 = 0
      · have hb0 := hb.positive 0 (by decide)
        have he : 0 < b 3-x 3 := by
          rw [hx0] at e3
          nlinarith [mul_pos (mul_pos hi hj) hb0]
        have hF : 0 < functional p b d x := by
          rw [functional_eq p hp b d x hb hd,hx2,hx5,mul_zero,mul_zero,add_zero,add_zero]
          exact mul_pos hscale he
        exact ⟨hF.le,fun _ => hF⟩
      have h0 := resident hs 0 hx0
      by_cases hx1 : x 1 = 0
      · have e0 := difference0 p b x hb hx1 hx5 h0 h4
        have hb1 := hb.positive 1 (by decide)
        have hc : 0 < 1+p.b*p.j := by have hb' := hp.b; positivity
        have he0 : x 0-b 0 < 0 := by nlinarith [mul_pos ha hb1]
        have he : 0 < b 3-x 3 := by
          have ht := mul_neg_of_pos_of_neg (mul_pos hi hj) he0
          linarith
        have hF : 0 < functional p b d x := by
          rw [functional_eq p hp b d x hb hd,hx2,hx5,mul_zero,mul_zero,add_zero,add_zero]
          exact mul_pos hscale he
        exact ⟨hF.le,fun _ => hF⟩
      have h1 := resident hs 1 hx1
      obtain ⟨he0,he3⟩ := beta_coordinates p hp b x hb hx2 hx5 h0 h1 h3 h4
      have hF : functional p b d x = 0 := by
        rw [functional_eq p hp b d x hb hd,hx2,hx5,he3]
        ring
      have hg5 : 0 < growth p x 5 := by
        have hb5 := hb.absent 5 (by decide)
        have he : growth p x 5 = growth p b 5 := by simp [growth,hx5,hb5,he0,he3]
        rw [he]
        exact reference_growth5_positive p hp b hb
      exact ⟨hF.ge,fun hneg => False.elim (lt_asymm hneg hg5)⟩
    · have h5 := resident hs 5 hx5
      have hstrict : growth p x 5 < 0 → 0 < functional p b d x := by
        intro hg
        rw [h5] at hg
        exact False.elim (lt_irrefl _ hg)
      refine ⟨?_,hstrict⟩
      by_cases hx0 : x 0 = 0
      · have hH := H_positive_of_zero0 p hp b x hb hn hs hx0
        have e3 : x 3 = 1-p.h-p.i*p.j := by
          have h3' := h3; have h4' := h4
          simp [growth,hx2,hx0] at h3' h4'
          linear_combination -h3'-p.i*h4'
        have hx3 : x 3 < 1 := by nlinarith [mul_pos hi hj,hp.h]
        have hx5' : 1 < x 5 := by
          have h5' := h5
          simp [growth,hx0] at h5'
          nlinarith [mul_pos hp.l (sub_pos.mpr hx3),hp.k]
        have hg2 : 0 < growth p x 2 := by
          simp [growth,hx2]
          nlinarith [mul_pos hp.f (sub_pos.mpr hx3),mul_pos hp.g (sub_pos.mpr hx5')]
        have hF : 0 < functional p b d x := by
          rw [functional_resident p b d x h3 h4,h5,mul_zero,add_zero]
          positivity
        exact hF.le
      have h0 := resident hs 0 hx0
      by_cases hx1 : x 1 = 0
      · obtain ⟨he3,he5⟩ := delta_coordinates p hp d x hd hx1 hx2 h0 h3 h4 h5
        exact (functional_delta_coordinates p hp b d x hb hd hx2 he3 he5).ge
      have h1 := resident hs 1 hx1
      have hg2 : 0 < growth p x 2 := by
        rcases invader_one_or_two p hp x hs ⟨2,hx2⟩ hx0 hx5 h3 h4 with h | h
        · exact False.elim (hx1 h.1)
        · exact h.2
      have hF : 0 < functional p b d x := by
        rw [functional_resident p b d x h3 h4]
        simp only [H,h0,h1,h5,mul_zero,add_zero,zero_add]
        exact mul_pos hu hg2
      exact hF.le
  · have h2 := resident hs 2 hx2
    by_cases hx5 : x 5 = 0
    · have hb2 := hb.absent 2 (by decide)
      have hb5 := hb.absent 5 (by decide)
      have he : p.f*(b 3-x 3) = EB p b+x 2 := by
        have h2' := h2
        simp [growth,hx5] at h2'
        simp [EB,growth,hb2,hb5]
        linear_combination h2'
      have hepos : 0 < b 3-x 3 := by
        have hr := add_pos_of_pos_of_nonneg hEB (hn 2)
        rw [← he] at hr
        exact (mul_pos_iff_of_pos_left hp.f).mp hr
      have hF : 0 < functional p b d x := by
        rw [functional_eq p hp b d x hb hd,hx5,mul_zero,add_zero]
        exact mul_pos hscale (add_pos_of_pos_of_nonneg hepos (mul_nonneg hα.le (hn 2)))
      exact ⟨hF.le,fun _ => hF⟩
    · have h5 := resident hs 5 hx5
      have hstrict : growth p x 5 < 0 → 0 < functional p b d x := by
        intro hg
        rw [h5] at hg
        exact False.elim (lt_irrefl _ hg)
      refine ⟨?_,hstrict⟩
      have hH : 0 ≤ H p x := by
        by_cases hx0 : x 0 = 0
        · exact (H_positive_of_zero0 p hp b x hb hn hs hx0).le
        have h0 := resident hs 0 hx0
        by_cases hx1 : x 1 = 0
        · have hg1 : 0 < growth p x 1 := by
            rcases invader_one_or_two p hp x hs ⟨1,hx1⟩ hx0 hx5 h3 h4 with h | h
            · exact h.2
            · exact False.elim (hx2 h.1)
          rw [H,h0,zero_add]
          exact (mul_pos ha hg1).le
        have h1 := resident hs 1 hx1
        simp [H,h0,h1]
      rw [functional_resident p b d x h3 h4,h2,h5,mul_zero,mul_zero,add_zero,add_zero]
      exact mul_nonneg (mul_pos (mul_pos hlam hi) hj).le hH

theorem functional_nonnegative (p : Parameters) (hp : Positive p) (b d x : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d)
    (hID : 0 < ID p d) (hEB : 0 < EB p b)
    (hn : ∀ i, 0 ≤ x i) (hs : ∀ i, x i * growth p x i = 0)
    (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) :
    0 ≤ functional p b d x :=
  (sector p hp b d x hb hd hID hEB hn hs h3 h4).1

theorem functional_positive_of_negative_growth5
    (p : Parameters) (hp : Positive p) (b d x : State)
    (hb : FacePhysical p 27 b) (hd : FacePhysical p 57 d)
    (hID : 0 < ID p d) (hEB : 0 < EB p b)
    (hn : ∀ i, 0 ≤ x i) (hs : ∀ i, x i * growth p x i = 0)
    (h3 : growth p x 3 = 0) (h4 : growth p x 4 = 0) (hg5 : growth p x 5 < 0) :
    0 < functional p b d x :=
  (sector p hp b d x hb hd hID hEB hn hs h3 h4).2 hg5

end
end Maths.SixSpeciesClassification.ProfileACertificateResident

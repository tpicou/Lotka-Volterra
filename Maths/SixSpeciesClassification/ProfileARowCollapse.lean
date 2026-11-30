import Maths.SixSpeciesClassification.ProfileAInvaders

/-! A positive combination of four original displayed growth rows. Under a
physical face27 reference it can be negative only on face57. Every point is
retained; this is a necessary reduction of saturated mixtures, not a claim
that the remaining three-row cone is empty. -/
namespace Maths.SixSpeciesClassification.ProfileARowCollapse
open ProfileAExclusion ProfileAMatrix

def H (p : Parameters) (x : State) : ℝ := growth p x 0+p.a*growth p x 1
def K (p : Parameters) (x : State) : ℝ := p.j*H p x+p.P*growth p x 4
def L (p : Parameters) (x : State) : ℝ := p.i*K p x+p.a*p.d*growth p x 3

private theorem reference (p : Parameters) (beta : State) (hb : FacePhysical p 27 beta) :
    growth p beta 0 = 0 ∧ growth p beta 1 = 0 ∧ growth p beta 3 = 0 ∧
      growth p beta 4 = 0 ∧ beta 2 = 0 ∧ beta 5 = 0 :=
  ⟨hb.resident 0 (by decide),hb.resident 1 (by decide),hb.resident 3 (by decide),
   hb.resident 4 (by decide),hb.absent 2 (by decide),hb.absent 5 (by decide)⟩

theorem H_identity (p : Parameters) (beta x : State) (hb : FacePhysical p 27 beta) :
    H p x = p.P*(beta 0-x 0)+p.a*p.e*x 2+p.b*(beta 4-x 4)+p.c*x 5 := by
  obtain ⟨h0,h1,_,_,h2,h5⟩ := reference p beta hb
  simp [growth,h2,h5] at h0 h1
  simp [H,growth,Parameters.P]
  linear_combination h0+p.a*h1

theorem K_identity (p : Parameters) (beta x : State) (hb : FacePhysical p 27 beta) :
    K p x = p.Q*(beta 4-x 4)+p.j*p.a*p.e*x 2+p.j*p.c*x 5 := by
  have h4 := hb.resident 4 (by decide)
  simp [growth] at h4
  rw [K,H_identity p beta x hb]
  simp [growth,Parameters.P,Parameters.Q]
  linear_combination (1+p.a*p.d)*h4

theorem L_identity (p : Parameters) (beta x : State) (hb : FacePhysical p 27 beta) :
    L p x = p.a*p.d*(beta 3-x 3)+p.i*(1+p.b*p.j)*(beta 4-x 4)+
      (p.i*p.j*p.a*p.e+p.a*p.d*p.h)*x 2+p.i*p.j*p.c*x 5 := by
  have h3 := hb.resident 3 (by decide)
  have h2 := hb.absent 2 (by decide)
  simp [growth,h2] at h3
  rw [L,K_identity p beta x hb]
  simp [growth,Parameters.P,Parameters.Q]
  linear_combination p.a*p.d*h3

private theorem resident {p : Parameters} {x : State}
    (hs : ∀ i, x i*growth p x i=0) (i : Fin 6) (hi : x i ≠ 0) : growth p x i=0 :=
  (mul_eq_zero.mp (hs i)).resolve_left hi

private theorem difference4 {p : Parameters} {beta x : State}
    (hb : FacePhysical p 27 beta) (hx : growth p x 4=0) :
    x 4-beta 4=p.j*(x 0-beta 0) := by
  have h4 := hb.resident 4 (by decide)
  simp [growth] at h4 hx
  linarith

theorem H_positive_of_zero0 (p : Parameters) (hp : Positive p) (beta x : State)
    (hb : FacePhysical p 27 beta) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x i*growth p x i=0) (hz : x 0=0) : 0 < H p x := by
  obtain ⟨ha,hb',hc,hd',he,hf,hg,hh,hi,hj,hk,hl⟩ := hp
  have h2 := hn 2
  have h5 := hn 5
  have hb0 := hb.positive 0 (by decide)
  have hb4 := hb.positive 4 (by decide)
  have hd : 0 < beta 4-x 4 := by
    by_cases h4 : x 4=0
    · simpa [h4] using hb4
    · have he := difference4 hb (resident hs 4 h4)
      rw [hz] at he
      nlinarith [mul_pos hj hb0]
  rw [H_identity p beta x hb,hz,sub_zero]
  have hP : 0 < p.P := by dsimp [Parameters.P]; positivity
  positivity

theorem K_positive_of_zero4 (p : Parameters) (hp : Positive p) (beta x : State)
    (hb : FacePhysical p 27 beta) (hn : ∀ i, 0 ≤ x i) (hz : x 4=0) :
    0 < K p x := by
  obtain ⟨ha,hb',hc,hd',he,hf,hg,hh,hi,hj,hk,hl⟩ := hp
  have h2 := hn 2
  have h5 := hn 5
  have hb4 := hb.positive 4 (by decide)
  have hQ : 0 < p.Q := by dsimp [Parameters.Q,Parameters.P]; positivity
  rw [K_identity p beta x hb,hz,sub_zero]
  positivity

theorem L_positive_of_zero3 (p : Parameters) (hp : Positive p) (beta x : State)
    (hb : FacePhysical p 27 beta) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x i*growth p x i=0) (hz : x 3=0) : 0 < L p x := by
  obtain ⟨ha,hb',hc,hd',he,hf,hg,hh,hi,hj,hk,hl⟩ := hp
  have hb0 := hb.positive 0 (by decide)
  have hb1 := hb.positive 1 (by decide)
  have hb3 := hb.positive 3 (by decide)
  have hb4 := hb.positive 4 (by decide)
  have h2 := hn 2
  have h5 := hn 5
  by_cases hx4 : x 4=0
  · rw [L_identity p beta x hb,hz,hx4,sub_zero,sub_zero]
    positivity
  have hr4 := resident hs 4 hx4
  have hd4 := difference4 hb hr4
  by_cases hx0 : x 0=0
  · have hd : 0 < beta 4-x 4 := by rw [hx0] at hd4; nlinarith [mul_pos hj hb0]
    rw [L_identity p beta x hb,hz,sub_zero]
    positivity
  have hr0 := resident hs 0 hx0
  by_cases hx1 : x 1=0
  · have he : L p x = p.a*(p.i*p.j*beta 1+p.d*beta 3+
        (p.i*p.j*p.e+p.d*p.h)*x 2) := by
      obtain ⟨_,hrb1,hrb3,_,hb2,_⟩ := reference p beta hb
      simp [growth,hb2] at hrb1 hrb3
      simp only [L,K,H,hr0,hr4,mul_zero,zero_add,add_zero]
      simp [growth,hx1,hz]
      linear_combination p.a*p.i*p.j*hrb1+p.a*p.d*hrb3+p.a*p.d*p.i*hd4
    rw [he]
    positivity
  have hr1 := resident hs 1 hx1
  have hQ : 0 < p.Q := by dsimp [Parameters.Q,Parameters.P]; positivity
  have hid : p.Q*(x 0-beta 0)=p.a*p.e*x 2+p.c*x 5 := by
    have hh := H_identity p beta x hb
    simp only [H,hr0,hr1,mul_zero,add_zero] at hh
    dsimp [Parameters.Q] at ⊢
    linear_combination hh-p.b*hd4
  have hdx : 0 ≤ x 0-beta 0 := by
    apply (mul_nonneg_iff_of_pos_left hQ).mp
    rw [hid]
    positivity
  have hg3 : 0 < growth p x 3 := by
    have hrb3 := hb.resident 3 (by decide)
    have hb2 := hb.absent 2 (by decide)
    have he : growth p x 3=beta 3+p.h*x 2+p.i*p.j*(x 0-beta 0) := by
      simp [growth,hb2] at hrb3
      simp [growth,hz]
      linear_combination hrb3+p.i*hd4
    rw [he]
    positivity
  simp only [L,K,H,hr0,hr1,hr4,mul_zero,add_zero,zero_add]
  positivity

theorem negative_L_physical57 (p : Parameters) (hp : Positive p) (beta x : State)
    (hb : FacePhysical p 27 beta) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x i*growth p x i=0) (hL : L p x < 0) : FacePhysical p 57 x := by
  have hx3 : x 3 ≠ 0 := by
    intro hz
    have := L_positive_of_zero3 p hp beta x hb hn hs hz
    linarith
  have hr3 := resident hs 3 hx3
  have hK : K p x < 0 := by
    simp only [L,hr3,mul_zero,add_zero] at hL
    by_contra! hh
    have := mul_nonneg hp.i.le hh
    linarith
  have hx4 : x 4 ≠ 0 := by
    intro hz
    have := K_positive_of_zero4 p hp beta x hb hn hz
    linarith
  have hr4 := resident hs 4 hx4
  have hx0 : x 0 ≠ 0 := by
    intro hz
    have hh := H_positive_of_zero0 p hp beta x hb hn hs hz
    have hk : 0 < K p x := by simpa [K,hr4] using mul_pos hp.j hh
    linarith
  have hr0 := resident hs 0 hx0
  have hx1 : x 1 = 0 := by
    by_contra hz
    have hr1 := resident hs 1 hz
    simpa [K,H,hr0,hr1,hr4] using hK
  have hg1 : growth p x 1 < 0 := by
    simp only [K,H,hr0,hr4,mul_zero,zero_add,add_zero] at hK
    by_contra! hh
    have := mul_nonneg hp.j.le (mul_nonneg hp.a.le hh)
    linarith
  have hb1 := hb.positive 1 (by decide)
  have hd4 := difference4 hb hr4
  have he1 : growth p x 1=beta 1-p.d*(x 0-beta 0)+p.e*x 2 := by
    have hrb1 := hb.resident 1 (by decide)
    have hb2 := hb.absent 2 (by decide)
    simp [growth,hb2] at hrb1
    simp [growth,hx1]
    linear_combination hrb1
  have hdx : 0 < x 0-beta 0 := by
    have he2 := mul_nonneg hp.e.le (hn 2)
    have hpos : 0 < p.d*(x 0-beta 0) := by linarith
    exact (mul_pos_iff_of_pos_left hp.d).mp hpos
  have he0 : (1+p.b*p.j)*(x 0-beta 0)=p.c*x 5-p.a*beta 1 := by
    have hrb0 := hb.resident 0 (by decide)
    have hb5 := hb.absent 5 (by decide)
    simp [growth,hb5] at hrb0
    have hrx0 := hr0
    simp [growth,hx1] at hrx0
    linear_combination hrb0-hrx0-p.b*hd4
  have hx5 : x 5 ≠ 0 := by
    intro hz
    have hb := hp.b
    have hj := hp.j
    have hc : 0 < 1+p.b*p.j := by positivity
    have hlhs := mul_pos hc hdx
    have hrhs := mul_pos hp.a hb1
    rw [hz,mul_zero] at he0
    linarith
  have hx2 : x 2 = 0 := by
    by_contra hz
    have heq (i : Fin 6) :
        PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) (fun _ => 1) i=0 := by
      change intrinsic p i + ∑ j, matrix p i j * 1 = 0
      rw [← growth_eq_perCapita]
      fin_cases i <;> simp [growth]
    have hstationary (i : Fin 6) : x i *
        PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) x i=0 := by
      change x i * (intrinsic p i + ∑ j, matrix p i j * x j) = 0
      rw [← growth_eq_perCapita]
      exact hs i
    obtain ⟨i,hi,hg⟩ := ProfileAInvaders.missing_invader_of_principal_positive
      (matrix p) (ProfileAPrincipalMinors.principal_positive p hp) (intrinsic p)
      (fun _ => 1) x (fun _ => zero_lt_one) heq hstationary ⟨1,hx1⟩
    change 0 < intrinsic p i + ∑ j, matrix p i j * x j at hg
    rw [← growth_eq_perCapita] at hg
    fin_cases i
    · exact hx0 hi
    · change 0 < growth p x 1 at hg
      exact lt_asymm hg hg1
    · exact hz hi
    · exact hx3 hi
    · exact hx4 hi
    · exact hx5 hi
  have hpos0 := lt_of_le_of_ne (hn 0) (Ne.symm hx0)
  have hpos3 := lt_of_le_of_ne (hn 3) (Ne.symm hx3)
  have hpos4 := lt_of_le_of_ne (hn 4) (Ne.symm hx4)
  have hpos5 := lt_of_le_of_ne (hn 5) (Ne.symm hx5)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    fin_cases i
    · exact False.elim (hi (by decide))
    · exact hx1
    · exact hx2
    · exact False.elim (hi (by decide))
    · exact False.elim (hi (by decide))
    · exact False.elim (hi (by decide))
  · intro i hi
    fin_cases i
    · exact hpos0
    · exact False.elim ((by decide : ¬ Present 57 1) hi)
    · exact False.elim ((by decide : ¬ Present 57 2) hi)
    · exact hpos3
    · exact hpos4
    · exact hpos5
  · intro i hi
    fin_cases i
    · exact hr0
    · exact False.elim ((by decide : ¬ Present 57 1) hi)
    · exact False.elim ((by decide : ¬ Present 57 2) hi)
    · exact hr3
    · exact hr4
    · exact resident hs 5 hx5

theorem reference_growth5_positive (p : Parameters) (hp : Positive p)
    (beta : State) (hb : FacePhysical p 27 beta) : 0 < growth p beta 5 := by
  obtain ⟨hr0,hr1,hr3,hr4,hz2,hz5⟩ := reference p beta hb
  simp [growth,hz2,hz5] at hr0 hr1 hr3 hr4
  have hQ : 0 < p.Q := by
    have ha := hp.a; have hd := hp.d; have hb := hp.b; have hj := hp.j
    dsimp [Parameters.Q,Parameters.P]
    positivity
  have hid : p.Q*(1-beta 0)=p.a*p.e+p.c := by
    dsimp [Parameters.Q,Parameters.P]
    linear_combination hr0+p.a*hr1-p.b*hr4
  have hright : 0 < p.a*p.e+p.c := add_pos (mul_pos hp.a hp.e) hp.c
  have hb0 : beta 0 < 1 := by nlinarith
  have hb4 : beta 4 < 1 := by nlinarith [mul_pos hp.j (sub_pos.mpr hb0)]
  have hb3 : beta 3 < 1 := by nlinarith [mul_pos hp.i (sub_pos.mpr hb4),hp.h]
  simp [growth,hz5]
  nlinarith [mul_pos hp.k (sub_pos.mpr hb0),mul_pos hp.l (sub_pos.mpr hb3)]

theorem positive_L_of_negative_growth5 (p : Parameters) (hp : Positive p)
    (beta x : State) (hb : FacePhysical p 27 beta) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x i*growth p x i=0) (hg5 : growth p x 5 < 0) : 0 < L p x := by
  by_contra! hL
  have hx5 : x 5=0 := (mul_eq_zero.mp (hs 5)).resolve_right hg5.ne
  have hx3 : x 3 ≠ 0 := by
    intro hz
    have := L_positive_of_zero3 p hp beta x hb hn hs hz
    linarith
  have hr3 := resident hs 3 hx3
  have hK : K p x ≤ 0 := by
    simp only [L,hr3,mul_zero,add_zero] at hL
    by_contra! hh
    have := mul_pos hp.i hh
    linarith
  have hx4 : x 4 ≠ 0 := by
    intro hz
    have := K_positive_of_zero4 p hp beta x hb hn hz
    linarith
  have hr4 := resident hs 4 hx4
  have hx0 : x 0 ≠ 0 := by
    intro hz
    have hh := H_positive_of_zero0 p hp beta x hb hn hs hz
    have hk : 0 < K p x := by simpa [K,hr4] using mul_pos hp.j hh
    linarith
  have hr0 := resident hs 0 hx0
  have hd4 := difference4 hb hr4
  have hx1 : x 1 ≠ 0 := by
    intro hz
    have hb1 := hb.positive 1 (by decide)
    have he1 : growth p x 1=beta 1-p.d*(x 0-beta 0)+p.e*x 2 := by
      have hrb1 := hb.resident 1 (by decide)
      have hb2 := hb.absent 2 (by decide)
      simp [growth,hb2] at hrb1
      simp [growth,hz]
      linear_combination hrb1
    have he0 : (1+p.b*p.j)*(x 0-beta 0)= -p.a*beta 1 := by
      have hrb0 := hb.resident 0 (by decide)
      have hb5 := hb.absent 5 (by decide)
      simp [growth,hb5] at hrb0
      have hrx0 := hr0
      simp [growth,hz,hx5] at hrx0
      linear_combination hrb0-hrx0-p.b*hd4
    have hc : 0 < 1+p.b*p.j := by
      have hb := hp.b; have hj := hp.j
      positivity
    have hdx : x 0-beta 0 < 0 := by nlinarith [mul_pos hp.a hb1]
    have hg1 : 0 < growth p x 1 := by
      have he2 := mul_nonneg hp.e.le (hn 2)
      nlinarith [mul_pos hp.d (neg_pos.mpr hdx)]
    have hk : 0 < K p x := by
      simp only [K,H,hr0,hr4,mul_zero,zero_add,add_zero]
      exact mul_pos hp.j (mul_pos hp.a hg1)
    linarith
  have hr1 := resident hs 1 hx1
  by_cases hx2 : x 2=0
  · have hQ : 0 < p.Q := by
      have ha := hp.a; have hd := hp.d; have hb := hp.b; have hj := hp.j
      dsimp [Parameters.Q,Parameters.P]
      positivity
    have hid : p.Q*(x 0-beta 0)=0 := by
      have hh := H_identity p beta x hb
      simp only [H,hr0,hr1,mul_zero,add_zero,hx2,hx5] at hh
      dsimp [Parameters.Q]
      linear_combination hh-p.b*hd4
    have he0 : x 0=beta 0 := by nlinarith
    have he4 : x 4=beta 4 := by rw [he0] at hd4; linarith
    have he3 : x 3=beta 3 := by
      have hrb3 := hb.resident 3 (by decide)
      have hb2 := hb.absent 2 (by decide)
      have hrx3 := hr3
      simp [growth,hb2] at hrb3
      simp [growth,hx2,he4] at hrx3
      linarith
    have he : growth p x 5=growth p beta 5 := by
      have hb5 := hb.absent 5 (by decide)
      simp [growth,hx5,hb5,he0,he3]
    have hpos := reference_growth5_positive p hp beta hb
    rw [he] at hg5
    linarith
  · have heq (i : Fin 6) :
        PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) (fun _ => 1) i=0 := by
      change intrinsic p i + ∑ j, matrix p i j * 1 = 0
      rw [← growth_eq_perCapita]
      fin_cases i <;> simp [growth]
    have hstationary (i : Fin 6) : x i *
        PositiveEquilibriumNormalization.growth (matrix p) (intrinsic p) x i=0 := by
      change x i * (intrinsic p i + ∑ j, matrix p i j * x j) = 0
      rw [← growth_eq_perCapita]
      exact hs i
    obtain ⟨i,hi,hg⟩ := ProfileAInvaders.missing_invader_of_principal_positive
      (matrix p) (ProfileAPrincipalMinors.principal_positive p hp) (intrinsic p)
      (fun _ => 1) x (fun _ => zero_lt_one) heq hstationary ⟨5,hx5⟩
    change 0 < intrinsic p i + ∑ j, matrix p i j * x j at hg
    rw [← growth_eq_perCapita] at hg
    fin_cases i
    · exact hx0 hi
    · exact hx1 hi
    · exact hx2 hi
    · exact hx3 hi
    · exact hx4 hi
    · change 0 < growth p x 5 at hg
      exact lt_asymm hg hg5

end Maths.SixSpeciesClassification.ProfileARowCollapse

import Maths.SixSpeciesClassification.ProfileASourceSix

/-! Actual source-six mixtures, retaining the original source and terminal
families. The old source block has positive mass; a source-six-only block
is ruled out separately by its strictly positive fifth growth rate. -/

namespace Maths.SixSpeciesClassification.ProfileASourceSixMixture
open ProfileAExclusion ProfileAMatrix ProfileASourceSix ProfileASourceCompensation
noncomputable section

structure Mixture (p : Parameters) where
  base : ProfileAMatrix.Mixture p
  theta : ℝ
  theta_nonneg : 0 ≤ theta
  theta_lt_one : theta < 1
  x6 : State
  physical6 : 0 < theta → FacePhysical p 6 x6

private theorem weighted_eq (w x y : ℝ) (hw : 0 ≤ w)
    (h : 0 < w → x=y) : w*x=w*y := by
  by_cases hz : w=0
  · simp [hz]
  · rw [h (lt_of_le_of_ne hw (Ne.symm hz))]

private theorem weighted_nonneg (w x : ℝ) (hw : 0 ≤ w)
    (h : 0 < w → 0 ≤ x) : 0 ≤ w*x := by
  by_cases hz : w=0
  · simp [hz]
  · exact mul_nonneg hw (h (lt_of_le_of_ne hw (Ne.symm hz)))

namespace Mixture
def mix {p : Parameters} (v : Mixture p) : Weights where
  s := v.theta
  t := 1-v.theta
  u := 0
  hs := v.theta_nonneg
  ht := sub_nonneg.mpr v.theta_lt_one.le
  hu := le_rfl
  normalized := by ring

def A {p : Parameters} (v : Mixture p) : State := blend v.mix v.x6 v.base.A 0

theorem A_formula {p : Parameters} (v : Mixture p) (i : Fin 6) :
    v.A i = v.theta*v.x6 i+(1-v.theta)*v.base.A i := by simp [A,blend,mix]

theorem A_growth {p : Parameters} (v : Mixture p) (i : Fin 6) :
    growth p v.A i = v.theta*growth p v.x6 i+(1-v.theta)*growth p v.base.A i := by
  rw [A,growth_blend]
  simp [mix]

theorem base_nonnegative {p : Parameters} (v : Mixture p) (i : Fin 6) :
    0 ≤ v.base.A i := by
  unfold ProfileAMatrix.Mixture.A blend
  exact add_nonneg (add_nonneg
    (weighted_nonneg _ _ v.base.sources.hs (fun h => (v.base.physical7 h).nonneg i))
    (weighted_nonneg _ _ v.base.sources.ht (fun h => (v.base.physical15 h).nonneg i)))
    (weighted_nonneg _ _ v.base.sources.hu (fun h => (v.base.physical23 h).nonneg i))

theorem A_nonnegative {p : Parameters} (v : Mixture p) (i : Fin 6) : 0 ≤ v.A i := by
  rw [v.A_formula]
  exact add_nonneg (weighted_nonneg _ _ v.theta_nonneg (fun h => (v.physical6 h).nonneg i))
    (mul_nonneg (sub_nonneg.mpr v.theta_lt_one.le) (v.base_nonnegative i))

theorem A_resident {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h6 : Present 6 i) (h7 : Present 7 i) (h15 : Present 15 i) (h23 : Present 23 i) :
    growth p v.A i = 0 := by
  rw [v.A_growth,v.base.source_resident i h7 h15 h23,mul_zero,add_zero]
  have h := weighted_eq _ _ _ v.theta_nonneg (fun h => (v.physical6 h).resident i h6)
  simpa only [mul_zero] using h

theorem A_of_absent6 {p : Parameters} (v : Mixture p) (i : Fin 6)
    (hi : ¬ Present 6 i) : v.A i = (1-v.theta)*v.base.A i := by
  rw [v.A_formula]
  have h := weighted_eq _ _ _ v.theta_nonneg (fun h => (v.physical6 h).absent i hi)
  simpa only [mul_zero,zero_add] using congrArg (fun z => z+(1-v.theta)*v.base.A i) h

theorem A5_zero {p : Parameters} (v : Mixture p) : v.A 5 = 0 := by
  rw [v.A_of_absent6 5 (by decide),v.base.source_absent 5 (by decide) (by decide) (by decide),mul_zero]

theorem A2_positive {p : Parameters} (v : Mixture p) : 0 < v.A 2 := by
  rw [v.A_formula]
  apply add_pos_of_nonneg_of_pos
  · exact weighted_nonneg _ _ v.theta_nonneg (fun h => (v.physical6 h).nonneg 2)
  · exact mul_pos (sub_pos.mpr v.theta_lt_one)
      (v.base.source_positive 2 (by decide) (by decide) (by decide))

theorem A0_growth_nonnegative {p : Parameters} (hp : Positive p) (v : Mixture p) :
    0 ≤ growth p v.A 0 := by
  rw [v.A_growth,v.base.source_resident 0 (by decide) (by decide) (by decide),mul_zero,add_zero]
  apply weighted_nonneg _ _ v.theta_nonneg
  intro ht
  have witness : ∃ y : State, 0 < y 0 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧
      growth p y 0 = 0 ∧ growth p y 1 = 0 ∧ growth p y 2 = 0 ∧ y 5 = 0 := by
    have build (mask : ℕ) (x : State) (hx : FacePhysical p mask x)
        (h0 : Present mask 0) (h1 : Present mask 1) (h2 : Present mask 2)
        (h5 : ¬ Present mask 5) :
        0 < x 0 ∧ 0 ≤ x 3 ∧ 0 ≤ x 4 ∧ growth p x 0 = 0 ∧
          growth p x 1 = 0 ∧ growth p x 2 = 0 ∧ x 5 = 0 :=
      ⟨hx.positive 0 h0,hx.nonneg 3,hx.nonneg 4,hx.resident 0 h0,
        hx.resident 1 h1,hx.resident 2 h2,hx.absent 5 h5⟩
    by_cases h7 : 0 < v.base.sources.s
    · exact ⟨v.base.x7,build 7 _ (v.base.physical7 h7) (by decide) (by decide) (by decide) (by decide)⟩
    by_cases h15 : 0 < v.base.sources.t
    · exact ⟨v.base.x15,build 15 _ (v.base.physical15 h15) (by decide) (by decide) (by decide) (by decide)⟩
    have h23 : 0 < v.base.sources.u := by linarith only [v.base.sources.normalized,h7,h15]
    exact ⟨v.base.x23,build 23 _ (v.base.physical23 h23) (by decide) (by decide) (by decide) (by decide)⟩
  obtain ⟨y,hy0,hy3,hy4,hr0,hr1,hr2,hy5⟩ := witness
  exact (source6_growth0_positive p hp v.x6 y (v.physical6 ht) hy0 hy3 hy4 hr0 hr1 hr2 hy5).le

/-- The terminal third population exceeds each physical source-15 third
population, so it also exceeds the extended source average. -/
theorem cross_population3 {p : Parameters} (hp : Positive p) (v : Mixture p) :
    v.A 3 < v.base.C 3 := by
  let s := v.base.sourceBlock hp
  have hC3 := v.base.terminal_positive 3 (by decide) (by decide) (by decide)
  have hC5 := v.base.terminal_positive 5 (by decide) (by decide) (by decide)
  have hA : v.A 3 ≤ v.base.A 3 := by
    rw [v.A_of_absent6 3 (by decide)]
    exact mul_le_of_le_one_left (v.base_nonnegative 3) (by linarith [v.theta_nonneg])
  apply hA.trans_lt
  by_cases hw : 0 < s.w15
  · have hs15 := s.physical15 hw
    have hw1 : s.w15 ≤ 1 := by linarith only [s.normalized,s.w7_nonneg,s.w23_nonneg]
    have hbase : v.base.A 3 ≤ s.s15 := by
      change s.A3 ≤ s.s15
      rw [s.population3]
      exact mul_le_of_le_one_left hs15.le hw1
    apply hbase.trans_lt
    have C2 := v.base.terminal_resident 2 (by decide) (by decide) (by decide)
    have C3 := v.base.terminal_resident 3 (by decide) (by decide) (by decide)
    have C4 := v.base.terminal_absent 4 (by decide) (by decide) (by decide)
    have heq : (1+p.f*p.h)*v.base.C 3 = s.F+p.h*p.g*v.base.C 5 := by
      rw [s.face7_growth]
      simp [growth,C4] at C2 C3
      linear_combination -p.h*C2-C3
    have hden : 0 < 1+p.f*p.h := by have := hp.f; have := hp.h; positivity
    have hpositive : 0 < p.h*p.g*v.base.C 5 := mul_pos (mul_pos hp.h hp.g) hC5
    have hgap : 0 < (1+p.f*p.h)*(v.base.C 3-s.s15) := by
      nlinarith only [heq,s.face15_resident,hpositive]
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hden).mp hgap)
  · have hz : s.w15 = 0 := by linarith only [s.w15_nonneg,hw]
    have hbase : v.base.A 3 = 0 := by
      change s.A3 = 0
      rw [s.population3,hz,zero_mul]
    rwa [hbase]

end Mixture

structure Saturated {p : Parameters} (v : Mixture p) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  eta : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  eta_pos : 0 < eta
  rows : ∀ i : Fin 6, alpha*growth p v.A i+beta*growth p v.base.x27 i+
    gamma*growth p v.base.C i+eta*growth p v.base.x57 i ≤ 0

private theorem four_product_le (a b c d A B C D : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) :
    a*b*c*d ≤ A*B*C*D := by
  have hab : a*b ≤ A*B := mul_le_mul h1 h2 hb (ha.trans h1)
  have hcd : c*d ≤ C*D := mul_le_mul h3 h4 hd (hc.trans h3)
  have h := mul_le_mul hab hcd (mul_nonneg hc hd)
    (mul_nonneg (ha.trans h1) (hb.trans h2))
  simpa only [mul_assoc] using h

/-- Every actual mixture with a source-six part and a nonempty old source
part is excluded by the six saturated rows. All growth signs and the
residual compensation are derived from the physical population equations. -/
theorem exclusion (p : Parameters) (hp : Positive p) (v : Mixture p)
    (s : Saturated v) : False := by
  let d := v.base.residentData hp
  let GA := growth p v.A 4
  let UA := -growth p v.A 5
  let EB := -growth p v.base.x27 2
  let GB := growth p v.base.x27 5
  let GC := growth p v.base.C 1
  let VC := -growth p v.base.C 4
  let GD := growth p v.base.x57 2
  let ID := -growth p v.base.x57 1
  let z := growth p v.A 0
  let G0 := growth p v.base.C 0
  let G3 := growth p v.A 3
  have hP : 0 < p.P := by dsimp [Parameters.P]; exact add_pos zero_lt_one (mul_pos hp.a hp.d)
  have hQ : 0 < p.Q := by dsimp [Parameters.Q]; exact add_pos hP (mul_pos hp.b hp.j)
  have hM : 0 < p.M := by dsimp [Parameters.M]; exact add_pos hp.k (mul_pos (mul_pos hp.i hp.j) hp.l)
  have hN : 0 < p.N := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
    dsimp [Parameters.N,Parameters.H]
    positivity
  have hshift : 0 < d.middleShift := (mul_pos_iff_of_pos_left hQ).mp
    (d.middle_resident ▸ add_pos (mul_pos hp.a hp.e) hp.c)
  have hGB : 0 < GB := by
    change 0 < d.GB
    rw [d.middle_rate]
    have := hp.k; have := hp.l; have := hp.h; have := hp.i; have := hp.j
    positivity
  have hGD : 0 < GD := by
    change 0 < d.GD
    have hden : 0 < 1+p.b*p.j+p.c*p.M := by
      have := hp.b; have := hp.j; have := hp.c
      positivity
    apply (mul_pos_iff_of_pos_left hden).mp
    rw [d.last_rate]
    have := hp.a; have := hp.f; have := hp.i; have := hp.j; have := hp.g
    positivity
  have A1 := v.A_resident 1 (by decide) (by decide) (by decide) (by decide)
  have A2 := v.A_resident 2 (by decide) (by decide) (by decide) (by decide)
  have A5 := v.A5_zero
  have B0 := v.base.physical27.resident 0 (by decide)
  have B1 := v.base.physical27.resident 1 (by decide)
  have B3 := v.base.physical27.resident 3 (by decide)
  have B4 := v.base.physical27.resident 4 (by decide)
  have B2 := v.base.physical27.absent 2 (by decide)
  have B5 := v.base.physical27.absent 5 (by decide)
  have C2 := v.base.terminal_resident 2 (by decide) (by decide) (by decide)
  have C3 := v.base.terminal_resident 3 (by decide) (by decide) (by decide)
  have C5 := v.base.terminal_resident 5 (by decide) (by decide) (by decide)
  have C4 := v.base.terminal_absent 4 (by decide) (by decide) (by decide)
  have D0 := v.base.physical57.resident 0 (by decide)
  have D3 := v.base.physical57.resident 3 (by decide)
  have D4 := v.base.physical57.resident 4 (by decide)
  have D5 := v.base.physical57.resident 5 (by decide)
  have row1 : s.gamma*GC ≤ s.eta*ID := by
    have h := s.rows 1
    rw [A1,B1] at h
    dsimp [GC,ID]
    linarith only [h]
  have row2 : s.eta*GD ≤ s.beta*EB := by
    have h := s.rows 2
    rw [A2,C2] at h
    dsimp [GD,EB]
    linarith only [h]
  have row4 : s.alpha*GA ≤ s.gamma*VC := by
    have h := s.rows 4
    rw [B4,D4] at h
    dsimp [GA,VC]
    linarith only [h]
  have row5 : s.beta*GB ≤ s.alpha*UA := by
    have h := s.rows 5
    rw [C5,D5] at h
    dsimp [GB,UA]
    linarith only [h]
  have hUA : 0 < UA := (mul_pos_iff_of_pos_left s.alpha_pos).mp
    ((mul_pos s.beta_pos hGB).trans_le row5)
  have hEB : 0 < EB := (mul_pos_iff_of_pos_left s.beta_pos).mp
    ((mul_pos s.eta_pos hGD).trans_le row2)
  have hz : 0 ≤ z := v.A0_growth_nonnegative hp
  have hG0 : G0 ≤ 0 := by
    have h := s.rows 0
    rw [B0,D0] at h
    have hsource := mul_nonneg s.alpha_pos.le hz
    change 0 ≤ s.alpha*growth p v.A 0 at hsource
    have hprod : s.gamma*G0 ≤ 0 := by dsimp [G0]; linarith only [h,hsource]
    exact nonpos_of_mul_nonpos_right hprod s.gamma_pos
  have hG3 : G3 ≤ 0 := by
    have h := s.rows 3
    rw [B3,C3,D3] at h
    have hprod : s.alpha*G3 ≤ 0 := by dsimp [G3]; simpa using h
    exact nonpos_of_mul_nonpos_right hprod s.alpha_pos
  have hr2 : EB = p.f*(v.base.x27 3-v.A 3)-v.A 2 := by
    dsimp [EB]
    simp [growth,B2,B5,A5] at A2 ⊢
    linear_combination -A2
  have hr3 : G3 = p.h*v.A 2+(v.base.x27 3-v.A 3)-p.i*(v.base.x27 4-v.A 4) := by
    dsimp [G3]
    simp [growth,B2] at B3 ⊢
    linear_combination B3
  obtain ⟨hR,hV⟩ := source_gap_positive p.f p.h p.i (v.A 2)
    (v.base.x27 3-v.A 3) (v.base.x27 4-v.A 4) EB G3 hp.f hp.h hp.i
    v.A2_positive hEB hG3 hr2 hr3
  have hB0 : v.base.x27 0 < 1 := by
    change 0 < 1-v.base.x27 0 at hshift
    linarith
  have hB3 : v.base.x27 3 < 1 := by
    have heq : v.base.x27 3 = 1-p.h-p.i*p.j*(1-v.base.x27 0) := by
      simp [growth,B2] at B3 B4
      linear_combination -B3-p.i*B4
    have hpos := mul_pos (mul_pos hp.i hp.j) (sub_pos.mpr hB0)
    linarith [hp.h]
  have hr4 : GA = p.j*(v.A 0-v.base.x27 0)+(v.base.x27 4-v.A 4) := by
    dsimp [GA]
    simp [growth] at B4 ⊢
    linear_combination B4
  have hrow5 : UA = p.k*(v.A 0-1)+p.l*(v.A 3-1)-1 := by
    simp [UA,growth,A5]
    ring
  obtain ⟨hGA,hpopulation⟩ := population_comparison p.j p.k p.l (v.A 0) (v.A 3)
    (v.base.x27 0) (v.base.x27 3) (v.A 0-v.base.x27 0)
    (v.base.x27 4-v.A 4) GA UA hp.j hp.k hp.l hB0 hB3
    (sub_pos.mp hR) hV hUA rfl hr4 hrow5
  have hVC : 0 < VC := (mul_pos_iff_of_pos_left s.gamma_pos).mp
    ((mul_pos s.alpha_pos hGA).trans_le row4)
  have hr0 : p.P*(v.A 0-v.base.x27 0) =
      p.a*p.e*v.A 2+p.b*(v.base.x27 4-v.A 4)-z := by
    dsimp [z,Parameters.P]
    simp [growth,A5,B2,B5] at A1 B0 B1 ⊢
    linear_combination B0-p.a*A1+p.a*B1
  have hfirst := source_comparison_with_residual p hp (v.A 2)
    (v.A 0-v.base.x27 0) (v.base.x27 4-v.A 4) (v.base.x27 3-v.A 3)
    GA EB G3 z v.A2_positive hG3 hr0 hr4 hr2 hr3
  have hcrossR : 0 < v.base.C 3-v.A 3 := sub_pos.mpr (v.cross_population3 hp)
  have hZ := v.base.terminal_positive 5 (by decide) (by decide) (by decide)
  have hcross2 : v.base.C 2-v.A 2 = -p.f*(v.base.C 3-v.A 3)+p.g*v.base.C 5 := by
    simp [growth,A5] at A2 C2
    linear_combination A2-C2
  have hcross3 : v.base.C 3-v.A 3 =
      p.h*(v.base.C 2-v.A 2)-p.i*v.A 4+G3 := by
    dsimp [G3]
    simp [growth,C4] at C3 ⊢
    linear_combination -C3
  have hXeq : (1+p.f*p.h)*(v.base.C 2-v.A 2) =
      p.g*v.base.C 5+p.f*p.i*v.A 4-p.f*G3 := by
    linear_combination hcross2-p.f*hcross3
  have hden : 0 < 1+p.f*p.h := by have := hp.f; have := hp.h; positivity
  have hX : 0 < v.base.C 2-v.A 2 := by
    apply (mul_pos_iff_of_pos_left hden).mp
    rw [hXeq]
    have hpos := mul_pos hp.g hZ
    have hn := mul_nonneg (mul_pos hp.f hp.i).le (v.A_nonnegative 4)
    have hneg := mul_nonpos_of_nonneg_of_nonpos hp.f.le hG3
    linarith only [hpos,hn,hneg]
  have hcross5 : UA = p.k*(v.A 0-v.base.C 0)-p.l*(v.base.C 3-v.A 3)-v.base.C 5 := by
    dsimp [UA]
    simp [growth,A5] at C5 ⊢
    linear_combination -C5
  have hgain : UA < p.k*(v.A 0-v.base.C 0) := by
    have hpos := mul_pos hp.l hcrossR
    linarith only [hcross5,hpos,hZ]
  have hid : p.a*GC = p.P*(v.A 0-v.base.C 0)+
      (p.b*v.A 4+p.c*v.base.C 5+p.a*p.e*(v.base.C 2-v.A 2))+z-G0 := by
    dsimp [GC,z,G0,Parameters.P]
    simp [growth,A5,C4] at A1 ⊢
    linear_combination p.a*A1
  have hrem : 0 < p.b*v.A 4+p.c*v.base.C 5+p.a*p.e*(v.base.C 2-v.A 2) :=
    add_pos (add_pos_of_nonneg_of_pos (mul_nonneg hp.b.le (v.A_nonnegative 4))
      (mul_pos hp.c hZ)) (mul_pos (mul_pos hp.a hp.e) hX)
  have hthird := cross_comparison_with_residual p.P p.a p.k UA GC
    (v.A 0-v.base.C 0) z G0
    (p.b*v.A 4+p.c*v.base.C 5+p.a*p.e*(v.base.C 2-v.A 2)) hP hp.k hrem hG0 hgain hid
  have hGC : 0 < GC := (mul_pos_iff_of_pos_left (mul_pos hp.a hp.k)).mp
    ((add_pos_of_pos_of_nonneg (mul_pos hP hUA) (mul_nonneg hp.k.le hz)).trans hthird)
  have hID : 0 < ID := (mul_pos_iff_of_pos_left s.eta_pos).mp
    ((mul_pos s.gamma_pos hGC).trans_le row1)
  have hsecond : p.L*VC < p.j*p.c*p.l*p.h*GD :=
    terminal_comparison p hp d.terminalT d.terminalX d.terminalW d.terminalY G0 GD VC
      d.terminalW_pos d.terminalY_nonneg hG0 d.terminal_row0 d.terminal_row4 d.terminal_row2
  have hfourth : p.a*p.M*ID < p.Q*GB :=
    fixed_comparison p.a p.b p.d p.j p.k p.i p.l p.c d.fixedT d.fixedZ d.fixedBeta GB ID
      hp.a hp.b hp.d hp.j hp.k hp.i hp.l hp.c d.fixedZ_pos
      d.fixed_row5 d.fixed_row1 d.fixed_row0
  have hprod := four_product_le
    (s.alpha*GA) (s.eta*GD) (s.gamma*GC) (s.beta*GB)
    (s.gamma*VC) (s.beta*EB) (s.eta*ID) (s.alpha*UA)
    (mul_pos s.alpha_pos hGA).le (mul_pos s.eta_pos hGD).le
    (mul_pos s.gamma_pos hGC).le (mul_pos s.beta_pos hGB).le row4 row2 row1 row5
  have hnormalized : (s.alpha*s.beta*s.gamma*s.eta)*(GA*GD*GC*GB) ≤
      (s.alpha*s.beta*s.gamma*s.eta)*(EB*VC*UA*ID) := by
    convert hprod using 1 <;> ring
  have hmass : 0 < s.alpha*s.beta*s.gamma*s.eta := by
    exact mul_pos (mul_pos (mul_pos s.alpha_pos s.beta_pos) s.gamma_pos) s.eta_pos
  have hsat : GA*GD*GC*GB ≤ EB*VC*UA*ID := by
    by_contra! hn
    have hpos := mul_pos hmass (sub_pos.mpr hn)
    nlinarith only [hnormalized,hpos]
  exact compensated_product_exclusion p hp GA UA EB GB GC VC GD ID z
    hGA hUA hEB hGB hGC hVC hGD hID hz hpopulation hfirst hsecond hthird hfourth hsat

end
end Maths.SixSpeciesClassification.ProfileASourceSixMixture

import Maths.SixSpeciesClassification.B01PhiTransport
import Maths.SixSpeciesClassification.BulkDistinctScalarCharts
import Maths.SixSpeciesClassification.BulkDistinctScalarChartHigh

/-! Lemma Y: the scalar gap `H50formal ≥ 0` with `q > 0` weakened to `h + q > 0`.

The y-input terminals force only `h+q > 0`. For `q > 0` this is `h50formal_nonneg`. For
`q ≤ 0`, `H50 = HU*(1+h) + HV*i + HW*j` is affine in `(h,i,j)`; an explicit dual
certificate with the cone multiplier `lam2` and the `h+q` multiplier `lam3` writes it as
`HU` plus nonnegative terms. Its coefficient conditions are astra's `hR_high` and
`hR_low_ge`/`hR_low_lt` (passed to `a0 ≥ 0` by the limit `a0 = ε → 0+`) and `Phi > 0`. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

section lift
variable (z : Parameters)

theorem lift_HR_cont : Continuous fun ε => (lift z ε).HR := by
  dsimp [lift,a0,d0,K,P,L,VD,T,S0,C3n,Li,Lj,D0oldn,HR,HV,HW]; fun_prop
theorem lift_HU_cont : Continuous fun ε => (lift z ε).HU := by
  dsimp [lift,a0,d0,K,P,L,VD,T,S0,C3n,D0oldn,HU]; fun_prop
theorem lift_budget_cont (τ : ℝ) : Continuous fun ε => (1-(lift z ε).d0-τ)*(lift z ε).P-(lift z ε).e*(lift z ε).T := by
  dsimp [lift,a0,d0,P,T]; fun_prop
theorem lift_HR_zero : (lift z 0).HR = z.HR := by
  dsimp [lift,a0,d0,K,P,L,VD,T,S0,C3n,Li,Lj,D0oldn,HR,HV,HW]; ring
theorem lift_HU_zero : (lift z 0).HU = z.HU := by
  dsimp [lift,a0,d0,K,P,L,VD,T,S0,C3n,D0oldn,HU]; ring
theorem lift_budget_zero (τ : ℝ) :
    (1-(lift z 0).d0-τ)*(lift z 0).P-(lift z 0).e*(lift z 0).T = (1-z.d0-τ)*z.P-z.e*z.T := by
  dsimp [lift,a0,d0,P,T]; ring

end lift

/-- A quantity that is eventually positive along `lift z ε`, `ε → 0+`, is nonnegative at `z`. -/
theorem nonneg_of_lift {F : ℝ → ℝ} (hF : Continuous F) {v : ℝ} (h0 : F 0 = v)
    (hev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0<F ε) : 0≤v := by
  have ht : Filter.Tendsto F (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds v) := by
    rw [← h0]; exact tendsto_nhdsWithin_of_tendsto_nhds (hF.tendsto 0)
  exact ge_of_tendsto ht (hev.mono fun _ h => le_of_lt h)

theorem eventually_pos_of_lift {F : ℝ → ℝ} (hF : Continuous F) {v : ℝ} (h0 : F 0 = v) (hv : 0<v) :
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0<F ε := by
  have := (hF.tendsto 0).eventually_const_lt (h0 ▸ hv)
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this

theorem HR_nonneg_high {z : Parameters} (hz : Base z) (he : 1<z.e) (hC2 : 0<z.C2n)
    (hw : 0≤z.omega) : 0≤z.HR := by
  have hC2e := eventually_pos_of_lift (lift_C2n_cont z) (lift_C2n_zero z) hC2
  refine nonneg_of_lift (lift_HR_cont z) (lift_HR_zero z) ?_
  filter_upwards [hC2e, eventually_mem_nhdsWithin] with ε hc hε
  exact hR_high (lift z ε) (lift_positives hz hε) he hc hw

theorem C3n_pos_base {z : Parameters} (hz : Base z) : 0<z.C3n := by
  have := hz.P_pos; have := hz.d0_pos; have := hz.a0_nonneg; have := hz.k; have := hz.l
  have := hz.p; have := hz.f; have := hz.g; have := hz.e
  dsimp [C3n,S0,T]; positivity

theorem HRHU_nonneg_low {z : Parameters} (hz : Base z) (he : 1<z.e) (hD0old : 0<z.D0oldn)
    (_hC2 : 0<z.C2n) (hω : z.omega<0) :
    0≤z.HR+z.HU*(-z.omega/(z.l*z.f)) := by
  set τ := -z.omega/(z.l*z.f) with hτdef
  have hτ : 0<τ := div_pos (neg_pos.mpr hω) (mul_pos hz.l hz.f)
  have hwt : z.omega = -z.l*z.f*τ := by
    rw [hτdef]; have := hz.l.ne'; have := hz.f.ne'; field_simp
  by_cases hb : 0<(1-z.d0-τ)*z.P-z.e*z.T
  · have hbe := eventually_pos_of_lift (lift_budget_cont z τ) (lift_budget_zero z τ) hb
    have hcont : Continuous fun ε => (lift z ε).HR+(lift z ε).HU*τ :=
      (lift_HR_cont z).add ((lift_HU_cont z).mul continuous_const)
    refine nonneg_of_lift hcont (by rw [lift_HR_zero, lift_HU_zero]) ?_
    filter_upwards [hbe, eventually_mem_nhdsWithin] with ε hbε hε
    by_cases hK : 1≤z.K
    · exact hR_low_ge (lift z ε) (lift_positives hz hε) he τ hτ hwt hbε hK
    · exact hR_low_lt (lift z ε) (lift_positives hz hε) he τ hτ hwt hbε (lt_of_not_ge hK)
  · push Not at hb
    rw [LowGeChart.actual_gap_identity]
    have hC3 := C3n_pos_base hz
    have hsum : 0<z.Li+z.Lj+τ*z.VD := by
      have := hz.d0_pos; have := hz.l; have := hz.g; have := hz.e; have := hz.k; have := hz.p
      have := hz.f; have := hz.VD_pos
      dsimp [Li,Lj,K]; positivity
    have h1 : 0<(z.e+z.b)*z.C3n*(z.Li+z.Lj+τ*z.VD) := by
      have := hz.e; have := hz.b; positivity
    have h2 : 0≤-(z.g*(z.e-1)*((1-z.d0-τ)*z.P-z.e*z.T)*z.D0oldn) := by
      have hg := hz.g; have he1 : 0<z.e-1 := sub_pos.mpr he
      have : z.g*(z.e-1)*((1-z.d0-τ)*z.P-z.e*z.T)*z.D0oldn ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hg he1)) hb) (le_of_lt hD0old)
      linarith
    linarith

theorem phi_pos {z : Parameters} (hz : Base z) (he : 1<z.e) (hω : z.omega<0)
    (hκ : 0<z.K-1+z.l) (hC2 : 0<z.C2n) : 0<Phi z := by
  have hf := hz.f; have hl := hz.l; have hk := hz.k
  have hd1 : 0<1-z.d0 := sub_pos.mpr (d0_lt_one hz hC2)
  have hx : 0<z.d0/(1-z.d0) := div_pos hz.d0_pos hd1
  have hs : 0≤z.p/z.k := div_nonneg hz.p (le_of_lt hk)
  have hK0 : 0<z.K := by have := hz.p; dsimp [K]; positivity
  by_cases hK : 1≤z.K
  · have hτ : 0< -z.omega/(z.l*z.f) := div_pos (neg_pos.mpr hω) (mul_pos hl hf)
    have hvid : z.l*(z.g-z.f*(-z.omega/(z.l*z.f)))=(1+z.f)*(z.K-1) := by
      field_simp; dsimp [omega]; ring
    have hv : 0≤z.g-z.f*(-z.omega/(z.l*z.f)) := by
      have : 0≤z.l*(z.g-z.f*(-z.omega/(z.l*z.f))) := by
        rw [hvid]; exact mul_nonneg (by linarith) (by linarith)
      exact (mul_nonneg_iff_of_pos_left hl).mp this
    have hpos := B01Phi.Chart1.chart1_positive z.a0 (z.e-1) z.f z.l _ z.C2n _ _ _
      hz.a0_nonneg (sub_pos.mpr he) hf hl hx hC2 hs hv hτ
    rw [← target1_eq_root] at hpos
    have hprod := mul_pos hpos (mul_pos hf hl)
    rw [chart1_identity z hz hC2] at hprod
    have hN : 0<1+z.f+z.l*(z.g-z.f*(-z.omega/(z.l*z.f))) := by positivity
    have hfac : 0<(1+z.f+z.l*(z.g-z.f*(-z.omega/(z.l*z.f))))*(1+z.d0/(1-z.d0))*(1+z.f)^3*(1+z.p/z.k) := by
      positivity
    exact (mul_pos_iff_of_pos_left hfac).mp hprod
  · push Not at hK
    have hr : 0<(1-z.K)/z.K := div_pos (by linarith) hK0
    have hpos := B01Phi.Chart2.chart2_positive z.a0 (z.e-1) z.f _ z.C2n _ z.g _ _
      hz.a0_nonneg (sub_pos.mpr he) hf hx hC2 hs hz.g hr hκ
    rw [← target2_eq_root] at hpos
    have hprod := mul_pos hpos (pow_pos hK0 3)
    rw [chart2_identity z hz hC2] at hprod
    have hfac : 0<(1+z.d0/(1-z.d0))*(1+z.p/z.k) := by positivity
    exact (mul_pos_iff_of_pos_left hfac).mp hprod

theorem HU_pos_base {z : Parameters} (hz : Base z) (he : 1<z.e) (hD0old : 0<z.D0oldn) : 0<z.HU := by
  have := C3n_pos_base hz; have := hz.VD_pos; have := hz.P_pos
  have := hz.e; have := hz.b; have := hz.g; have : 0<z.e-1 := sub_pos.mpr he
  dsimp [HU]; positivity

theorem HV_pos_base {z : Parameters} (hz : Base z) (he : 1<z.e) (hD0old : 0<z.D0oldn) : 0<z.HV := by
  have := C3n_pos_base hz; have := hz.P_pos; have := hz.d0_pos; have := hz.a0_nonneg
  have := hz.e; have := hz.b; have := hz.g; have := hz.l; have := hz.k; have := hz.p
  have : 0<z.e-1 := sub_pos.mpr he
  dsimp [HV,Li,K,S0,T]; positivity

theorem v0_pos_base {z : Parameters} (hz : Base z) (he : 1<z.e) (hD2 : 0<z.D2n) : 0<z.v0 := by
  have hd := hz.d0_pos
  have he1 : 0<z.e-1 := sub_pos.mpr he
  have hl := hz.l; have hf := hz.f; have hg := hz.g; have he0 := hz.e
  have hp : 0<z.D2n+(z.e-1+z.d0)*(1+z.l*z.g)+z.e*z.l*z.f*(z.e-1) := by positivity
  have hid : z.e*z.v0=z.D2n+(z.e-1+z.d0)*(1+z.l*z.g)+z.e*z.l*z.f*(z.e-1) := by
    dsimp [v0,D2n]; ring
  rw [←hid] at hp
  exact (mul_pos_iff_of_pos_left hz.e).mp hp

/-- **Lemma Y.** The scalar gap with `q > 0` weakened to `h+q > 0`. -/
theorem h50formal_nonneg_hq {z : Parameters} (hz : Base z) (he : 1<z.e) (hhq : 0<z.h+z.q)
    (hC2 : 0<z.C2n) (hD2 : 0<z.D2n) (hD0old : 0<z.D0oldn) (hC4 : 0<z.C4n)
    (hcone : 0< -z.v0+z.d0*z.Zcone) : 0≤z.H50formal := by
  by_cases hq : 0<z.q
  · exact h50formal_nonneg hz he hq hC2 hD2 hD0old hC4 hcone
  have hU := HU_pos_base hz he hD0old
  have hV := HV_pos_base hz he hD0old
  have hUW : 0<z.HU+z.HW := by
    rw [HUpHW_eq]
    have := C3n_pos_base hz; have := hz.VD_pos; have := hz.e; have := hz.b
    have := hz.d0_pos; have := hz.f; have := hz.g; have := hz.k; have := hz.p
    dsimp [Lj,K]; positivity
  have hh := hz.h; have hi := hz.i; have hj := hz.j; have hf := hz.f; have hl := hz.l
  have hdec : z.H50formal=z.HU*(1+z.h)+z.HV*z.i+z.HW*z.j := by
    rw [H50formal_decomposition]; dsimp [HR,q]; ring
  have hhq' : 0<z.h+z.i-z.j := by have : z.q=z.i-z.j := rfl; linarith
  by_cases hw : 0≤z.omega
  · have hR := HR_nonneg_high hz he hC2 hw
    rw [hdec]
    by_cases hW : 0≤z.HW
    · have : 0≤z.HU*(1+z.h)+z.HV*z.i+z.HW*z.j := by positivity
      linarith
    · push Not at hW
      have hid : z.HU*(1+z.h)+z.HV*z.i+z.HW*z.j =
          z.HU+(z.HU+z.HW)*z.h+z.HR*z.i+(-z.HW)*(z.h+z.i-z.j) := by dsimp [HR]; ring
      rw [hid]
      have h1 : 0≤(z.HU+z.HW)*z.h := by positivity
      have h2 : 0≤z.HR*z.i := mul_nonneg hR hi.le
      have h3 : 0≤(-z.HW)*(z.h+z.i-z.j) := mul_nonneg (by linarith) hhq'.le
      linarith
  push Not at hw
  have hwpos : 0< -z.omega := neg_pos.mpr hw
  have hA := HRHU_nonneg_low hz he hD0old hC2 hw
  have hζ : z.zeta<0 := by
    have hid : (1+z.f)*z.zeta=z.omega-z.f*z.l*z.g := by dsimp [zeta,omega]; ring
    have : (1+z.f)*z.zeta<0 := by have := hz.g; rw [hid]; nlinarith [mul_pos (mul_pos hf hl) this]
    by_contra hn; push Not at hn
    have := mul_nonneg (show (0:ℝ)≤1+z.f by linarith) hn; linarith
  have hconeL : 0<z.l*z.f*z.h+z.zeta*z.i+z.f*(z.K-1)*z.j := by
    have hv0 := v0_pos_base hz he hD2
    have hZ : 0<z.Zcone := by
      have : 0<z.d0*z.Zcone := by linarith
      exact (mul_pos_iff_of_pos_left hz.d0_pos).mp this
    have : z.Zcone=z.l*z.f*z.h+z.zeta*z.i+z.f*(z.K-1)*z.j := by
      dsimp [Zcone,zeta,omega,q]; ring
    linarith
  set w := -z.omega with hwdef
  set lam2 := max 0 (-z.HR/w) with hlam2
  set lam3 := max 0 (lam2*z.f*(z.K-1)-z.HW) with hlam3
  have hl2 : 0≤lam2 := le_max_left _ _
  have hl2' : -z.HR/w≤lam2 := le_max_right _ _
  have hl3 : 0≤lam3 := le_max_left _ _
  have hl3' : lam2*z.f*(z.K-1)-z.HW≤lam3 := le_max_right _ _
  have hl2w : -z.HR≤lam2*w := by
    have := mul_le_mul_of_nonneg_right hl2' hwpos.le
    rwa [div_mul_cancel₀ _ hwpos.ne'] at this
  have hwζ : -z.zeta-z.f*(z.K-1)=w := by rw [hwdef]; dsimp [zeta,omega]; ring
  -- coefficient of j
  have cj : 0≤z.HW-lam2*z.f*(z.K-1)+lam3 := by linarith
  -- coefficient of i
  have ci : 0≤z.HV-lam2*z.zeta-lam3 := by
    rcases le_total (lam2*z.f*(z.K-1)-z.HW) 0 with h | h
    · have : lam3=0 := by rw [hlam3]; exact max_eq_left h
      rw [this]; have := mul_nonpos_of_nonneg_of_nonpos hl2 hζ.le; linarith
    · have : lam3=lam2*z.f*(z.K-1)-z.HW := by rw [hlam3]; exact max_eq_right h
      rw [this]
      have hHR : z.HR=z.HV+z.HW := rfl
      have : z.HV-lam2*z.zeta-(lam2*z.f*(z.K-1)-z.HW)=z.HR+lam2*(-z.zeta-z.f*(z.K-1)) := by
        rw [hHR]; ring
      rw [this, hwζ]; linarith
  -- coefficient of h
  have ch : 0≤z.HU-lam2*z.l*z.f-lam3 := by
    have hτ : z.HU*w+z.HR*(z.l*z.f)=(z.l*z.f)*(z.HR+z.HU*(-z.omega/(z.l*z.f))) := by
      rw [hwdef]; have := hl.ne'; have := hf.ne'; field_simp; ring
    rcases le_total (-z.HR/w) 0 with h2 | h2
    · have hz2 : lam2=0 := by rw [hlam2]; exact max_eq_left h2
      rw [hz2] at hl3' ⊢
      rcases le_total (0*z.f*(z.K-1)-z.HW) 0 with h | h
      · have : lam3=0 := by rw [hlam3, hz2]; exact max_eq_left h
        rw [this]; linarith
      · have : lam3=0*z.f*(z.K-1)-z.HW := by rw [hlam3, hz2]; exact max_eq_right h
        rw [this]; linarith
    · have hz2 : lam2=-z.HR/w := by rw [hlam2]; exact max_eq_right h2
      have hHRneg : z.HR≤0 := by
        have := (div_nonneg_iff.mp h2)
        rcases this with ⟨h,_⟩ | ⟨_,h⟩
        · linarith
        · linarith
      rcases le_total (lam2*z.f*(z.K-1)-z.HW) 0 with h | h
      · have : lam3=0 := by rw [hlam3]; exact max_eq_left h
        rw [this]
        have hmul : w*(z.HU-lam2*z.l*z.f-0)=z.HU*w+z.HR*(z.l*z.f) := by
          rw [hz2]; field_simp; ring
        have : 0≤w*(z.HU-lam2*z.l*z.f-0) := by
          rw [hmul, hτ]; exact mul_nonneg (mul_pos hl hf).le hA
        exact (mul_nonneg_iff_of_pos_left hwpos).mp this
      · have : lam3=lam2*z.f*(z.K-1)-z.HW := by rw [hlam3]; exact max_eq_right h
        rw [this]
        have hmul : w*(z.HU-lam2*z.l*z.f-(lam2*z.f*(z.K-1)-z.HW))=
            (z.HU+z.HW)*w+z.HR*z.f*(z.K-1+z.l) := by
          rw [hz2]; field_simp; ring
        have : 0≤(z.HU+z.HW)*w+z.HR*z.f*(z.K-1+z.l) := by
          by_cases hκ : 0<z.K-1+z.l
          · have := phi_pos hz he hw hκ hC2
            dsimp only [Phi] at this; rw [hwdef]; linarith
          · push Not at hκ
            have := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hHRneg (by nlinarith : z.f*(z.K-1+z.l)≤0) ) le_rfl
            have h1 : 0≤z.HR*z.f*(z.K-1+z.l) := by
              have : z.HR*z.f*(z.K-1+z.l)=z.HR*(z.f*(z.K-1+z.l)) := by ring
              rw [this]; exact mul_nonneg_of_nonpos_of_nonpos hHRneg (by nlinarith)
            have h2 : 0≤(z.HU+z.HW)*w := mul_nonneg hUW.le hwpos.le
            linarith
        have : 0≤w*(z.HU-lam2*z.l*z.f-(lam2*z.f*(z.K-1)-z.HW)) := by rw [hmul]; exact this
        exact (mul_nonneg_iff_of_pos_left hwpos).mp this
  have key : z.H50formal=z.HU+(z.HU-lam2*z.l*z.f-lam3)*z.h+(z.HV-lam2*z.zeta-lam3)*z.i
      +(z.HW-lam2*z.f*(z.K-1)+lam3)*z.j
      +lam2*(z.l*z.f*z.h+z.zeta*z.i+z.f*(z.K-1)*z.j)+lam3*(z.h+z.i-z.j) := by
    rw [hdec]; ring
  rw [key]
  have t1 := mul_nonneg ch hh.le
  have t2 := mul_nonneg ci hi.le
  have t3 := mul_nonneg cj hj.le
  have t4 := mul_nonneg hl2 hconeL.le
  have t5 := mul_nonneg hl3 hhq'.le
  linarith

end Maths.SixSpeciesClassification.B01Pooled

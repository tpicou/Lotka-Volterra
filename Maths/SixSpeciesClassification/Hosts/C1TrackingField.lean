import Maths.SixSpeciesClassification.Hosts.C1ResidentCorrection

namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification Set Filter Topology
noncomputable section

def Rich (m : ℝ) (z : State) : Prop :=
  m < z 0 ∨ (m ≤ z 1 ∧ m ≤ z 5 ∧ m ≤ z 2 + z 4)

def blend (p a b : ℝ) := (1-p)*a+p*b

private theorem blend_abs {p a b C : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |blend p a b| ≤ C := by
  calc
    _ ≤ |(1-p)*a| + |p*b| := abs_add_le ..
    _ = (1-p)*|a| + p*|b| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq),abs_of_nonneg hp]
    _ ≤ (1-p)*C+p*C := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq)) (mul_le_mul_of_nonneg_left hb hp)
    _ = C := by ring

private theorem blend_error_left {p a b τ K C : ℝ} (hp : 0 ≤ p) (half : p ≤ 1/2)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : |a| ≤ C*(τ+K*p)) (hb : |b| ≤ C) :
    |blend p a b| ≤ C*τ + (2*C*(K+1))*(p*(1-p)) := by
  have hq : 0 ≤ 1-p := by linarith
  have h2 : p ≤ 2*(p*(1-p)) := by nlinarith [mul_nonneg hp (show 0 ≤ 1/2-p by linarith)]
  calc
    _ ≤ |(1-p)*a|+|p*b| := abs_add_le ..
    _ = (1-p)*|a|+p*|b| := by rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hp]
    _ ≤ |a|+p*C := add_le_add (by nlinarith [mul_nonneg hp (abs_nonneg a)]) (mul_le_mul_of_nonneg_left hb hp)
    _ ≤ C*(τ+K*p)+p*C := by linarith
    _ = C*τ+(C*(K+1))*p := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (by linarith : 0 ≤ K+1))]

def tracker (H : Interaction) (s l J θ : ℝ) (z : State) :=
  θ * blend (share z) (chartLog H true s l z) (chartLog H false s l z) + J*share z

def trackerRate (H : Interaction) (s l J θ : ℝ) (z : State) :=
  θ * blend (share z) (chartRate H true s l z) (chartRate H false s l z) +
    (J+θ*(chartLog H false s l z-chartLog H true s l z)) *
      ((share z*(1-share z))*speed H s z)

theorem tracker_deriv (H : Interaction) (s J θ : ℝ) {l : ℝ} (hl : 0 < l)
    {x : ℝ → State} (sol : Solution (matrix H s) (rates H s) x) (pos : ∀ i, 0 < x 0 i)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun v => tracker H s l J θ (x v)) (trackerRate H s l J θ (x t)) t := by
  have p := share_deriv H s sol pos ht
  have a := chart_deriv H true s hl sol ht
  have b := chart_deriv H false s hl sol ht
  convert ((((p.const_sub 1).mul a).add (p.mul b)).const_mul θ).add (p.const_mul J) using 1 <;>
    first | rfl | (unfold trackerRate blend; ring)

private theorem signed_le {θ a : ℝ} (hθ : θ=1 ∨ θ= -1) : θ*a ≤ |a| := by
  rcases hθ with rfl|rfl
  · simpa using le_abs_self a
  · simpa using neg_le_abs a

/-- One bounded correction works for any duration in the rich strip. For either
orientation its residual derivative error is controlled by total clone density. -/
theorem tracking_field (H : Interaction) (M m : ℝ) (hm : 0 < m) :
    ∃ l J B D : ℝ, 0 < l ∧ 0 < B ∧ 0 < D ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      ∀ z ∈ cube M, (∀ i, 0 < z i) → Rich m z → ∀ θ : ℝ, θ=1 ∨ θ= -1 →
        |tracker H s l J θ z| ≤ B ∧
        θ * residual H true z - trackerRate H s l J θ z ≤ D*(z 0+z 3) := by
  obtain ⟨l,K,hl,hK,charts⟩ := share_charts M m hm
  obtain ⟨ε,κ,hε,hκ,flight⟩ := positive_flight_speed H M
  obtain ⟨Ct,ht,ct⟩ := chart_controls H true l M hl
  obtain ⟨Cf,hf,cf⟩ := chart_controls H false l M hl
  have sc : Continuous (fun v : ℝ × State => speed H v.1 v.2) := by unfold speed perCapita matrix rates; fun_prop
  obtain ⟨S,hS,sp⟩ := uniform_bound (S:=cube M) isCompact_Icc (fun z => sc.continuousAt (x:=((0:ℝ),z)))
  let C := max Ct Cf
  have c1 : Ct ≤ C := le_max_left ..
  have c2 : Cf ≤ C := le_max_right ..
  have hC := ht.trans_le c1
  let F := 2*C*(K+1)
  have hF : 0 < F := by dsimp [F]; positivity
  let J := 2*C+F/κ
  have hJ : 0 < J := by dsimp [J]; positivity
  let e := min ε m
  have he : 0 < e := lt_min hε hm
  let G := C+(J+2*C)*S
  have hG : 0 < G := by dsimp [G]; positivity
  let D := max C (G/e)
  have dc : C ≤ D := le_max_left ..
  have dg : G ≤ D*e := (div_le_iff₀ he).mp (le_max_right ..)
  refine ⟨l,J,C+J,D,hl,add_pos hC hJ,hC.trans_le dc,?_⟩
  filter_upwards [flight,ct,cf,sp] with s hs h1 h2 h3 z box pos rich θ orient
  let p := share z
  let τ := z 0+z 3
  let g := residual H true z
  let U := chartLog H true s l z
  let V := chartLog H false s l z
  let a := g-chartRate H true s l z
  let b := g-chartRate H false s l z
  have absθ : |θ| = 1 := by rcases orient with rfl|rfl <;> norm_num
  have hp : 0 < p := (share_range z).1
  have hq : p < 1 := (share_range z).2
  obtain ⟨capU,capA,ap⟩ := h1 z box
  obtain ⟨capV,capB,bp⟩ := h2 z box
  have au : |U| ≤ C := capU.trans c1
  have av : |V| ≤ C := capV.trans c2
  have aa : |a| ≤ C := capA.trans c1
  have bb : |b| ≤ C := capB.trans c2
  have nn : 0 < τ := add_pos (pos 0) (pos 3)
  have non : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  have one : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg p]
  have gap : |θ*(V-U)| ≤ 2*C := by
    rw [abs_mul,absθ,one_mul]
    exact (abs_sub V U).trans (by linarith)
  have left : F/κ ≤ J+θ*(V-U) := by have neg := neg_abs_le (θ*(V-U)); dsimp [J]; linarith
  have right : |J+θ*(V-U)| ≤ J+2*C := by
    calc
      _ ≤ |J|+|θ*(V-U)| := abs_add_le ..
      _ ≤ _ := by rw [abs_of_pos hJ]; linarith
  constructor
  · unfold tracker
    calc
      _ ≤ |θ*blend p U V| + |J*p| := abs_add_le ..
      _ ≤ C+J := by
        rw [abs_mul,abs_mul,absθ,one_mul,abs_of_pos hJ,abs_of_pos hp]
        exact add_le_add (blend_abs hp.le hq.le au av) (by nlinarith [mul_nonneg hJ.le (sub_nonneg.mpr hq.le)])
  · have eq : θ*g - trackerRate H s l J θ z =
        θ*blend p a b-(J+θ*(V-U))*((p*(1-p))*speed H s z) := by
      dsimp only [trackerRate,blend,p,a,b,U,V,g]; ring
    rw [eq]
    by_cases small : τ ≤ e
    · have u : z 0 ≤ e := (le_add_of_nonneg_right (pos 3).le).trans small
      have v : z 3 ≤ e := (le_add_of_nonneg_left (pos 0).le).trans small
      have rich' := rich.resolve_left (not_lt.mpr (u.trans (min_le_right ..)))
      obtain ⟨atc,btc⟩ := charts z box pos rich'.1 rich'.2.1 rich'.2.2
      have err : |blend p a b| ≤ C*τ+F*(p*(1-p)) := by
        rcases le_total p (1/2) with half|half
        · obtain ⟨hr,om⟩ := atc half
          have ac := ap hr
          change |a| ≤ Ct*(τ+z 2) at ac
          have ac' := ac.trans (mul_le_mul c1 (add_le_add le_rfl om) (add_nonneg nn.le (pos 2).le) hC.le)
          exact blend_error_left hp.le half hK.le hC.le ac' bb
        · obtain ⟨hr,om⟩ := btc half
          have bc := bp hr
          change |b| ≤ Cf*(τ+z 4) at bc
          have bc' := bc.trans (mul_le_mul c2 (add_le_add le_rfl om) (add_nonneg nn.le (pos 4).le) hC.le)
          have step := blend_error_left (sub_nonneg.mpr hq.le) (by linarith : 1-p ≤ 1/2) hK.le hC.le bc' aa
          dsimp only [F,blend] at step ⊢
          rw [sub_sub_cancel] at step
          convert step using 1 <;> ring_nf
      have k := hs z (fun i => ⟨(pos i).le,box.2 i⟩) (u.trans (min_le_left ..)) (v.trans (min_le_left ..))
      have rel := mul_le_mul left k hκ.le ((div_pos hF hκ).le.trans left)
      rw [div_mul_cancel₀ F hκ.ne'] at rel
      have bound := mul_le_mul_of_nonneg_right rel non
      have mult := mul_le_mul_of_nonneg_right dc nn.le
      nlinarith only [signed_le (a:=blend p a b) orient,err,bound,mult]
    · have ab := blend_abs hp.le hq.le aa bb
      have absSpeed := h3 z box
      have product : |(J+θ*(V-U))*((p*(1-p))*speed H s z)| ≤ (J+2*C)*S := by
        rw [abs_mul,abs_mul,abs_of_nonneg non]
        have v := mul_le_mul one absSpeed (abs_nonneg _) zero_le_one
        rw [one_mul] at v
        exact mul_le_mul right v (by positivity) (by positivity)
      have step := mul_le_mul_of_nonneg_left (le_of_not_ge small) (hC.le.trans dc)
      dsimp only [G] at dg
      linarith only [signed_le (a:=blend p a b) orient,ab,neg_abs_le ((J+θ*(V-U))*((p*(1-p))*speed H s z)),product,dg,step]

end
end C1Hosts

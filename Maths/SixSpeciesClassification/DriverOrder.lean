import Maths.SixSpeciesClassification.SupportRatios

/-! Shared-driver row comparisons in the H04 and H12 root exclusions. -/
namespace Maths.SixSpeciesClassification.DriverOrder
open Set Filter Topology

/-- H is the common external input, with its sign absorbed into H. The
cross-coefficients cij and cji may vanish independently. -/
theorem cancel_driver (ri rj di dj cij cji bi bj H xi xj : ℝ) (hbj : bj ≠ 0) :
    (ri-di*xi+cij*xj+bi*H) - bi/bj*(rj-dj*xj+cji*xi+bj*H) =
      (ri-bi/bj*rj) - (di+bi/bj*cji)*xi + (cij+bi/bj*dj)*xj := by
  field_simp
  ring

/-- A weak invasion guard at the physical resident equilibrium already
gives a strict offset. This includes zero invasion. -/
theorem strict_offset {ri rj di cij cji bi bj H xi : ℝ}
    (hi : 0 < xi) (hdi : 0 < di) (hji : 0 ≤ cji) (hbi : 0 < bi) (hbj : 0 < bj)
    (resident : ri-di*xi+cij*0+bi*H = 0) (guard : rj+cji*xi+bj*H ≤ 0) :
    0 < ri-bi/bj*rj := by
  have hp := div_pos hbi hbj
  have hk : 0 < di + bi/bj*cji := add_pos_of_pos_of_nonneg hdi (mul_nonneg hp.le hji)
  have eqn := cancel_driver ri rj di 0 cij cji bi bj H xi 0 hbj.ne'
  rw [resident] at eqn
  simp only [mul_zero, sub_zero, add_zero] at eqn
  linarith only [eqn, mul_nonpos_of_nonneg_of_nonpos hp.le guard, mul_pos hk hi]

/-- A uniform inward derivative at and above a wall gives finite entry and
forward invariance, with an entry time that may depend on the trajectory. -/
theorem upper_wall {y dy : ℝ → ℝ} {C a : ℝ} (ha : 0 < a)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (dy t) t)
    (hin : ∀ t, 0 ≤ t → C ≤ y t → dy t ≤ -a) :
    (∀ s t, 0 ≤ s → s ≤ t → y s ≤ C → y t ≤ C) ∧
    ∀ᶠ t in atTop, y t ≤ C := by
  have inv (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hy : y s ≤ C) : y t ≤ C := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f := y) (f' := dy)
      (a := s) (b := t) (B := fun _ => C) (B' := fun _ => 0)
      (fun u hu => (hd u (hs.trans hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (hs.trans hu.1)).hasDerivWithinAt) hy
      (fun u => hasDerivAt_const u C) _ ⟨hst,le_rfl⟩
    intro u hu he
    exact (hin u (hs.trans hu.1) he.ge).trans_lt (neg_lt_zero.mpr ha)
  refine ⟨inv,?_⟩
  suffices hit : ∃ s : ℝ, 0 ≤ s ∧ y s ≤ C by
    obtain ⟨s,hs,hy⟩ := hit
    exact (eventually_ge_atTop s).mono fun t ht => inv s t hs ht hy
  by_contra! miss
  let T := (y 0-C)/a+1
  have hT : 0 ≤ T := by
    dsimp [T]
    linarith [div_pos (sub_pos.mpr (miss 0 le_rfl)) ha]
  have est := image_le_of_deriv_right_lt_deriv_boundary (f := y) (f' := dy)
    (a := 0) (b := 2*T) (B := fun t => y 0-(a/2)*t) (B' := fun _ => -(a/2))
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hd u hu.1).hasDerivWithinAt) (by simp)
    (fun u => by simpa using ((hasDerivAt_id u).const_mul (a/2)).const_sub (y 0))
    (fun u hu _ => (hin u hu.1 (miss u hu.1).le).trans_lt (by linarith))
    (x := 2*T) ⟨by linarith,le_rfl⟩
  have Tval : a*T = y 0-C+a := by dsimp [T]; field_simp
  linarith [miss (2*T) (by linarith)]

/-- The same explicit abundance wall works for every positive solution in
the box. Only the donor coordinate needs an upper bound. -/
theorem abundance_wall {xi xj gi gj : ℝ → ℝ} {p Δ K q M : ℝ}
    (hp : 0 < p) (hΔ : 0 < Δ) (hK : 0 < K) (hq : 0 ≤ q) (hM : 0 < M)
    (hi : ∀ t, 0 ≤ t → 0 < xi t) (hj : ∀ t, 0 ≤ t → 0 < xj t)
    (box : ∀ t, 0 ≤ t → xj t ≤ M)
    (di : ∀ t, 0 ≤ t → HasDerivAt xi (xi t * gi t) t)
    (dj : ∀ t, 0 ≤ t → HasDerivAt xj (xj t * gj t) t)
    (cancel : ∀ t, 0 ≤ t → gi t-p*gj t = Δ-K*xi t+q*xj t) :
    let c := (Δ/(2*K))/M^p
    0 < c ∧ (∀ s t, 0 ≤ s → s ≤ t → c*(xj s)^p ≤ xi s → c*(xj t)^p ≤ xi t) ∧
      ∀ᶠ t in atTop, c*(xj t)^p ≤ xi t := by
  let c := (Δ/(2*K))/M^p
  have hc : 0 < c := div_pos (div_pos hΔ (by positivity)) (Real.rpow_pos_of_pos hM _)
  let y := fun t => p*Real.log (xj t)-Real.log (xi t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y (p*gj t-gi t) t := by
    have dli : HasDerivAt (fun s => Real.log (xi s)) (gi t) t := by
      convert (di t ht).log (hi t ht).ne' using 1
      field_simp [(hi t ht).ne']
    have dlj : HasDerivAt (fun s => Real.log (xj s)) (gj t) t := by
      convert (dj t ht).log (hj t ht).ne' using 1
      field_simp [(hj t ht).ne']
    exact (dlj.const_mul p).sub dli
  have logEq (t : ℝ) (ht : 0 ≤ t) :
      Real.log (c*(xj t)^p) = Real.log c + p*Real.log (xj t) := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (hj t ht) _).ne', Real.log_rpow (hj t ht)]
  have wall (t : ℝ) (ht : 0 ≤ t) : y t ≤ -Real.log c ↔ c*(xj t)^p ≤ xi t := by
    rw [← Real.log_le_log_iff (mul_pos hc (Real.rpow_pos_of_pos (hj t ht) _)) (hi t ht), logEq t ht]
    dsimp [y]
    constructor <;> intro H <;> linarith
  have inward (t : ℝ) (ht : 0 ≤ t) (above : -Real.log c ≤ y t) : p*gj t-gi t ≤ -(Δ/2) := by
    have small : xi t ≤ c*(xj t)^p := by
      apply (Real.log_le_log_iff (hi t ht) (mul_pos hc (Real.rpow_pos_of_pos (hj t ht) _))).mp
      rw [logEq t ht]
      dsimp [y] at above
      linarith
    have powBound := Real.rpow_le_rpow (hj t ht).le (box t ht) hp.le
    have eqn : K*(c*M^p) = Δ/2 := by
      dsimp [c]
      field_simp [(Real.rpow_pos_of_pos hM p).ne']
    have bound := mul_le_mul_of_nonneg_left
      (small.trans (mul_le_mul_of_nonneg_left powBound hc.le)) hK.le
    rw [eqn] at bound
    linarith [cancel t ht, mul_nonneg hq (hj t ht).le]
  obtain ⟨inv,ev⟩ := upper_wall (half_pos hΔ) hd inward
  refine ⟨hc,fun s t hs ht H => (wall t (hs.trans ht)).mp (inv s t hs ht ((wall s hs).mpr H)),?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),ev] with t ht he using (wall t ht).mp he

/-- Along any convergent subnet of the absorbing tail, presence of the donor
forces presence of the protected species. -/
theorem limit_support {β : Type*} {l : Filter β} [l.NeBot] {xi xj : ℝ → ℝ}
    {time : β → ℝ} {c p yi yj : ℝ} (hc : 0 < c) (hj : 0 < yj)
    (ht : Tendsto time l atTop)
    (hxi : Tendsto (xi ∘ time) l (𝓝 yi)) (hxj : Tendsto (xj ∘ time) l (𝓝 yj))
    (hwall : ∀ᶠ t in atTop, c*(xj t)^p ≤ xi t) : 0 < yi := by
  have hpow := (Real.continuousAt_rpow_const yj p (Or.inl hj.ne')).tendsto.comp hxj
  exact (mul_pos hc (Real.rpow_pos_of_pos hj p)).trans_le
    (le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hpow) hxi (ht.eventually hwall))

/-- A resident anchor and a weak missing-species guard exclude the reverse
support at any limit of a positive trajectory in a common donor box. The
signed external driver may vary freely along that trajectory. -/
theorem opposite_support_excluded {β : Type*} {l : Filter β} [l.NeBot]
    {ri rj di dj cij cji bi bj anchor H₀ M yi yj : ℝ}
    (hdi : 0 < di) (hdj : 0 < dj) (hij : 0 ≤ cij) (hji : 0 ≤ cji)
    (hbi : 0 < bi) (hbj : 0 < bj) (hA : 0 < anchor)
    (resident : ri-di*anchor+cij*0+bi*H₀ = 0) (guard : rj+cji*anchor+bj*H₀ ≤ 0)
    (xi xj H : ℝ → ℝ) (hM : 0 < M)
    (hi : ∀ t, 0 ≤ t → 0 < xi t) (hj : ∀ t, 0 ≤ t → 0 < xj t)
    (box : ∀ t, 0 ≤ t → xj t ≤ M)
    (dxi : ∀ t, 0 ≤ t → HasDerivAt xi (xi t*(ri-di*xi t+cij*xj t+bi*H t)) t)
    (dxj : ∀ t, 0 ≤ t → HasDerivAt xj (xj t*(rj-dj*xj t+cji*xi t+bj*H t)) t)
    {time : β → ℝ} (ht : Tendsto time l atTop)
    (hxi : Tendsto (xi ∘ time) l (𝓝 yi)) (hxj : Tendsto (xj ∘ time) l (𝓝 yj))
    (present : 0 < yj) : 0 < yi := by
  have offset := strict_offset hA hdi hji hbi hbj resident guard
  have hp := div_pos hbi hbj
  obtain ⟨hc,_,wall⟩ := abundance_wall hp offset
    (add_pos_of_pos_of_nonneg hdi (mul_nonneg hp.le hji))
    (add_nonneg hij (mul_nonneg hp.le hdj.le)) hM hi hj box dxi dxj
    (fun t _ => cancel_driver _ _ _ _ _ _ _ _ _ _ _ hbj.ne')
  exact limit_support hc present ht hxi hxj wall

end Maths.SixSpeciesClassification.DriverOrder

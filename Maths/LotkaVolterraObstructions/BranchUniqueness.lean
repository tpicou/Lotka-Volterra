import Maths.LotkaVolterraObstructions.FamilyFlow
import Maths.LotkaVolterraObstructions.NodeWeights
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Contraction at equal log invader density in any relay dimension. The clock
argument follows the public six-species proof in Maths/Counterexample/BranchUniqueness.lean. -/
namespace RelayChain.BranchUniqueness
open Family Set Filter Topology
noncomputable section
variable {m : ℕ}

private abbrev inv (k : Fin 4) : Species m := .inl (invader k)
private def metricWeight (d : State m) (k : Fin 4) (i : Species m) := d i / node m k i
private def reducedField (k : Fin 4) (x : State m) (i : Species m) := field x i / rate x (inv k)
private def secant (d : State m) (k : Fin 4) (x y : State m) (i j : Species m) :=
  metricWeight d k i * (((if i = j then rate x i else 0) + y i * interaction i j) *
    rate y (inv k) - field y i * interaction (inv k) j)
private def form (M : Species m → Species m → ℝ) (v : State m) :=
  ∑ i, ∑ j, M i j * v i * v j

private theorem rate_sub (x y : State m) (i : Species m) :
    rate x i - rate y i = ∑ j, (interaction i j : ℝ)*(x j-y j) := by
  rw [rate_matrix,rate_matrix]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem secant_eq (d : State m) (k : Fin 4) (x y : State m)
    (hx : rate x (inv k) ≠ 0) (hy : rate y (inv k) ≠ 0) :
    form (secant d k x y) (x-y) =
      (∑ i, metricWeight d k i * (x i-y i) * (reducedField k x i-reducedField k y i)) *
        (rate x (inv k) * rate y (inv k)) := by
  classical
  unfold form
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, secant]
  calc
    _ = metricWeight d k i * (x i-y i) *
        ((((∑ j, (if i = j then rate x i else 0)*(x j-y j)) +
          y i * (∑ j, (interaction i j : ℝ)*(x j-y j))) * rate y (inv k)) -
          field y i * (∑ j, (interaction (inv k) j : ℝ)*(x j-y j))) := by
      rw [Finset.mul_sum _ _ (y i), ← Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum _ _ (field y i), ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← rate_sub]
      unfold reducedField field
      field_simp [hx,hy]
      ring

private theorem source_form (d : State m) (k : Fin 4) (v : State m)
    (hv : ∀ i, node m k i = 0 → v i = 0) :
    form (secant d k (node m k) (node m k)) v =
      rate (node m k) (inv k) * (∑ i, d i*v i*(∑ j, (interaction i j:ℝ)*v j)) := by
  classical
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : node m k i = 0
  · simp [hv i hi]
  have hp : 0 < node m k i := lt_of_le_of_ne (node_nonnegative ..) (Ne.symm hi)
  have hrate := (node_rate_zero_iff_resident m k i).mpr hp
  have hfield : field (node m k) i = 0 := by simp [field,hrate]
  rw [Finset.mul_sum _ _ (d i*v i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [secant, metricWeight, hfield, hrate]
  field_simp [hi]

private theorem form_perturbation (A B : Species m → Species m → ℝ) (v : State m)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ i j, |A i j - B i j| ≤ δ) :
    form A v ≤ form B v + ((Fintype.card (Species m):ℝ)*δ) * (∑ i, (v i)^2) := by
  have bound (i j : Species m) : (A i j-B i j)*v i*v j ≤ δ/2*((v i)^2+(v j)^2) := by
    calc
      _ ≤ |A i j-B i j| * (|v i| * |v j|) := by
        simpa [abs_mul,mul_assoc] using le_abs_self ((A i j-B i j)*v i*v j)
      _ ≤ δ * (|v i| * |v j|) := mul_le_mul_of_nonneg_right (h i j) (by positivity)
      _ ≤ _ := by
        have hh := mul_nonneg hδ (sq_nonneg (|v i| - |v j|))
        rw [sub_sq,sq_abs,sq_abs] at hh
        linarith
  have sum_bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j))
  simp only [sub_mul,Finset.sum_sub_distrib, ← Finset.mul_sum] at sum_bound
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at sum_bound
  unfold form
  linarith


private theorem rate_cont (i : Species m) : Continuous (fun x : State m => rate x i) :=
  (smooth_rate m i).continuous

private theorem secant_cont (d : State m) (k : Fin 4) (i j : Species m) :
    Continuous (fun p : State m × State m => secant d k p.1 p.2 i j) := by
  unfold secant field
  have hi := (rate_cont i).comp (continuous_fst (X:=State m) (Y:=State m))
  have hj := (rate_cont i).comp (continuous_snd (X:=State m) (Y:=State m))
  have hg := (rate_cont (inv k)).comp (continuous_snd (X:=State m) (Y:=State m))
  split <;> fun_prop

private def Certified (k : Fin 4) (d : State m) (c : ℝ) :=
  ∀ v : State m, (∀ i, node m k i = 0 → v i = 0) →
    (∑ i,d i*v i*(∑ j,(interaction i j:ℝ)*v j)) ≤ -c*(∑ i,v i^2)

private theorem reduced_contraction (k : Fin 4) (d : State m) {c : ℝ}
    (hc : 0 < c) (cert : Certified k d c) :
    ∀ᶠ p : State m × State m in 𝓝 (node m k,node m k),
      (∀ i, node m k i = 0 → p.1 i = p.2 i) →
        (∑ i, metricWeight d k i * (p.1 i-p.2 i) *
          (reducedField k p.1 i-reducedField k p.2 i)) ≤ 0 := by
  let z := node m k
  let e := rate z (inv k)
  let N : ℝ := Fintype.card (Species m)
  let δ := e*c/(N+1)
  have he : 0 < e := (positive_rate_iff m k _).mpr rfl
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hδ : 0 < δ := div_pos (mul_pos he hc) (by linarith)
  have margin : N*δ ≤ e*c := by
    have H : (N+1)*δ = e*c := by dsimp [δ]; field_simp [show N+1≠0 by linarith]
    linarith
  have hclose : ∀ᶠ p : State m × State m in 𝓝 (z,z), ∀ i j,
      |secant d k p.1 p.2 i j - secant d k z z i j| ≤ δ := by
    simp only [Filter.eventually_all]
    intro i j
    have cont : ContinuousAt (fun p : State m × State m => |secant d k p.1 p.2 i j-secant d k z z i j|) (z,z) := ((secant_cont d k i j).sub continuous_const).abs.continuousAt (x:=(z,z))
    have lt : |secant d k z z i j - secant d k z z i j| < δ := by simpa using hδ
    exact (cont.eventually (eventually_lt_nhds lt)).mono fun _ ht => ht.le
  have hg1 := ((rate_cont (inv k)).comp continuous_fst).continuousAt (x := (z,z))
  have hg2 := ((rate_cont (inv k)).comp continuous_snd).continuousAt (x := (z,z))
  filter_upwards [hclose,hg1.eventually (eventually_gt_nhds he),hg2.eventually (eventually_gt_nhds he)]
    with p hp h1 h2
  intro hv
  have hv' (i) (hi : node m k i = 0) : (p.1-p.2) i = 0 := sub_eq_zero.mpr (hv i hi)
  have hb := form_perturbation _ _ (p.1-p.2) δ hδ.le hp
  rw [secant_eq _ _ _ _ h1.ne' h2.ne',source_form _ _ _ hv'] at hb
  have hd := mul_le_mul_of_nonneg_left (cert _ hv') he.le
  have hm := mul_le_mul_of_nonneg_right margin
    (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg ((p.1-p.2) i)))
  apply nonpos_of_mul_nonpos_left (b := rate p.1 (inv k) * rate p.2 (inv k)) _ (mul_pos h1 h2)
  apply hb.trans
  change e * _ + (N*δ)*_ ≤ 0
  linarith only [hd,hm]

private theorem extend_clock {f : ℝ → ℝ} {a : ℝ} (hc : Continuous f)
    (hm : StrictMonoOn f (Iic a)) (hf : Tendsto f atBot atBot) :
    ∃ q : ℝ ≃o ℝ, ∀ t ≤ a, q t = f t := by
  let F := fun t => f (min t a) + max (t-a) 0
  have hl (t : ℝ) (h : t ≤ a) : F t = f t := by simp [F,min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
  have hr (t : ℝ) (h : a ≤ t) : F t = f a + (t-a) := by simp [F,min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  have hF : Continuous F := by unfold F; fun_prop
  have hb : Tendsto F atBot atBot :=
    hf.congr' ((eventually_le_atBot a).mono fun t ht => (hl t ht).symm)
  have htop : Tendsto F atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (max a (a+b-f a))] with t ht
    rw [hr t (le_trans (le_max_left ..) ht)]
    linarith [le_trans (le_max_right ..) ht]
  have hmono : StrictMono F := by
    intro u v huv
    by_cases hv : v ≤ a
    · rw [hl _ (huv.le.trans hv),hl _ hv]
      exact hm (huv.le.trans hv) hv huv
    · by_cases hu : u ≤ a
      · rw [hl _ hu,hr _ (le_of_not_ge hv)]
        have h := hm.monotoneOn hu (le_refl a) hu
        linarith
      · rw [hr _ (le_of_not_ge hu),hr _ (le_of_not_ge hv)]; linarith
  exact ⟨StrictMono.orderIsoOfSurjective F hmono (hF.surjective htop hb),hl⟩

private theorem clock_for_orbit (k : Fin 4) (x : ℝ → State m)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hp : ∀ t, 0 < x t (inv k)) (hback : Tendsto x atBot (𝓝 (node m k))) :
    ∃ q : ℝ ≃o ℝ, (∀ᶠ t in atBot, q t = Real.log (x t (inv k))) ∧
      ∀ᶠ s in atBot, ∀ i, HasDerivAt (fun u => x (q.symm u) i)
        (reducedField k (x (q.symm s)) i) s := by
  let L := fun t => Real.log (x t (inv k))
  have hd (t : ℝ) : HasDerivAt L (rate (x t) (inv k)) t := by
    have h := (hx t (inv k)).log (hp t).ne'
    simpa [L,field,mul_div_cancel_left₀ _ (hp t).ne'] using h
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : ∀ᶠ t in atBot, 0 < rate (x t) (inv k) :=
    (((rate_cont _).continuousAt.tendsto.comp hback).eventually
      (eventually_gt_nhds ((positive_rate_iff m k (inv k)).mpr rfl)))
  obtain ⟨a,ha⟩ := eventually_atBot.mp hg
  have hm : StrictMonoOn L (Iic a) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [(hd t).deriv]
    exact ha t (interior_subset (s := Iic a) ht)
  have hn : node m k (inv k) = 0 := by fin_cases k <;> norm_num [inv, Family.invader,node,nodeCore,lift]
  have hx0 := tendsto_pi_nhds.mp hback (inv k)
  rw [hn] at hx0
  have hlimit : Tendsto L atBot atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hx0,Eventually.of_forall hp⟩)
  obtain ⟨q,hq⟩ := extend_clock hc hm hlimit
  refine ⟨q,(eventually_le_atBot a).mono hq,?_⟩
  filter_upwards [eventually_lt_atBot (q a)] with s hs
  have ht : q.symm s < a := q.lt_iff_lt.mp (by simpa using hs)
  have heq : ∀ᶠ b in 𝓝 s, L (q.symm b) = b := by
    filter_upwards [Iio_mem_nhds hs] with b hb
    have hb' : q.symm b < a := q.lt_iff_lt.mp (by simpa using hb)
    rw [← hq _ hb'.le,q.apply_symm_apply]
  have hinv := (hd (q.symm s)).of_local_left_inverse q.symm.continuous.continuousAt
    (ha _ ht.le).ne' heq
  intro i
  simpa [reducedField,div_eq_mul_inv,Function.comp_def] using (hx (q.symm s) i).comp s hinv

private def branchEnergy (d : State m) (k : Fin 4) (x y : State m) : ℝ :=
  ∑ i, (metricWeight d k i/2)*(x i-y i)^2

private theorem metric_nonneg {d : State m} (hd : ∀ i,0<d i) (k : Fin 4) (i : Species m) :
    0 ≤ metricWeight d k i := div_nonneg (hd i).le (node_nonnegative ..)

private theorem metric_positive {d : State m} (hd : ∀ i,0<d i) (k : Fin 4) (i : Species m)
    (h : node m k i ≠ 0) : 0 < metricWeight d k i :=
  div_pos (hd i) (lt_of_le_of_ne (node_nonnegative ..) (Ne.symm h))

set_option maxHeartbeats 800000 in
private theorem reduced_curves_meet (k : Fin 4) (d : State m) {c : ℝ} (hd : ∀ i,0<d i)
    (hc : 0<c) (cert : Certified k d c) (x y : ℝ → State m)
    (hx : ∀ᶠ t in atBot, ∀ i, HasDerivAt (fun s => x s i) (reducedField k (x t) i) t)
    (hy : ∀ᶠ t in atBot, ∀ i, HasDerivAt (fun s => y s i) (reducedField k (y t) i) t)
    (bx : Tendsto x atBot (𝓝 (node m k))) (by' : Tendsto y atBot (𝓝 (node m k)))
    (ha : ∀ᶠ t in atBot, ∀ i, node m k i = 0 → x t i = y t i) :
    ∀ᶠ t in atBot, x t = y t := by
  let E := fun t => branchEnergy d k (x t) (y t)
  let D := fun t => ∑ i, metricWeight d k i * (x t i-y t i) *
    (reducedField k (x t) i-reducedField k (y t) i)
  have hpair : Tendsto (fun t => (x t,y t)) atBot (𝓝 (node m k,node m k)) :=
    bx.prodMk_nhds by'
  have deriv : ∀ᶠ t in atBot, HasDerivAt E (D t) t := by
    filter_upwards [hx,hy] with t h1 h2
    apply HasDerivAt.fun_sum
    intro i _
    convert (((h1 i).sub (h2 i)).pow 2).const_mul (metricWeight d k i / 2) using 1
    simp only [Pi.sub_apply]
    ring
  have signD : ∀ᶠ t in atBot, D t ≤ 0 := by
    filter_upwards [hpair.eventually (reduced_contraction k d hc cert),ha] with t h hh using h hh
  obtain ⟨A,hA⟩ := eventually_atBot.mp (deriv.and signD)
  have mono : AntitoneOn E (Iic A) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
    (fun t ht => (hA t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hA t (interior_subset (s := Iic A) ht)).1.hasDerivWithinAt)
    (fun t ht => (hA t (interior_subset (s := Iic A) ht)).2)
  have hlim : Tendsto E atBot (𝓝 0) := by
    have hc : Continuous (fun p : State m × State m => branchEnergy d k p.1 p.2) := by
      unfold branchEnergy
      fun_prop
    have he : branchEnergy d k (node m k) (node m k) = 0 := by simp [branchEnergy]
    have H := (hc.tendsto (node m k,node m k)).comp hpair
    change Tendsto E atBot (𝓝 (branchEnergy d k (node m k) (node m k))) at H
    rwa [he] at H
  filter_upwards [ha,eventually_le_atBot A] with t ht hA'
  have ht0 : E t ≤ 0 := ge_of_tendsto hlim ((eventually_le_atBot t).mono
    (fun u hu => mono (hu.trans hA') hA' hu))
  funext i
  by_cases hi : node m k i = 0
  · exact ht i hi
  · have bound := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => metricWeight d k j / 2 * (x t j-y t j)^2)
        (fun j _ => mul_nonneg (div_nonneg (metric_nonneg hd k j) (by norm_num)) (sq_nonneg _))
        (Finset.mem_univ i)
    change _ ≤ E t at bound
    have hzero := bound.trans ht0
    have hm := metric_positive hd k i hi
    by_contra hne
    exact (not_lt_of_ge hzero) (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

/-- Uniqueness of the outgoing branch as an orbit. Every point on either
trajectory occurs on the other. The time parameters may have different origins. -/
private theorem meet_of_certificate (k : Fin 4) (d : State m) {c : ℝ} (hd : ∀ i,0<d i)
    (hc : 0<c) (cert : Certified k d c) (x y : ℝ → State m)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hy : ∀ t i, HasDerivAt (fun s => y s i) (field (y t) i) t)
    (bx : Tendsto x atBot (𝓝 (node m k))) (by' : Tendsto y atBot (𝓝 (node m k)))
    (px : ∀ t, 0 < x t (inv k)) (py : ∀ t, 0 < y t (inv k))
    (ax : ∀ t i, node m k i = 0 → i ≠ inv k → x t i = 0)
    (ay : ∀ t i, node m k i = 0 → i ≠ inv k → y t i = 0) :
    ∀ T, ∃ S, x T = y S := by
  obtain ⟨q,cq,dq⟩ := clock_for_orbit k x hx px bx
  obtain ⟨r,cr,dr⟩ := clock_for_orbit k y hy py by'
  have eqi : ∀ᶠ s in atBot, ∀ i, node m k i = 0 → x (q.symm s) i = y (r.symm s) i := by
    filter_upwards [q.symm.tendsto_atBot.eventually cq,r.symm.tendsto_atBot.eventually cr] with s hq hr
    intro i hi
    by_cases hj : i = inv k
    · subst i
      rw [q.apply_symm_apply] at hq
      rw [r.apply_symm_apply] at hr
      exact Real.log_injOn_pos (px _) (py _) (hq.symm.trans hr)
    · rw [ax _ _ hi hj,ay _ _ hi hj]
  have em := reduced_curves_meet k d hd hc cert (x ∘ q.symm) (y ∘ r.symm) dq dr
    (bx.comp q.symm.tendsto_atBot) (by'.comp r.symm.tendsto_atBot) eqi
  intro T
  obtain ⟨u,he,hu⟩ := (em.and (q.symm.tendsto_atBot.eventually (eventually_le_atBot T))).exists
  let X := fun t => x (q.symm u + t)
  let Y := fun t => y (r.symm u + t)
  have hX : Solution X := by
    intro t _
    apply hasDerivAt_pi.mpr
    intro i
    simpa [X,Function.comp_def] using (hx (q.symm u+t) i).comp t ((hasDerivAt_id t).const_add _)
  have hY : Solution Y := by
    intro t _
    apply hasDerivAt_pi.mpr
    intro i
    simpa [Y,Function.comp_def] using (hy (r.symm u+t) i).comp t ((hasDerivAt_id t).const_add _)
  have h0 : X 0 = Y 0 := by simpa [X,Y,Function.comp_def] using he
  refine ⟨r.symm u+(T-q.symm u),?_⟩
  simpa [X,Y] using BoxFlow.forward_unique field (smooth_field m) hX hY h0 (sub_nonneg.mpr hu)

/-- Any two complete solutions on the outgoing face with the same source and
a positive invader trace the same geometric orbit. -/
theorem outgoing_orbits_meet (m : ℕ) (k : Fin 4) (x y : ℝ → State m)
    (hx : ∀ t, HasDerivAt x (field (x t)) t) (hy : ∀ t, HasDerivAt y (field (y t)) t)
    (bx : Tendsto x atBot (𝓝 (node m k))) (by' : Tendsto y atBot (𝓝 (node m k)))
    (px : ∀ t, 0 < x t (.inl (invader k))) (py : ∀ t, 0 < y t (.inl (invader k)))
    (ax : ∀ t i, node m k i = 0 → i ≠ .inl (invader k) → x t i = 0)
    (ay : ∀ t i, node m k i = 0 → i ≠ .inl (invader k) → y t i = 0) :
    ∀ T, ∃ S, x T = y S := by
  obtain ⟨d,c,hd,hc,cert⟩ := NodeWeights.resident_weights m k
  exact meet_of_certificate k d hd hc cert x y
    (fun t => hasDerivAt_pi.mp (hx t)) (fun t => hasDerivAt_pi.mp (hy t)) bx by' px py ax ay

/-- A single constant time shift aligns the full parametrized outgoing solutions. -/
theorem outgoing_orbits_translate (m : ℕ) (k : Fin 4) (x y : ℝ → State m)
    (hx : ∀ t, HasDerivAt x (field (x t)) t) (hy : ∀ t, HasDerivAt y (field (y t)) t)
    (bx : Tendsto x atBot (𝓝 (node m k))) (by' : Tendsto y atBot (𝓝 (node m k)))
    (px : ∀ t, 0 < x t (.inl (invader k))) (py : ∀ t, 0 < y t (.inl (invader k)))
    (ax : ∀ t i, node m k i = 0 → i ≠ .inl (invader k) → x t i = 0)
    (ay : ∀ t i, node m k i = 0 → i ≠ .inl (invader k) → y t i = 0) :
    ∃ τ : ℝ, ∀ t, x t = y (τ+t) := by
  obtain ⟨τ,hit⟩ := outgoing_orbits_meet m k x y hx hy bx by' px py ax ay 0
  let f := fun t => y (τ+t)
  have hf (t : ℝ) : HasDerivAt f (field (f t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [f,Function.comp_def] using (hasDerivAt_pi.mp (hy (τ+t)) i).comp t ((hasDerivAt_id t).const_add τ)
  have h0 : x 0 = f 0 := by simpa [f] using hit
  refine ⟨τ,fun t => ?_⟩
  rcases le_total 0 t with ht|ht
  · exact BoxFlow.forward_unique field (smooth_field m) (fun u _ => hx u)
      (fun u _ => hf u) h0 ht
  · have rev {h : ℝ → State m} (dh : ∀ u, HasDerivAt h (field (h u)) u) :
        BoxFlow.ForwardSolution (fun z => -field z) (fun u => h (-u)) := by
      intro u _
      apply hasDerivAt_pi.mpr
      intro i
      simpa [Function.comp_def] using (hasDerivAt_pi.mp (dh (-u)) i).comp u (hasDerivAt_id u).neg
    have eqn := BoxFlow.forward_unique (fun z => -field z) (smooth_field m).neg
      (rev hx) (rev hf) (by simpa using h0) (neg_nonneg.mpr ht)
    simpa [f] using eqn

/-- The support of a complete real solution is independent of the reference time. -/
private theorem complete_support {x : ℝ → State m} (hx : ∀ t, HasDerivAt x (field (x t)) t)
    (i : Species m) (a b : ℝ) : (x a i = 0 ↔ x b i = 0) ∧ (0<x a i ↔ 0<x b i) := by
  have forward (u v : ℝ) (huv : u ≤ v) : (x v i=0 ↔ x u i=0) ∧ (0<x v i ↔ 0<x u i) := by
    let f := fun t => x (u+t)
    have hf : Solution f := by
      intro t _
      apply hasDerivAt_pi.mpr
      intro j
      simpa [f,Function.comp_def] using
        (hasDerivAt_pi.mp (hx (u+t)) j).comp t ((hasDerivAt_id t).const_add u)
    simpa [f] using support hf i (sub_nonneg.mpr huv)
  rcases le_total a b with h|h
  · exact ⟨(forward _ _ h).1.symm,(forward _ _ h).2.symm⟩
  · exact forward _ _ h

/-- Species absent from a source with negative growth there vanish on the
whole incoming tail and therefore on the whole complete solution. -/
theorem absent_of_backward_limit (m : ℕ) (k : Fin 4) {x : ℝ → State m}
    (hx : ∀ t, HasDerivAt x (field (x t)) t) (bx : Tendsto x atBot (𝓝 (node m k)))
    (i : Species m) (hi : node m k i=0) (hne : i ≠ .inl (invader k)) : ∀ t, x t i=0 := by
  have hneg : rate (node m k) i < 0 := by
    apply lt_of_le_of_ne (le_of_not_gt (fun h => hne ((positive_rate_iff m k i).mp h)))
    intro e
    exact (lt_irrefl 0) (hi ▸ (node_rate_zero_iff_resident m k i).mp e)
  have ev := ((rate_cont i).continuousAt.tendsto.comp bx).eventually (eventually_lt_nhds hneg)
  obtain ⟨A,hA⟩ := eventually_atBot.mp ev
  let f := fun t => (x t i)^2
  let g := fun t => (2*(x t i)^2)*rate (x t) i
  have deriv (t : ℝ) : HasDerivAt f (g t) t := by
    convert (hasDerivAt_pi.mp (hx t) i).pow 2 using 1
    simp [g,field]
    ring
  have mono : AntitoneOn f (Iic A) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
    (fun t _ => (deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (deriv t).hasDerivWithinAt)
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (hA t (show t ∈ Iic A from interior_subset ht)).le)
  have hf : Tendsto f atBot (𝓝 0) := by simpa [f,hi] using (tendsto_pi_nhds.mp bx i).pow 2
  have hzero : f A ≤ 0 := ge_of_tendsto hf ((eventually_le_atBot A).mono fun t ht =>
    mono ht (show A ≤ A from le_refl A) ht)
  have hA0 : x A i = 0 := by change (x A i)^2 ≤ 0 at hzero; nlinarith
  exact fun t => ((complete_support hx i A t).1).mp hA0

/-- A positive invader at one time on each complete solution, together with
their common past limit, determines the whole outgoing orbit up to translation. -/
theorem outgoing_unique_of_backward_limit (m : ℕ) (k : Fin 4) (x y : ℝ → State m)
    (hx : ∀ t, HasDerivAt x (field (x t)) t) (hy : ∀ t, HasDerivAt y (field (y t)) t)
    (bx : Tendsto x atBot (𝓝 (node m k))) (by' : Tendsto y atBot (𝓝 (node m k)))
    (px : ∃ t, 0 < x t (.inl (invader k))) (py : ∃ t, 0 < y t (.inl (invader k))) :
    ∃ τ : ℝ, ∀ t, x t = y (τ+t) := by
  obtain ⟨a,hpa⟩ := px
  obtain ⟨b,hpb⟩ := py
  apply outgoing_orbits_translate m k x y hx hy bx by'
    (fun t => ((complete_support hx _ a t).2).mp hpa)
    (fun t => ((complete_support hy _ b t).2).mp hpb)
  · exact fun t i hi hne => absent_of_backward_limit m k hx bx i hi hne t
  · exact fun t i hi hne => absent_of_backward_limit m k hy by' i hi hne t

end
end RelayChain.BranchUniqueness
#print axioms RelayChain.BranchUniqueness.outgoing_orbits_meet
#print axioms RelayChain.BranchUniqueness.outgoing_orbits_translate
#print axioms RelayChain.BranchUniqueness.outgoing_unique_of_backward_limit

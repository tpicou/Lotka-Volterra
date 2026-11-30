import Maths.Counterexample.Exit
import Maths.Counterexample.GlobalFlow

/-! Contraction on the resident coordinates after the invader density is used as a clock. -/

namespace Maths.Counterexample

open Set Filter Topology

noncomputable section

private def metricWeight (k : Fin 4) (i : Fin 6) : ℝ :=
  sourceWeights k i / cycleNode k i

def reducedField (k : Fin 4) (x : State) (i : Fin 6) : ℝ :=
  field x i / growth x (invader k)

private def secant (k : Fin 4) (x y : State) (i j : Fin 6) : ℝ :=
  metricWeight k i * (((if i = j then growth x i else 0) + y i * witnessA i j) *
    growth y (invader k) - field y i * witnessA (invader k) j)

private def form (M : Fin 6 → Fin 6 → ℝ) (v : State) : ℝ :=
  ∑ i, ∑ j, M i j * v i * v j

private theorem secant_eq (k : Fin 4) (x y : State)
    (hx : growth x (invader k) ≠ 0) (hy : growth y (invader k) ≠ 0) :
    form (secant k x y) (x-y) =
      (∑ i, metricWeight k i * (x i-y i) * (reducedField k x i-reducedField k y i)) *
        (growth x (invader k) * growth y (invader k)) := by
  unfold form
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, secant]
  calc
    _ = metricWeight k i * (x i-y i) *
        ((((∑ j, (if i = j then growth x i else 0)*(x j-y j)) +
          y i * (∑ j, (witnessA i j : ℝ)*(x j-y j))) * growth y (invader k)) -
          field y i * (∑ j, (witnessA (invader k) j : ℝ)*(x j-y j))) := by
      simp only [Fin.sum_univ_succ]
      ring
    _ = _ := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← growth_sub]
      unfold reducedField field
      field_simp [hx,hy]
      ring

private theorem source_form (k : Fin 4) (v : State)
    (hv : ∀ i, cycleNode k i = 0 → v i = 0) :
    form (secant k (cycleNode k) (cycleNode k)) v =
      -(growth (cycleNode k) (invader k)) * dissipation (sourceWeights k) v := by
  fin_cases k
  all_goals
    first | have h1 := hv 1 rfl | have h1 := hv 2 rfl
    first | have h4 := hv 4 rfl | have h4 := hv 3 rfl
    norm_num [form, secant, metricWeight, sourceWeights,weights1346,weights12346,weights12356,
      cycleNode,invader,field,growth,witnessA,dissipation,Fin.sum_univ_succ,h1,h4]
    try rw [hv 3 rfl]
    ring

private theorem source_dissipation (k : Fin 4) (v : State)
    (hv : ∀ i, cycleNode k i = 0 → v i = 0) :
    (∑ i, (v i)^2)/2000 ≤ dissipation (sourceWeights k) v := by
  fin_cases k
  · exact vl_1346 v (hv 1 rfl) (hv 4 rfl)
  · exact vl_1346 v (hv 1 rfl) (hv 4 rfl)
  · exact vl_12346 v (hv 4 rfl)
  · exact vl_12356 v (hv 3 rfl)

private theorem form_perturbation (A B : Fin 6 → Fin 6 → ℝ) (v : State)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ i j, |A i j - B i j| ≤ δ) :
    form A v ≤ form B v + (6*δ) * (∑ i, (v i)^2) := by
  have bound (i j : Fin 6) : (A i j-B i j)*v i*v j ≤ δ/2*((v i)^2+(v j)^2) := by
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
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at sum_bound
  unfold form
  linarith

private theorem growth_cont (i : Fin 6) : Continuous (fun x : State => growth x i) := by
  fin_cases i <;> simp [growth] <;> fun_prop

private theorem secant_cont (k : Fin 4) (i j : Fin 6) :
    Continuous (fun p : State × State => secant k p.1 p.2 i j) := by
  unfold secant field
  have hi : Continuous (fun p : State × State => growth p.1 i) := (growth_cont i).comp continuous_fst
  have hj : Continuous (fun p : State × State => growth p.2 i) := (growth_cont i).comp continuous_snd
  have hg : Continuous (fun p : State × State => growth p.2 (invader k)) :=
    (growth_cont _).comp continuous_snd
  split <;> fun_prop

/-- Equal-invader states near a source contract in the resident metric at equal log density. -/
theorem reduced_contraction (k : Fin 4) :
    ∀ᶠ p : State × State in 𝓝 (cycleNode k,cycleNode k),
      (∀ i, cycleNode k i = 0 → p.1 i = p.2 i) →
        (∑ i, metricWeight k i * (p.1 i-p.2 i) *
          (reducedField k p.1 i-reducedField k p.2 i)) ≤ 0 := by
  let z := cycleNode k
  let e := growth z (invader k)
  have he : 0 < e := (cycle_invasion_sign k (invader k)).1.mpr rfl
  have hc : ∀ᶠ p : State × State in 𝓝 (z,z), ∀ i j,
      |secant k p.1 p.2 i j - secant k z z i j| ≤ e / 24000 := by
    simp only [Filter.eventually_all]
    intro i j
    have hlim : ContinuousAt (fun p : State × State => |secant k p.1 p.2 i j-secant k z z i j|) (z,z) :=
      ((secant_cont k i j).sub continuous_const).abs.continuousAt
    have hlt : |secant k z z i j - secant k z z i j| < e / 24000 := by
      rw [sub_self,abs_zero]; positivity
    apply (hlim.eventually (eventually_lt_nhds hlt)).mono
    exact fun _ h => h.le
  have hg1 := ((growth_cont (invader k)).comp continuous_fst).continuousAt (x := (z,z))
  have hg2 := ((growth_cont (invader k)).comp continuous_snd).continuousAt (x := (z,z))
  filter_upwards [hc,hg1.eventually (eventually_gt_nhds he),hg2.eventually (eventually_gt_nhds he)]
    with p hp h1 h2
  intro hv
  have hv' (i) (hi : cycleNode k i = 0) : (p.1-p.2) i = 0 := sub_eq_zero.mpr (hv i hi)
  have hb := form_perturbation _ _ (p.1-p.2) (e/24000) (by positivity) hp
  rw [secant_eq _ _ _ h1.ne' h2.ne',source_form _ _ hv'] at hb
  have hd := mul_le_mul_of_nonneg_left (source_dissipation _ _ hv') he.le
  apply nonpos_of_mul_nonpos_left (b := growth p.1 (invader k) * growth p.2 (invader k)) _ (mul_pos h1 h2)
  change _ ≤ -e * _ + _ at hb
  nlinarith [mul_nonneg he.le (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ((p.1-p.2) i)))]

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

private theorem clock_for_orbit (k : Fin 4) (x : ℝ → State)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hp : ∀ t, 0 < x t (invader k)) (hback : Tendsto x atBot (𝓝 (cycleNode k))) :
    ∃ q : ℝ ≃o ℝ, (∀ᶠ t in atBot, q t = Real.log (x t (invader k))) ∧
      ∀ᶠ s in atBot, ∀ i, HasDerivAt (fun u => x (q.symm u) i)
        (reducedField k (x (q.symm s)) i) s := by
  let L := fun t => Real.log (x t (invader k))
  have hd (t : ℝ) : HasDerivAt L (growth (x t) (invader k)) t := by
    have h := (hx t (invader k)).log (hp t).ne'
    simpa [L,field,mul_div_cancel_left₀ _ (hp t).ne'] using h
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : ∀ᶠ t in atBot, 0 < growth (x t) (invader k) :=
    (((growth_cont _).continuousAt.tendsto.comp hback).eventually
      (eventually_gt_nhds ((cycle_invasion_sign k (invader k)).1.mpr rfl)))
  obtain ⟨a,ha⟩ := eventually_atBot.mp hg
  have hm : StrictMonoOn L (Iic a) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [(hd t).deriv]
    exact ha t (interior_subset (s := Iic a) ht)
  have hn : cycleNode k (invader k) = 0 := by fin_cases k <;> norm_num [cycleNode,invader]
  have hx0 := tendsto_pi_nhds.mp hback (invader k)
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

private def branchEnergy (k : Fin 4) (x y : State) : ℝ :=
  ∑ i, (metricWeight k i/2)*(x i-y i)^2

private theorem metric_nonneg (k : Fin 4) (i : Fin 6) : 0 ≤ metricWeight k i := by
  fin_cases k <;> fin_cases i <;>
    norm_num [metricWeight,sourceWeights,weights1346,weights12346,weights12356,cycleNode]

private theorem metric_positive (k : Fin 4) (i : Fin 6) (h : cycleNode k i ≠ 0) :
    0 < metricWeight k i := by
  fin_cases k <;> fin_cases i <;> first
    | exact (h rfl).elim
    | norm_num [metricWeight,sourceWeights,weights1346,weights12346,weights12356,cycleNode]

set_option maxHeartbeats 800000 in
private theorem reduced_curves_meet (k : Fin 4) (x y : ℝ → State)
    (hx : ∀ᶠ t in atBot, ∀ i, HasDerivAt (fun s => x s i) (reducedField k (x t) i) t)
    (hy : ∀ᶠ t in atBot, ∀ i, HasDerivAt (fun s => y s i) (reducedField k (y t) i) t)
    (bx : Tendsto x atBot (𝓝 (cycleNode k))) (by' : Tendsto y atBot (𝓝 (cycleNode k)))
    (ha : ∀ᶠ t in atBot, ∀ i, cycleNode k i = 0 → x t i = y t i) :
    ∀ᶠ t in atBot, x t = y t := by
  let E := fun t => branchEnergy k (x t) (y t)
  let D := fun t => ∑ i, metricWeight k i * (x t i-y t i) *
    (reducedField k (x t) i-reducedField k (y t) i)
  have hpair : Tendsto (fun t => (x t,y t)) atBot (𝓝 (cycleNode k,cycleNode k)) :=
    bx.prodMk_nhds by'
  have deriv : ∀ᶠ t in atBot, HasDerivAt E (D t) t := by
    filter_upwards [hx,hy] with t h1 h2
    apply HasDerivAt.fun_sum
    intro i _
    convert (((h1 i).sub (h2 i)).pow 2).const_mul (metricWeight k i / 2) using 1 <;>
      simp only [Pi.sub_apply] <;> ring
  have signD : ∀ᶠ t in atBot, D t ≤ 0 := by
    filter_upwards [hpair.eventually (reduced_contraction k),ha] with t h hh using h hh
  obtain ⟨A,hA⟩ := eventually_atBot.mp (deriv.and signD)
  have mono : AntitoneOn E (Iic A) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
    (fun t ht => (hA t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hA t (interior_subset (s := Iic A) ht)).1.hasDerivWithinAt)
    (fun t ht => (hA t (interior_subset (s := Iic A) ht)).2)
  have hlim : Tendsto E atBot (𝓝 0) := by
    have hc : Continuous (fun p : State × State => branchEnergy k p.1 p.2) := by
      unfold branchEnergy
      fun_prop
    have he : branchEnergy k (cycleNode k) (cycleNode k) = 0 := by simp [branchEnergy]
    have H := (hc.tendsto (cycleNode k,cycleNode k)).comp hpair
    change Tendsto E atBot (𝓝 (branchEnergy k (cycleNode k) (cycleNode k))) at H
    rwa [he] at H
  filter_upwards [ha,eventually_le_atBot A] with t ht hA'
  have ht0 : E t ≤ 0 := ge_of_tendsto hlim ((eventually_le_atBot t).mono
    (fun u hu => mono (hu.trans hA') hA' hu))
  funext i
  by_cases hi : cycleNode k i = 0
  · exact ht i hi
  · have bound := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => metricWeight k j / 2 * (x t j-y t j)^2)
        (fun j _ => mul_nonneg (div_nonneg (metric_nonneg k j) (by norm_num)) (sq_nonneg _))
        (Finset.mem_univ i)
    change _ ≤ E t at bound
    have hzero := bound.trans ht0
    have hm := metric_positive k i hi
    by_contra hne
    exact (not_lt_of_ge hzero) (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

/-- Uniqueness of the outgoing branch as an orbit. Every point on either
trajectory occurs on the other. The time parameters may have different origins. -/
theorem outgoing_orbits_meet (k : Fin 4) (x y : ℝ → State)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (field (x t) i) t)
    (hy : ∀ t i, HasDerivAt (fun s => y s i) (field (y t) i) t)
    (bx : Tendsto x atBot (𝓝 (cycleNode k))) (by' : Tendsto y atBot (𝓝 (cycleNode k)))
    (px : ∀ t, 0 < x t (invader k)) (py : ∀ t, 0 < y t (invader k))
    (ax : ∀ t i, cycleNode k i = 0 → i ≠ invader k → x t i = 0)
    (ay : ∀ t i, cycleNode k i = 0 → i ≠ invader k → y t i = 0) :
    ∀ T, ∃ S, x T = y S := by
  obtain ⟨q,cq,dq⟩ := clock_for_orbit k x hx px bx
  obtain ⟨r,cr,dr⟩ := clock_for_orbit k y hy py by'
  have eqi : ∀ᶠ s in atBot, ∀ i, cycleNode k i = 0 → x (q.symm s) i = y (r.symm s) i := by
    filter_upwards [q.symm.tendsto_atBot.eventually cq,r.symm.tendsto_atBot.eventually cr] with s hq hr
    intro i hi
    by_cases hj : i = invader k
    · subst i
      rw [q.apply_symm_apply] at hq
      rw [r.apply_symm_apply] at hr
      exact Real.log_injOn_pos (px _) (py _) (hq.symm.trans hr)
    · rw [ax _ _ hi hj,ay _ _ hi hj]
  have em := reduced_curves_meet k (x ∘ q.symm) (y ∘ r.symm) dq dr
    (bx.comp q.symm.tendsto_atBot) (by'.comp r.symm.tendsto_atBot) eqi
  intro T
  obtain ⟨u,he,hu⟩ := (em.and (q.symm.tendsto_atBot.eventually (eventually_le_atBot T))).exists
  let X := fun t => x (q.symm u + t)
  let Y := fun t => y (r.symm u + t)
  have hX : ForwardSolution X := by
    intro t _ i
    simpa [X,Function.comp_def] using (hx (q.symm u+t) i).comp t ((hasDerivAt_id t).const_add _)
  have hY : ForwardSolution Y := by
    intro t _ i
    simpa [Y,Function.comp_def] using (hy (r.symm u+t) i).comp t ((hasDerivAt_id t).const_add _)
  have h0 : X 0 = Y 0 := by simpa [X,Y,Function.comp_def] using he
  refine ⟨r.symm u+(T-q.symm u),?_⟩
  simpa [X,Y] using forward_unique hX hY h0 (sub_nonneg.mpr hu)

end
end Maths.Counterexample

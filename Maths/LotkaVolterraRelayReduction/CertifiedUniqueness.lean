import Maths.LotkaVolterraRelayReduction.CertifiedConnection

/-! Positive branches at a certified source agree up to a change of time origin. -/
namespace Maths.LotkaVolterraRelayReduction.CertifiedFace.Branch
open Set Filter Topology Function
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Input ι} (B : Branch D) (ok : B.Valid)

private def metricWeight (i : ι) : ℝ := (B.source.diag i : ℝ) / B.source.point i
private def reducedField (x : ι → ℝ) (i : ι) := D.field x i / D.rate x B.invader
private def secant (x y : ι → ℝ) (i j : ι) :=
  metricWeight B i * (((if i = j then D.rate x i else 0) + y i * (D.A i j : ℝ)) *
    D.rate y B.invader - D.field y i * (D.A B.invader j : ℝ))
private def form (A : ι → ι → ℝ) (v : ι → ℝ) := ∑ i, ∑ j, A i j*v i*v j

include ok in
private theorem resident_pos (i : ι) (hi : i ≠ B.invader) : 0 < B.source.point i := by
  dsimp [Sink.point]; exact_mod_cast (ok.1.2.2.2.2.1 i hi).1
include ok in
private theorem node_zero : B.source.point B.invader = 0 := by simp [Sink.point,B.node_invader ok]
include ok in
private theorem expands : 0 < D.rate B.source.point B.invader := by
  change 0 < (D.r B.invader : ℝ) + ∑ j, (D.A B.invader j : ℝ)*(B.source.node j : ℝ)
  exact_mod_cast ok.2.2.2
private theorem growth_cont (D : Input ι) (i : ι) : Continuous (fun x => D.rate x i) := by
  change Continuous (fun x : ι → ℝ => (D.r i : ℝ) + ∑ j, (D.A i j : ℝ)*x j)
  fun_prop
private theorem growth_sub (x y : ι → ℝ) (i : ι) :
    D.rate x i - D.rate y i = ∑ j, (D.A i j : ℝ)*(x j-y j) := by
  simp [Input.rate,Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth,mul_sub,Finset.sum_sub_distrib]
private theorem secant_eq (x y : ι → ℝ)
    (hx : D.rate x B.invader ≠ 0) (hy : D.rate y B.invader ≠ 0) :
    form (secant B x y) (x-y) =
      (∑ i, metricWeight B i * (x i-y i) * (reducedField B x i-reducedField B y i)) *
        (D.rate x B.invader * D.rate y B.invader) := by
  unfold form
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, secant]
  calc
    _ = metricWeight B i * (x i-y i) *
        ((((∑ j, (if i = j then D.rate x i else 0)*(x j-y j)) +
          y i * (∑ j, (D.A i j : ℝ)*(x j-y j))) * D.rate y B.invader) -
          D.field y i * (∑ j, (D.A B.invader j : ℝ)*(x j-y j))) := by
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← growth_sub]
      unfold reducedField Input.field
      field_simp [hx,hy]
      ring

include ok in
private theorem source_form (v : ι → ℝ) (ha : v B.invader = 0) :
    form (secant B B.source.point B.source.point) v =
    D.rate B.source.point B.invader * ∑ i, ∑ j, (B.source.entry i j : ℝ)*v i*v j := by
  unfold form
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i = B.invader
  · subst i; simp [ha]
  by_cases hj : j = B.invader
  · subst j; simp [ha]
  have rz : D.rate B.source.point i = 0 := by
    change (D.r i : ℝ) + ∑ j, (D.A i j : ℝ)*(B.source.node j : ℝ) = 0
    exact_mod_cast (ok.1.2.2.2.2.1 i hi).2.2
  have term : (if i = j then D.rate B.source.point i else 0) = 0 := by split <;> simp [rz]
  simp only [secant,metricWeight,term,zero_add,Input.field,rz,mul_zero,zero_mul,sub_zero]
  have coeff : (B.source.entry i j : ℝ) = (B.source.diag i : ℝ)*(D.A i j : ℝ) := by
    simp [Sink.entry,sourceInput,hj]
  rw [coeff]
  have alg (a p u g v w : ℝ) (hp : p ≠ 0) :
      a/p*(p*u*g)*v*w = g*(a*u*v*w) := by field_simp <;> ring
  simp only [ite_self,zero_add]
  exact alg _ _ _ _ _ _ (resident_pos B ok i hi).ne'

private theorem form_perturbation (A B : ι → ι → ℝ) (v : ι → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ i j, |A i j - B i j| ≤ δ) :
    form A v ≤ form B v + ((Fintype.card ι : ℝ)*δ) * (∑ i, (v i)^2) := by
  have bound (i j : ι) : (A i j-B i j)*v i*v j ≤ δ/2*((v i)^2+(v j)^2) := by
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


private theorem secant_cont (i j : ι) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => secant B p.1 p.2 i j) := by
  unfold secant Input.field
  have h1 := (growth_cont D i).comp (continuous_fst (X:=ι → ℝ) (Y:=ι → ℝ))
  have h2 := (growth_cont D i).comp (continuous_snd (X:=ι → ℝ) (Y:=ι → ℝ))
  have h3 := (growth_cont D B.invader).comp (continuous_snd (X:=ι → ℝ) (Y:=ι → ℝ))
  split <;> fun_prop

include ok in
private theorem reduced_contraction :
    ∀ᶠ p : (ι → ℝ) × (ι → ℝ) in 𝓝 (B.source.point,B.source.point),
      (∀ i, B.source.point i = 0 → p.1 i = p.2 i) →
        (∑ i, metricWeight B i * (p.1 i-p.2 i) *
          (reducedField B p.1 i-reducedField B p.2 i)) ≤ 0 := by
  let z := B.source.point
  let e := D.rate z B.invader
  have he : 0 < e := expands B ok
  have hg : 0 < (B.source.gap : ℝ) := by exact_mod_cast ok.1.2.2.1
  let c : ℝ := Fintype.card ι
  have hn : 0 ≤ c := Nat.cast_nonneg _
  let δ := e*(B.source.gap : ℝ)/(c+1)
  have hd : 0 < δ := div_pos (mul_pos he hg) (by linarith)
  have eq : δ*(c+1) = e*(B.source.gap : ℝ) := div_mul_cancel₀ _ (by linarith)
  have hc : ∀ᶠ p : (ι → ℝ) × (ι → ℝ) in 𝓝 (z,z), ∀ i j,
      |secant B p.1 p.2 i j - secant B z z i j| ≤ δ := by
    simp only [Filter.eventually_all]
    intro i j
    have hlim := ((secant_cont B i j).sub (continuous_const (y:=secant B z z i j))).abs.continuousAt (x:=(z,z))
    exact (hlim.eventually (eventually_lt_nhds (by simpa using hd))).mono fun _ h => h.le
  have hg1 := ((growth_cont D B.invader).comp continuous_fst).continuousAt (x := (z,z))
  have hg2 := ((growth_cont D B.invader).comp continuous_snd).continuousAt (x := (z,z))
  filter_upwards [hc,hg1.eventually (eventually_gt_nhds he),hg2.eventually (eventually_gt_nhds he)]
    with p hp h1 h2
  intro hv
  have van : (p.1-p.2) B.invader = 0 := sub_eq_zero.mpr (hv _ (node_zero B ok))
  have hb := form_perturbation _ _ (p.1-p.2) δ hd.le hp
  rw [secant_eq B _ _ h1.ne' h2.ne',source_form B ok _ van] at hb
  have diss := mul_le_mul_of_nonneg_left (B.source.coercive ok.1 _ van) he.le
  apply nonpos_of_mul_nonpos_left (b:=D.rate p.1 B.invader * D.rate p.2 B.invader) _ (mul_pos h1 h2)
  let s := ∑ i, ((p.1-p.2) i)^2
  have sn : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have scale : c*δ ≤ e*(B.source.gap : ℝ) := by nlinarith
  have hscale := mul_le_mul_of_nonneg_right scale sn
  change _ ≤ e*_ + (c*δ)*s at hb
  change e*_ ≤ e * (- (B.source.gap : ℝ) * s) at diss
  linarith only [hb,diss,hscale]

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


include ok in
private theorem clock_for_orbit (x : ℝ → (ι → ℝ))
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (D.field (x t) i) t)
    (hp : ∀ t, 0 < x t B.invader) (hback : Tendsto x atBot (𝓝 (B.source.point))) :
    ∃ q : ℝ ≃o ℝ, (∀ᶠ t in atBot, q t = Real.log (x t B.invader)) ∧
      ∀ᶠ s in atBot, ∀ i, HasDerivAt (fun u => x (q.symm u) i)
        (reducedField B (x (q.symm s)) i) s := by
  let L := fun t => Real.log (x t B.invader)
  have hd (t : ℝ) : HasDerivAt L (D.rate (x t) B.invader) t := by
    have h := (hx t B.invader).log (hp t).ne'
    simpa [L,Input.field,mul_div_cancel_left₀ _ (hp t).ne'] using h
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hg : ∀ᶠ t in atBot, 0 < D.rate (x t) B.invader :=
    (((growth_cont D _).continuousAt.tendsto.comp hback).eventually
      (eventually_gt_nhds (expands B ok)))
  obtain ⟨a,ha⟩ := eventually_atBot.mp hg
  have hm : StrictMonoOn L (Iic a) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [(hd t).deriv]
    exact ha t (interior_subset (s := Iic a) ht)
  have hn : B.source.point B.invader = 0 := node_zero B ok
  have hx0 := tendsto_pi_nhds.mp hback B.invader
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

private def branchEnergy (x y : (ι → ℝ)) : ℝ :=
  ∑ i, (metricWeight B i/2)*(x i-y i)^2

include ok in
private theorem metric_nonneg (i : ι) : 0 ≤ metricWeight B i := by
  by_cases hi : i = B.invader
  · subst i; simp [metricWeight,B.diag_invader ok]
  · exact (div_pos (by exact_mod_cast (ok.1.2.2.2.2.1 i hi).2.1) (resident_pos B ok i hi)).le

include ok in
private theorem metric_positive (i : ι) (h : B.source.point i ≠ 0) :
    0 < metricWeight B i := by
  have hi : i ≠ B.invader := fun e => h (by rw [e]; exact node_zero B ok)
  exact div_pos (by exact_mod_cast (ok.1.2.2.2.2.1 i hi).2.1) (resident_pos B ok i hi)

set_option maxHeartbeats 800000 in
include ok in
private theorem reduced_curves_meet (x y : ℝ → (ι → ℝ))
    (hx : ∀ᶠ t in atBot, ∀ i, HasDerivAt (fun s => x s i) (reducedField B (x t) i) t)
    (hy : ∀ᶠ t in atBot, ∀ i, HasDerivAt (fun s => y s i) (reducedField B (y t) i) t)
    (bx : Tendsto x atBot (𝓝 (B.source.point))) (by' : Tendsto y atBot (𝓝 (B.source.point)))
    (ha : ∀ᶠ t in atBot, ∀ i, B.source.point i = 0 → x t i = y t i) :
    ∀ᶠ t in atBot, x t = y t := by
  let E := fun t => branchEnergy B (x t) (y t)
  let D := fun t => ∑ i, metricWeight B i * (x t i-y t i) *
    (reducedField B (x t) i-reducedField B (y t) i)
  have hpair : Tendsto (fun t => (x t,y t)) atBot (𝓝 (B.source.point,B.source.point)) :=
    bx.prodMk_nhds by'
  have deriv : ∀ᶠ t in atBot, HasDerivAt E (D t) t := by
    filter_upwards [hx,hy] with t h1 h2
    apply HasDerivAt.fun_sum
    intro i _
    convert (((h1 i).sub (h2 i)).pow 2).const_mul (metricWeight B i / 2) using 1 <;>
      simp only [Pi.sub_apply] <;> ring
  have signD : ∀ᶠ t in atBot, D t ≤ 0 := by
    filter_upwards [hpair.eventually (reduced_contraction B ok),ha] with t h hh using h hh
  obtain ⟨A,hA⟩ := eventually_atBot.mp (deriv.and signD)
  have mono : AntitoneOn E (Iic A) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
    (fun t ht => (hA t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hA t (interior_subset (s := Iic A) ht)).1.hasDerivWithinAt)
    (fun t ht => (hA t (interior_subset (s := Iic A) ht)).2)
  have hlim : Tendsto E atBot (𝓝 0) := by
    have hc : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => branchEnergy B p.1 p.2) := by
      unfold branchEnergy
      fun_prop
    have he : branchEnergy B (B.source.point) (B.source.point) = 0 := by simp [branchEnergy]
    have H := (hc.tendsto (B.source.point,B.source.point)).comp hpair
    change Tendsto E atBot (𝓝 (branchEnergy B (B.source.point) (B.source.point))) at H
    rwa [he] at H
  filter_upwards [ha,eventually_le_atBot A] with t ht hA'
  have ht0 : E t ≤ 0 := ge_of_tendsto hlim ((eventually_le_atBot t).mono
    (fun u hu => mono (hu.trans hA') hA' hu))
  funext i
  by_cases hi : B.source.point i = 0
  · exact ht i hi
  · have bound := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => metricWeight B j / 2 * (x t j-y t j)^2)
        (fun j _ => mul_nonneg (div_nonneg (metric_nonneg B ok j) (by norm_num)) (sq_nonneg _))
        (Finset.mem_univ i)
    change _ ≤ E t at bound
    have hzero := bound.trans ht0
    have hm := metric_positive B ok i hi
    by_contra hne
    exact (not_lt_of_ge hzero) (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

include ok in
/-- Uniqueness of the outgoing branch as an orbit. Every point on either
trajectory occurs on the other. The time parameters may have different origins. -/
theorem outgoing_orbits_meet (x y : ℝ → (ι → ℝ))
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (D.field (x t) i) t)
    (hy : ∀ t i, HasDerivAt (fun s => y s i) (D.field (y t) i) t)
    (bx : Tendsto x atBot (𝓝 (B.source.point))) (by' : Tendsto y atBot (𝓝 (B.source.point)))
    (px : ∀ t, 0 < x t B.invader) (py : ∀ t, 0 < y t B.invader)
    (ax : ∀ t i, B.source.point i = 0 → i ≠ B.invader → x t i = 0)
    (ay : ∀ t i, B.source.point i = 0 → i ≠ B.invader → y t i = 0) :
    ∀ T, ∃ S, x T = y S := by
  obtain ⟨q,cq,dq⟩ := clock_for_orbit B ok x hx px bx
  obtain ⟨r,cr,dr⟩ := clock_for_orbit B ok y hy py by'
  have eqi : ∀ᶠ s in atBot, ∀ i, B.source.point i = 0 → x (q.symm s) i = y (r.symm s) i := by
    filter_upwards [q.symm.tendsto_atBot.eventually cq,r.symm.tendsto_atBot.eventually cr] with s hq hr
    intro i hi
    by_cases hj : i = B.invader
    · subst i
      rw [q.apply_symm_apply] at hq
      rw [r.apply_symm_apply] at hr
      exact Real.log_injOn_pos (px _) (py _) (hq.symm.trans hr)
    · rw [ax _ _ hi hj,ay _ _ hi hj]
  have em := reduced_curves_meet B ok (x ∘ q.symm) (y ∘ r.symm) dq dr
    (bx.comp q.symm.tendsto_atBot) (by'.comp r.symm.tendsto_atBot) eqi
  intro T
  obtain ⟨u,he,hu⟩ := (em.and (q.symm.tendsto_atBot.eventually (eventually_le_atBot T))).exists
  let X := fun t => x (q.symm u + t)
  let Y := fun t => y (r.symm u + t)
  have hX : RelayChain.BoxFlow.ForwardSolution D.field X := by
    intro t _
    apply hasDerivAt_pi.mpr
    intro i
    simpa [X,Function.comp_def] using (hx (q.symm u+t) i).comp t ((hasDerivAt_id t).const_add _)
  have hY : RelayChain.BoxFlow.ForwardSolution D.field Y := by
    intro t _
    apply hasDerivAt_pi.mpr
    intro i
    simpa [Y,Function.comp_def] using (hy (r.symm u+t) i).comp t ((hasDerivAt_id t).const_add _)
  have h0 : X 0 = Y 0 := by simpa [X,Y,Function.comp_def] using he
  refine ⟨r.symm u+(T-q.symm u),?_⟩
  simpa [X,Y] using RelayChain.BoxFlow.forward_unique D.field (by apply contDiff_pi.mpr; intro i; unfold Input.field Input.rate Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth; fun_prop) hX hY h0 (sub_nonneg.mpr hu)

end
end Maths.LotkaVolterraRelayReduction.CertifiedFace.Branch

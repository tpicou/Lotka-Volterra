import Maths.LotkaVolterraRelayReduction.CertifiedBasin

/-! A strict finite-time return on a neighborhood of a certified attracting cycle.
The edge integral estimate follows the characteristic-attraction proof at the pinned revision. -/
namespace CycleHosts
open Set Filter Topology Function MeasureTheory
open Maths.LotkaVolterraRelayReduction
noncomputable section
variable {X : Type*} [MetricSpace X]

private theorem budget (rate : X → ℝ) (rateCont : Continuous rate) (path : ℝ → X)
    (hpath : Continuous path) {p q : X} (leftLimit : Tendsto path atBot (𝓝 p))
    (rightLimit : Tendsto path atTop (𝓝 q)) {eps : ℝ}
    (leftBound : rate p < -eps) (rightBound : rate q < -eps) :
    ∃ B : ℝ, ∀ a b : ℝ, a ≤ b → (∫ s in a..b, rate (path s)) ≤ B - eps*(b-a) := by
  let g := fun t => rate (path t)
  have hg : Continuous g := rateCont.comp hpath
  have hb := rateCont.continuousAt.tendsto.comp leftLimit
  have ht := rateCont.continuousAt.tendsto.comp rightLimit
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp ((tendsto_order.mp hb).2 (-eps)
    (by linarith [leftBound]))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (-eps)
    (by linarith [rightBound]))
  let excess := fun t => max (0 : ℝ) (g t + eps)
  have hc : Continuous excess := continuous_const.max (hg.add continuous_const)
  have hcut : (Icc lo hi).indicator excess = excess := by
    funext t
    by_cases h : t ∈ Icc lo hi
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      apply Eq.symm
      change max 0 (g t + eps) = 0
      apply max_eq_left
      by_cases hl : lo ≤ t
      · have h' : hi ≤ t := le_of_not_ge (fun hh => h ⟨hl, hh⟩)
        have hn : g t < -eps := hhi t h'
        linarith
      · have hn : g t < -eps := hlo t (le_of_not_ge hl)
        linarith
  have he : Integrable excess volume := by
    rw [← hcut]
    exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨∫ t, excess t, ?_⟩
  intro a b hab
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hg.add (show Continuous (fun _ : ℝ => eps) from continuous_const)).intervalIntegrable a b)
    (hc.intervalIntegrable a b) (fun t _ => le_max_right (0 : ℝ) (g t + eps))
  change (∫ t in a..b, g t + eps) ≤ (∫ t in a..b, excess t) at h1
  rw [intervalIntegral.integral_add (hg.intervalIntegrable a b)
    (intervalIntegrable_const (c := eps) (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (∫ t in a..b, excess t) ≤ ∫ t, excess t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral he (Eventually.of_forall (fun t => le_max_left _ _))
  change (∫ t in a..b, g t) ≤ _
  linarith


private theorem common_window {κ : Type*} [Fintype κ] [Nonempty κ]
    (F : ℝ → X → X) (cF : Continuous (uncurry F)) (G : X → ℝ) (cG : Continuous G)
    (node : κ → X) (next : κ → κ) (negative : ∀ k, G (node k) < 0)
    (edge : κ → ℝ → X) (continuousEdge : ∀ k, Continuous (edge k))
    (source : ∀ k, Tendsto (edge k) atBot (𝓝 (node k)))
    (target : ∀ k, Tendsto (edge k) atTop (𝓝 (node (next k))))
    (translate : ∀ k a t, 0 ≤ t → F t (edge k a) = edge k (t+a)) :
    ∃ T > (0 : ℝ), ∀ z ∈ closure (⋃ k, range (edge k)),
      (∫ t in (0:ℝ)..T, G (F t z)) ≤ -1 := by
  classical
  let C := closure (⋃ k, range (edge k))
  let e := Finset.univ.inf' Finset.univ_nonempty (fun k => -G (node k)/2)
  have ep : 0 < e := (Finset.lt_inf'_iff _).mpr fun k _ => by linarith [negative k]
  have gap (k : κ) : G (node k) < -e := by
    have upper := Finset.inf'_le (fun k => -G (node k)/2) (Finset.mem_univ k)
    dsimp [e]; linarith [negative k,show G (node k) < 0 from negative k]
  choose B hB using fun k => budget G cG (edge k) (continuousEdge k) (source k) (target k) (gap k) (gap (next k))
  let b := Finset.univ.sup' Finset.univ_nonempty B
  let T := (max b 0 + 1)/e
  have ht : 0 < T := div_pos (by linarith [le_max_right b 0]) ep
  let W := fun z => ∫ s in (0:ℝ)..T, G (F s z)
  have cw : Continuous W := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z s => G (F s z)) (μ := volume) (cG.comp (cF.comp continuous_swap)) 0 T
  have hw : C ⊆ W ⁻¹' Iic (-1:ℝ) := by
    apply closure_minimal _ (isClosed_Iic.preimage cw)
    intro x hx
    obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hx
    change (∫ s in (0:ℝ)..T, G (F s (edge k a))) ≤ -1
    have eq : (∫ s in (0:ℝ)..T, G (F s (edge k a))) = ∫ s in (0:ℝ)..T, G (edge k (s+a)) := by
      apply intervalIntegral.integral_congr
      intro t mem
      rw [uIcc_of_le ht.le] at mem
      exact congrArg G (translate k a t mem.1)
    rw [eq,intervalIntegral.integral_comp_add_right (f := fun s => G (edge k s)) a,zero_add]
    have est := hB k a (T+a) (by linarith)
    have enoughTime : e*T = max b 0+1 := by dsimp [T]; field_simp
    have leB : B k ≤ b := Finset.le_sup' B (Finset.mem_univ k)
    linarith [le_max_left b 0]
  exact ⟨T,ht,fun _ hz => hw hz⟩

private theorem integral_add (F : ℝ → X → X) (cF : Continuous (uncurry F))
    (add : ∀ a ≥ 0, ∀ b ≥ 0, ∀ x, F a (F b x) = F (b+a) x)
    (G : X → ℝ) (cG : Continuous G) (z : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..(s+t), G (F u z)) =
      (∫ u in (0:ℝ)..s, G (F u z)) + ∫ u in (0:ℝ)..t, G (F u (F s z)) := by
  let g := fun u => G (F u z)
  have cg : Continuous g := cG.comp (cF.comp (continuous_id.prodMk continuous_const))
  change (∫ u in (0:ℝ)..(s+t), g u) = (∫ u in (0:ℝ)..s, g u) + _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 s)
    (cg.intervalIntegrable s (s+t))]
  congr 1
  calc
    (∫ u in s..(s+t), g u) = ∫ u in (0:ℝ)..t, g (u+s) := by
      simp [intervalIntegral.integral_comp_add_right,add_comm t s]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht] at hu
      dsimp [g]
      rw [add u hu.1 s hs,add_comm u s]


/-- Uniform attraction supplies one return time for the whole compact
neighborhood. Stability keeps each intermediate integration window in the
region of strict negativity. -/
theorem strict_return [CompactSpace X] {κ : Type*} [Fintype κ] [Nonempty κ]
    (F : ℝ → X → X) (cF : Continuous (uncurry F))
    (add : ∀ a ≥ 0, ∀ b ≥ 0, ∀ x, F a (F b x) = F (b+a) x)
    (G : X → ℝ) (cG : Continuous G)
    (node : κ → X) (next : κ → κ) (negative : ∀ k, G (node k) < 0)
    (edge : κ → ℝ → X) (cont : ∀ k, Continuous (edge k))
    (src : ∀ k, Tendsto (edge k) atBot (𝓝 (node k)))
    (dst : ∀ k, Tendsto (edge k) atTop (𝓝 (node (next k))))
    (law : ∀ k a t, 0 ≤ t → F t (edge k a) = edge k (t+a))
    (stable : CharacteristicAttraction.CycleStable (fun x t => F t x) (closure (⋃ k,range (edge k))))
    (O : Set X) (oO : IsOpen O) (cover : closure (⋃ k,range (edge k)) ⊆ O) :
    ∃ (N : Set X) (L : ℝ), IsCompact N ∧ 0 < L ∧ closure (⋃ k,range (edge k)) ⊆ interior N ∧
      N ⊆ O ∧ ∀ z ∈ N, F L z ∈ interior N ∧ (∫ t in (0:ℝ)..L, G (F t z)) < -(1/4:ℝ) := by
  obtain ⟨T,hT,win⟩ := common_window F cF G cG node next negative edge cont src dst law
  let W := fun z => ∫ t in (0:ℝ)..T, G (F t z)
  have cw : Continuous W := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => G (F t z)) (μ := volume) (cG.comp (cF.comp continuous_swap)) 0 T
  obtain ⟨V,oV,cv,stay⟩ := stable.2 {z | W z < -(1/2:ℝ)} (isOpen_lt cw continuous_const)
    (fun z hz => (win z hz).trans_lt (by norm_num))
  obtain ⟨B,oB,cb,attr⟩ := stable.1
  obtain ⟨N,cN,inc,sub⟩ := exists_compact_between isClosed_closure.isCompact
    ((oV.inter oB).inter oO) (subset_inter (subset_inter cv cb) cover)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (attr (interior N) isOpen_interior inc)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (a/T))
  have hn' : 0 < (n:ℝ) := (le_max_left ..).trans_lt hn
  have hit : a ≤ (n:ℝ)*T := ((div_lt_iff₀ hT).mp ((le_max_right ..).trans_lt hn)).le
  refine ⟨N,n*T,cN,mul_pos hn' hT,inc,fun _ hz => (sub hz).2,?_⟩
  intro z hz
  refine ⟨ha _ hit z (sub hz).1.2,?_⟩
  have sum (m : ℕ) : (∫ t in (0:ℝ)..(m*T), G (F t z)) ≤ -(m:ℝ)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step := stay z (sub hz).1.1 (m*T) (by positivity)
      change (∫ t in (0:ℝ)..T, G (F t (F (m*T) z))) < -(1/2:ℝ) at step
      rw [Nat.cast_succ,add_mul,one_mul,integral_add F cF add G cG z (s := (m:ℝ)*T) (by positivity) hT.le]
      linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by exact Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hn'))
  linarith [sum n]

end
end CycleHosts

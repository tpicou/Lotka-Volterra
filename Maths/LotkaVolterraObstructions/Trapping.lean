import Maths.LotkaVolterraObstructions.Obstructions
import Maths.LotkaVolterraObstructions.Transverse
import Maths.LotkaVolterraObstructions.RegionBox

/-! A negative transverse average on the zero set of the boundary monomial
produces a strictly positive orbit visiting arbitrarily small populations. -/
namespace RelayChain.Trapping
open Family Obstructions Transverse Set Filter Topology MeasureTheory
noncomputable section

private abbrev P {m : ℕ} (z : Orthant m) := transverseProduct z.val

private theorem pnonneg {m : ℕ} (z : Orthant m) : 0 ≤ P z := by
  unfold P transverseProduct
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (z.2 _) _) (pow_nonneg (z.2 _) _))
    (pow_nonneg (z.2 _) _)) (pow_nonneg (z.2 _) _)

private theorem evolution {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : Orthant m) :
    P (flow s u) = P u * Real.exp (∫ t in (0:ℝ)..s, transverseRate (flow t u).val) := by
  have cc : Continuous (fun t => (flow t u).val) :=
    continuous_subtype_val.comp (continuous_flow.comp (continuous_id.prodMk continuous_const))
  simpa [P] using product_evolution hs _ cc (fun t ht => hasDerivAt_pi.mp (flow_deriv u ht.1))

private theorem window_contraction {m : ℕ} {K : Set (Orthant m)}
    (hK : IsCompact K) {z₀ : Orthant m} (zK : z₀ ∈ K) (zero : P z₀ = 0) {T : ℝ} (hT : 0 < T)
    (window : ∀ z ∈ K, P z = 0 → (∫ t in (0:ℝ)..T, transverseRate (flow t z).val) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ z ∈ K, P z < δ → P (flow T z) ≤ q * P z := by
  let W := fun z : Orthant m => ∫ t in (0:ℝ)..T, transverseRate (flow t z).val
  have cP : Continuous (@P m) := continuous_transverseProduct.comp continuous_subtype_val
  have cW : Continuous W := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : Orthant m) t => transverseRate (flow t z).val) (μ := volume)
    (continuous_transverseRate.comp (continuous_subtype_val.comp (continuous_flow.comp continuous_swap))) 0 T
  let Z := K ∩ {z | P z = 0}
  have compactZ : IsCompact Z := hK.inter_right (isClosed_eq cP continuous_const)
  obtain ⟨w,hw,hmax⟩ := compactZ.exists_isMaxOn ⟨z₀,zK,zero⟩ cW.continuousOn
  have neg : W w < 0 := window w hw.1 hw.2
  let q := Real.exp (W w / 2)
  have qpos : 0 < q := Real.exp_pos _
  have qlt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have badpos (z : Orthant m) (hz : z ∈ K) (h : W w/2 ≤ W z) : 0 < P z := by
    apply lt_of_le_of_ne (pnonneg z)
    intro eq
    have ord : W z ≤ W w := hmax (show z ∈ Z from ⟨hz,eq.symm⟩)
    linarith
  let B := K ∩ {z | W w/2 ≤ W z}
  have compactB : IsCompact B := hK.inter_right (isClosed_le continuous_const cW)
  have safe : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, P z < δ → W z ≤ W w/2 := by
    by_cases hb : B.Nonempty
    · obtain ⟨b,hb,hmin⟩ := compactB.exists_isMinOn hb cP.continuousOn
      refine ⟨P b,badpos b hb.1 hb.2,?_⟩
      intro z hz small
      by_contra! high
      exact small.not_ge (hmin (show z ∈ B from ⟨hz,high.le⟩))
    · refine ⟨1,one_pos,?_⟩
      intro z hz _
      by_contra! high
      exact hb ⟨z,hz,high.le⟩
  obtain ⟨δ,hδ,hsafe⟩ := safe
  refine ⟨δ,hδ,q,qpos,qlt,?_⟩
  intro z hz hp
  rw [evolution hT.le, mul_comm (P z)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsafe z hz hp)) (pnonneg z)

private theorem geometric_bound {m : ℕ} {K : Set (Orthant m)}
    (invariant : ∀ z ∈ K, ∀ t ≥ 0, flow t z ∈ K) {T δ q : ℝ} (hT : 0 < T)
    (qpos : 0 < q) (qlt : q < 1) (step : ∀ z ∈ K, P z < δ → P (flow T z) ≤ q * P z)
    {z : Orthant m} (hz : z ∈ K) (small : P z < δ) (n : ℕ) :
    P (flow ((n:ℝ)*T) z) ≤ q^n * P z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 ≤ (n:ℝ)*T := mul_nonneg (Nat.cast_nonneg _) hT.le
    have hpow : q^n ≤ 1 := pow_le_one₀ qpos.le qlt.le
    have hsmall := ih.trans_lt (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hpow (pnonneg z)) small)
    rw [Nat.cast_succ, add_mul,one_mul,flow_add ht hT.le,pow_succ]
    calc
      P (flow T (flow (↑n*T) z)) ≤ q * P (flow (↑n*T) z) := step _ (invariant _ hz _ ht) hsmall
      _ ≤ q*(q^n * P z) := mul_le_mul_of_nonneg_left ih qpos.le
      _ = _ := by ring

private def floorProduct (d : ℝ) := d^200 * d^17 * d^88 * d^2620

private theorem floorProduct_pos {d : ℝ} (hd : 0 < d) : 0 < floorProduct d := by unfold floorProduct; positivity

private theorem floorProduct_le {m : ℕ} (z : Orthant m) {d : ℝ} (hd : 0 < d) (low : ∀ i, d ≤ z.val i) :
    floorProduct d ≤ P z := by
  dsimp only [P,transverseProduct,floorProduct]
  have powBound (i : Species m) (k : ℕ) : d^k ≤ ((z).val i)^k :=
    pow_le_pow_left₀ hd.le (low i) k
  have prod {a b c e : ℝ} (ab : a ≤ b) (ce : c ≤ e) (ha : 0 ≤ a) (hc : 0 ≤ c) :
      a*c ≤ b*e := mul_le_mul_of_nonneg ab ce ha (hc.trans ce)
  exact prod (prod
    (prod (powBound (.inl 3) 200) (powBound (.inl 1) 17)
      (pow_nonneg hd.le _) (pow_nonneg hd.le _)) (powBound (.inl 4) 88)
      (mul_nonneg (pow_nonneg hd.le _) (pow_nonneg hd.le _)) (pow_nonneg hd.le _))
    (powBound (.inl 2) 2620) (mul_nonneg (mul_nonneg (pow_nonneg hd.le _) (pow_nonneg hd.le _))
      (pow_nonneg hd.le _)) (pow_nonneg hd.le _)

theorem small_population_of_window {m : ℕ} {K : Set (Orthant m)}
    (hK : IsCompact K) (invariant : ∀ z ∈ K, ∀ t ≥ 0, flow t z ∈ K)
    {z₀ : Orthant m} (approach : z₀ ∈ closure {z : Orthant m | z ∈ K ∧ ∀ i, 0 < z.val i})
    (zero : transverseProduct z₀.val = 0) {T : ℝ} (hT : 0 < T)
    (window : ∀ z ∈ K, transverseProduct z.val = 0 →
      (∫ t in (0:ℝ)..T, transverseRate (flow t z).val) < 0) :
    SmallPopulationOrbit m := by
  have zK : z₀ ∈ K := (closure_minimal (fun z hz => hz.1) hK.isClosed) approach
  obtain ⟨δ,hδ,q,qpos,qlt,hstep⟩ := window_contraction hK zK zero hT window
  have cP : Continuous (@P m) := continuous_transverseProduct.comp continuous_subtype_val
  obtain ⟨z,hzsmall,hKz,hpos⟩ := (mem_closure_iff.mp approach)
    {z | P z < δ} (isOpen_lt cP continuous_const) (by simpa [P,zero] using hδ)
  let time := fun n : ℕ => (n:ℝ)*T
  have iter := geometric_bound invariant hT qpos qlt hstep hKz hzsmall
  have tends : Tendsto (fun n => P (flow (time n) z)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => pnonneg _) iter
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qpos.le qlt).mul_const (P z)
  have unbounded : Tendsto time atTop atTop := (tendsto_mul_const_atTop_of_pos hT).2 tendsto_natCast_atTop_atTop
  refine ⟨z,hpos,?_⟩
  intro d hd L
  obtain ⟨n,ht,hp⟩ := ((unbounded.eventually_ge_atTop L).and ((tendsto_order.mp tends).2 _ (floorProduct_pos hd))).exists
  refine ⟨time n,ht,?_⟩
  by_contra! low
  exact hp.not_ge (floorProduct_le _ hd low)


/-- The smallest population among all core species and relays. -/
def leastPopulation {m : ℕ} (x : State m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

private theorem between_samples {m : ℕ} {K : Set (Orthant m)}
    (compact : IsCompact K) (inv : ∀ z ∈ K, ∀ t ≥ 0, flow t z ∈ K) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ s ∈ Icc 0 T, P (flow s z) ≤ C * P z := by
  let Q := fun z : Orthant m => transverseRate z.val
  have cQ : Continuous Q := continuous_transverseRate.comp continuous_subtype_val
  obtain ⟨M,hM⟩ := (compact.image cQ).bddAbove
  let B := max 0 M
  refine ⟨Real.exp (T*B),Real.exp_pos _,?_⟩
  intro z hz s hs
  let g := fun t => Q (flow t z)
  have cg : Continuous g := cQ.comp (continuous_flow.comp (continuous_id.prodMk continuous_const))
  have hb (t : ℝ) (ht : t ∈ Icc 0 s) : g t ≤ B :=
    (hM (mem_image_of_mem Q (inv z hz t ht.1))).trans (le_max_right _ _)
  have h := intervalIntegral.integral_mono_on (μ:=volume) hs.1 (cg.intervalIntegrable 0 s)
    (intervalIntegrable_const (c:=B)) hb
  change (∫ t in (0:ℝ)..s, g t) ≤ ∫ _ in (0:ℝ)..s, B at h
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [evolution hs.1, mul_comm (P z)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (h.trans (mul_le_mul_of_nonneg_right hs.2 (le_max_left _ _)))) (pnonneg z)

private theorem least_tends_of_product {m : ℕ} {u : ℝ → Orthant m}
    (lim : Tendsto (fun t => P (u t)) atTop (𝓝 0)) :
    Tendsto (fun t => leastPopulation (u t).val) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    exact .of_forall (fun t => hd.trans_le (Finset.le_inf' _ _ (fun i _ => (u t).2 i)))
  · intro d hd
    filter_upwards [(tendsto_order.mp lim).2 _ (floorProduct_pos hd)] with t ht
    by_contra! hn
    exact ht.not_ge (floorProduct_le _ hd (fun i => hn.trans (Finset.inf'_le _ (Finset.mem_univ i))))

/-- A common strictly negative transverse window on a protected compact region
gives an open orthant neighborhood containing positive states. At all real
forward times approaching infinity, the least population tends to zero. -/
theorem open_basin_of_window {m : ℕ} {K : Set (Orthant m)}
    (hK : IsCompact K) (invariant : ∀ z ∈ K, ∀ t ≥ 0, flow t z ∈ K)
    {z₀ : Orthant m} (hi : z₀ ∈ interior K) (zero : transverseProduct z₀.val = 0)
    {T : ℝ} (hT : 0 < T)
    (window : ∀ z ∈ K, transverseProduct z.val = 0 →
      (∫ t in (0:ℝ)..T, transverseRate (flow t z).val) < 0) :
    ∃ U : Set (Orthant m), IsOpen U ∧ z₀ ∈ U ∧ (∃ z ∈ U, ∀ i, 0 < z.val i) ∧
      ∀ z ∈ U, Tendsto (fun t => leastPopulation (flow t z).val) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,q,hq,hq1,step⟩ := window_contraction hK (interior_subset hi) zero hT window
  let U := interior K ∩ {z | P z < δ}
  have cP : Continuous (@P m) := continuous_transverseProduct.comp continuous_subtype_val
  have openU : IsOpen U := isOpen_interior.inter (isOpen_lt cP continuous_const)
  have source : z₀ ∈ U := ⟨hi,by simpa [P,zero] using hδ⟩
  obtain ⟨y,hy,_,pos⟩ := (mem_closure_iff.mp (Barriers.positive_approach hi)) U openU source
  refine ⟨U,openU,source,⟨y,hy,pos⟩,?_⟩
  intro z hz
  have zK := interior_subset (s:=K) hz.1
  obtain ⟨C,hC,hbound⟩ := between_samples hK invariant T
  let n := fun t : ℝ => ⌊t/T⌋₊
  have nlim : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_div_const_atTop_of_pos hT).2 tendsto_id)
  apply least_tends_of_product
  have bound (t : ℝ) (ht : 0 ≤ t) : P (flow t z) ≤ C*(q^(n t)*P z) := by
    let a := (n t : ℝ)*T
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hT.le
    have hat : a ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
    have hta : t ≤ a+T := by
      have h := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
      simpa [a,n,add_mul] using h.le
    have shifted := flow_add ha (sub_nonneg.mpr hat) z
    rw [add_sub_cancel] at shifted
    rw [shifted]
    apply (hbound _ (invariant _ zK a ha) _ ⟨sub_nonneg.mpr hat,by linarith⟩).trans
    exact mul_le_mul_of_nonneg_left (geometric_bound invariant hT hq hq1 step zK hz.2 (n t)) hC.le
  apply squeeze_zero' (.of_forall (fun _ => pnonneg _)) ((eventually_ge_atTop (0:ℝ)).mono bound)
  simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).comp nlim).mul_const (P z)).const_mul C

end
end RelayChain.Trapping

#print axioms RelayChain.Trapping.small_population_of_window
#print axioms RelayChain.Trapping.open_basin_of_window

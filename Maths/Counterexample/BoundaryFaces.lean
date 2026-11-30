import Maths.Counterexample.Exit
import Maths.Counterexample.Trajectories
import Maths.Counterexample.GlobalFlow

/-! Local Lyapunov functions for the four terminal equilibria, each on
the facet obtained by deleting its unique invader. The functions are
quadratic in the residents and linear in the absent populations. -/

namespace Maths.Counterexample

open Set Filter Topology

noncomputable section

def residentOffset (k : Fin 4) (x : State) (i : Fin 6) : ℝ :=
  if cycleNode k i = 0 then 0 else x i - cycleNode k i

def sinkCoefficient (k : Fin 4) (i : Fin 6) : ℝ :=
  sourceWeights k i / cycleNode k i

def sinkEnergy (k : Fin 4) (x : State) : ℝ :=
  ∑ i, if cycleNode k i = 0 then x i
    else (sinkCoefficient k i / 2) * (x i - cycleNode k i)^2

def sinkDrift (k : Fin 4) (x : State) : ℝ :=
  ∑ i, if cycleNode k i = 0 then field x i
    else sinkCoefficient k i * (x i - cycleNode k i) * field x i

private def correctedRate (k : Fin 4) (x : State) (j : Fin 6) : ℝ :=
  growth x j + ∑ i, sourceWeights k i * residentOffset k x i * witnessA i j

private def absentPart (k : Fin 4) (x : State) (i : Fin 6) : ℝ :=
  if cycleNode k i = 0 then x i else 0

private theorem sink_decomposition (k : Fin 4) (x : State) :
    sinkDrift k x = -dissipation (sourceWeights k) (residentOffset k x) +
      ∑ i, ((sinkCoefficient k i * growth x i) * (residentOffset k x i)^2 +
        absentPart k x i * correctedRate k x i) := by
  fin_cases k <;>
    norm_num [sinkDrift, sinkCoefficient, absentPart, correctedRate, residentOffset,
      sourceWeights, weights1346, weights12346, weights12356, cycleNode, growth, field,
      witnessA, Fin.sum_univ_succ, dissipation] <;> ring

private theorem resident_dissipation (k : Fin 4) (x : State) :
    (∑ i, (residentOffset k x i)^2) / 2000 ≤
      dissipation (sourceWeights k) (residentOffset k x) := by
  fin_cases k
  · apply vl_1346 <;> norm_num [residentOffset, cycleNode]
  · apply vl_1346 <;> norm_num [residentOffset, cycleNode]
  · apply vl_12346
    norm_num [residentOffset, cycleNode]
  · apply vl_12356
    norm_num [residentOffset, cycleNode]

private theorem sink_local_coefficients (k : Fin 4) :
    ∀ᶠ x in 𝓝 (cycleNode k), ∀ i,
      sinkCoefficient k i * growth x i < 1/4000 ∧
        (cycleNode k i = 0 → i ≠ invader k → correctedRate k x i < -1) := by
  have hc (i : Fin 6) : Continuous (fun x : State => growth x i) := by
    fin_cases i <;> simp [growth] <;> fun_prop
  have hcorr (j : Fin 6) : Continuous (fun x => correctedRate k x j) := by
    unfold correctedRate
    apply (hc j).add
    apply continuous_finsetSum
    intro i _
    unfold residentOffset
    split <;> fun_prop
  rw [Filter.eventually_all]
  intro i
  apply Filter.Eventually.and
  · have hval : sinkCoefficient k i * growth (cycleNode k) i < 1/4000 := by
      rw [cycle_invasion_rates]
      fin_cases k <;> fin_cases i <;>
        norm_num [cycleRates, sinkCoefficient, sourceWeights, weights1346, weights12346,
          weights12356, cycleNode]
    exact ((continuous_const.mul (hc i)).continuousAt (x := cycleNode k)).eventually
      (eventually_lt_nhds hval)
  · by_cases h : cycleNode k i = 0 ∧ i ≠ invader k
    · have hlt : correctedRate k (cycleNode k) i < -1 := by
        simp only [correctedRate, residentOffset, sub_self, ite_self, mul_zero,
          zero_mul, Finset.sum_const_zero, add_zero, cycle_invasion_rates]
        have hneg : ∀ (a : Fin 4) (b : Fin 6), cycleNode a b = 0 → b ≠ invader a →
            cycleRates a b < -1 := by
          intro a b
          fin_cases a <;> fin_cases b <;> norm_num [cycleRates, cycleNode, invader]
        exact hneg k i h.1 h.2
      filter_upwards [(hcorr i).continuousAt.eventually (eventually_lt_nhds hlt)] with x hx
      exact fun _ _ => hx
    · exact Filter.Eventually.of_forall fun _ hz hi => (h ⟨hz, hi⟩).elim

private theorem sink_coeff_bounds (k : Fin 4) (i : Fin 6) :
    0 ≤ sinkCoefficient k i ∧ sinkCoefficient k i ≤ 100 ∧
      (cycleNode k i ≠ 0 → 1/20000 ≤ sinkCoefficient k i / 2) := by
  fin_cases k <;> fin_cases i <;> norm_num [sinkCoefficient, cycleNode, sourceWeights,
    weights1346, weights12346, weights12356]

theorem sinkEnergy_hasDerivAt {x : ℝ → State} {t : ℝ} (k : Fin 4)
    (h : ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) :
    HasDerivAt (fun s => sinkEnergy k (x s)) (sinkDrift k (x t)) t := by
  apply HasDerivAt.fun_sum
  intro i _
  by_cases hi : cycleNode k i = 0
  · simpa [hi] using h i
  · simp only [hi, ↓reduceIte]
    convert (((h i).sub_const (cycleNode k i)).pow 2).const_mul
      (sinkCoefficient k i / 2) using 1
    ring

theorem sinkEnergy_node (k : Fin 4) : sinkEnergy k (cycleNode k) = 0 := by
  unfold sinkEnergy
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : cycleNode k i = 0 <;> simp [h]

theorem sinkEnergy_continuous (k : Fin 4) : Continuous (sinkEnergy k) := by
  unfold sinkEnergy
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

theorem sinkEnergy_nonneg (k : Fin 4) (x : State) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ sinkEnergy k x := by
  unfold sinkEnergy
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hx i
  · exact mul_nonneg (by linarith [(sink_coeff_bounds k i).1]) (sq_nonneg _)

/-- Each of the four energies decreases at a common exponential rate locally
on its entire nonnegative facet, including initial states with further zeros. -/
theorem sink_drift_near_node (k : Fin 4) :
    ∀ᶠ x in 𝓝 (cycleNode k), (∀ i, 0 ≤ x i) → x (invader k) = 0 →
      sinkDrift k x ≤ -(sinkEnergy k x)/400000 := by
  filter_upwards [sink_local_coefficients k] with x h
  intro hx hzero
  have hterm (i : Fin 6) :
      (sinkCoefficient k i * growth x i) * (residentOffset k x i)^2 +
        absentPart k x i * correctedRate k x i ≤
        (residentOffset k x i)^2/4000 - absentPart k x i := by
    have hr := mul_le_mul_of_nonneg_right (h i).1.le (sq_nonneg (residentOffset k x i))
    have ha : absentPart k x i * correctedRate k x i ≤ -absentPart k x i := by
      by_cases hz : cycleNode k i = 0
      · simp only [absentPart, hz, ↓reduceIte]
        by_cases hi : i = invader k
        · simp [hi, hzero]
        · nlinarith only [mul_le_mul_of_nonneg_left ((h i).2 hz hi).le (hx i)]
      · simp [absentPart, hz]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  have hev : sinkEnergy k x ≤
      (∑ i, (residentOffset k x i)^2) * 100 + ∑ i, absentPart k x i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : cycleNode k i = 0
    · simp [hz, residentOffset, absentPart]
    · simp [hz, residentOffset, absentPart]
      nlinarith only [mul_le_mul_of_nonneg_right (sink_coeff_bounds k i).2.1
        (sq_nonneg (x i - cycleNode k i)), sq_nonneg (x i - cycleNode k i)]
  have hab : 0 ≤ ∑ i, absentPart k x i := by
    apply Finset.sum_nonneg
    intro i _
    unfold absentPart
    split <;> simp_all
  rw [sink_decomposition]
  linarith [resident_dissipation k x]

theorem small_sink_energy (k : Fin 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ x : State, (∀ i, 0 ≤ x i) → sinkEnergy k x ≤ η →
      dist x (cycleNode k) < ε := by
  let η := min (ε/2) (ε^2/40000)
  refine ⟨η, lt_min (by positivity) (by positivity), ?_⟩
  intro x hx he
  rw [dist_eq_norm, pi_norm_lt_iff hε]
  intro i
  let v := fun j : Fin 6 => if cycleNode k j = 0 then x j
    else sinkCoefficient k j / 2 * (x j - cycleNode k j)^2
  have hn (j : Fin 6) : 0 ≤ v j := by
    dsimp [v]
    split
    · exact hx j
    · exact mul_nonneg (by linarith [(sink_coeff_bounds k j).1]) (sq_nonneg _)
  have hs : v i ≤ sinkEnergy k x :=
    Finset.single_le_sum (f := v) (fun j _ => hn j) (Finset.mem_univ i)
  change |x i - cycleNode k i| < ε
  by_cases hz : cycleNode k i = 0
  · simpa [v, hz, abs_of_nonneg (hx i)] using
      (hs.trans (he.trans (min_le_left ..))).trans_lt (by linarith : ε/2 < ε)
  · simp only [v, hz, ↓reduceIte] at hs
    apply abs_lt_of_sq_lt_sq _ hε.le
    have hb := mul_le_mul_of_nonneg_right ((sink_coeff_bounds k i).2.2 hz)
      (sq_nonneg (x i - cycleNode k i))
    nlinarith only [hs, he.trans (min_le_right ..), hb, sq_pos_of_pos hε]

/-- The actual forward semiflow obeys this estimate for every point of a
sufficiently small sublevel set on the closed facet with its invader absent.
The same upper bound applies to every trajectory in that sublevel set. -/
theorem terminal_energy_decay (k : Fin 4) :
    ∃ δ > (0 : ℝ), ∀ η : ℝ, 0 < η → η ≤ δ → ∀ z : Orthant,
      z.val (invader k) = 0 → sinkEnergy k z.val ≤ η →
      ∀ t : ℝ, 0 ≤ t →
        sinkEnergy k (orthantFlow t z) ≤ η * Real.exp (-t/800000) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (sink_drift_near_node k)
  obtain ⟨δ, hδ, hsub⟩ := small_sink_energy k hr
  refine ⟨δ, hδ, ?_⟩
  intro η hη hηδ z hz he t ht
  let x := globalOrbit z
  have hd (s : ℝ) (hs : 0 ≤ s) := sinkEnergy_hasDerivAt k ((globalOrbit_spec z).2 s hs)
  let B := fun s : ℝ => η * Real.exp (-s/800000)
  have hb (s : ℝ) : HasDerivAt B (-B s / 800000) s := by
    convert ((((hasDerivAt_id s).neg.div_const 800000).exp).const_mul η) using 1
    all_goals dsimp [B]
    ring
  rw [orthantFlow_coe ht]
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s => sinkEnergy k (x s)) (f' := fun s => sinkDrift k (x s))
    (a := 0) (b := t) (B := B) (B' := fun s => -B s / 800000)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
    (by simpa [x, B, (globalOrbit_spec z).1] using he) hb _ ⟨ht, le_rfl⟩
  intro s hs heq
  have hxs : (orthantFlow s z : State) = x s := orthantFlow_coe hs.1 z
  have hpos : ∀ i, 0 ≤ x s i := hxs ▸ (orthantFlow s z).2
  have hzero := ((forward_support (globalOrbit_spec z).2 (invader k) hs.1).1).2
    (by rw [(globalOrbit_spec z).1]; exact hz)
  have hB : B s ≤ η := by
    apply mul_le_of_le_one_right hη.le
    apply Real.exp_le_one_iff.mpr
    linarith [hs.1]
  have hlocal := hball (hsub _ hpos (heq.le.trans (hB.trans hηδ))) hpos hzero
  have hBpos : 0 < B s := mul_pos hη (Real.exp_pos _)
  linarith

/-- On each broken facet the terminal node is Lyapunov stable, and one
relative neighborhood is uniformly attracted to that particular node. -/
theorem terminal_stable_and_attracts (k : Fin 4) :
    (∀ ε > (0 : ℝ), ∃ U : Set State, IsOpen U ∧ cycleNode k ∈ U ∧
        ∀ z : Orthant, z.val ∈ U → z.val (invader k) = 0 →
          ∀ t : ℝ, 0 ≤ t → dist (orthantFlow t z : State) (cycleNode k) < ε) ∧
     (∃ U : Set State, IsOpen U ∧ cycleNode k ∈ U ∧
       ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ z : Orthant,
         z.val ∈ U → z.val (invader k) = 0 →
           dist (orthantFlow t z : State) (cycleNode k) < ε) := by
  obtain ⟨δ, hδ, hdec⟩ := terminal_energy_decay k
  have ho (q : ℝ) : IsOpen {y | sinkEnergy k y < q} :=
    isOpen_lt (sinkEnergy_continuous k) continuous_const
  constructor
  · intro ε hε
    obtain ⟨η, hη, hsub⟩ := small_sink_energy k hε
    let q := min η δ
    have hq : 0 < q := lt_min hη hδ
    refine ⟨_, ho q, by simpa [sinkEnergy_node] using hq, ?_⟩
    intro z hz hzero t ht
    have hd := hdec q hq (min_le_right ..) z hzero (le_of_lt hz) t ht
    have he : Real.exp (-t / 800000) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact hsub _ (orthantFlow t z).2
      ((hd.trans (mul_le_of_le_one_right hq.le he)).trans (min_le_left ..))
  · refine ⟨_, ho δ, by simpa [sinkEnergy_node] using hδ, ?_⟩
    intro ε hε
    obtain ⟨η, hη, hsub⟩ := small_sink_energy k hε
    filter_upwards [eventually_ge_atTop (max 0 (800000 * Real.log (δ/η)))] with t ht
    have ht0 := (le_max_left ..).trans ht
    have hlog := (le_max_right ..).trans ht
    have he : -t/800000 ≤ Real.log (η/δ) := by
      rw [Real.log_div hη.ne' hδ.ne']
      rw [Real.log_div hδ.ne' hη.ne'] at hlog
      linarith
    have hexp := Real.exp_le_exp.mpr he
    rw [Real.exp_log (div_pos hη hδ)] at hexp
    intro z hz hzero
    have hd := hdec δ hδ le_rfl z hzero (le_of_lt hz) t ht0
    apply hsub _ (orthantFlow t z).2
    exact hd.trans (by linarith [(le_div_iff₀ hδ).mp hexp])

/-- An entire past history confined near a saddle has every negative-invasion
species identically zero. A nonzero such coordinate would grow without bound
when followed backwards. -/
theorem backward_trapped_support (k : Fin 4) :
    ∃ U : Set State, IsOpen U ∧ cycleNode k ∈ U ∧ ∀ x : ℝ → State,
      (∀ t, t ≤ 0 → x t ∈ U) →
      (∀ t, t ≤ 0 → ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) →
      (∀ t, t ≤ 0 → ∀ i, 0 ≤ x t i) →
      ∀ t, t ≤ 0 → ∀ i, cycleNode k i = 0 → i ≠ invader k → x t i = 0 := by
  let S (i : Fin 6) : Set State := if cycleNode k i = 0 ∧ i ≠ invader k
    then {y | growth y i < -1 ∧ y i < 1} else univ
  have ho (i : Fin 6) : IsOpen (S i) := by
    dsimp [S]
    split
    · have hc : Continuous (fun y : State => growth y i) := by
        fin_cases i <;> simp [growth] <;> fun_prop
      exact (isOpen_lt hc continuous_const).inter (isOpen_lt (continuous_apply i) continuous_const)
    · exact isOpen_univ
  have hneg : ∀ (a : Fin 4) (i : Fin 6), cycleNode a i = 0 → i ≠ invader a →
      cycleRates a i < -1 := by
    intro a i
    fin_cases a <;> fin_cases i <;> norm_num [cycleRates, cycleNode, invader]
  refine ⟨⋂ i, S i, isOpen_iInter_of_finite ho, mem_iInter.mpr (fun i => ?_), ?_⟩
  · by_cases h : cycleNode k i = 0 ∧ i ≠ invader k
    · simpa [S, h, cycle_invasion_rates, h.1] using hneg k i h.1 h.2
    · simp [S, h]
  · intro x hu hd hp t ht i hz hi
    have hb (s : ℝ) (hs : s ≤ 0) : growth (x s) i < -1 ∧ x s i < 1 := by
      simpa [S, hz, hi] using mem_iInter.mp (hu s hs) i
    let w := fun s : ℝ => x s i * Real.exp s
    let dw := fun s : ℝ => field (x s) i * Real.exp s + x s i * Real.exp s
    have hw (s : ℝ) (hs : s ≤ 0) : HasDerivAt w (dw s) s :=
      (hd s hs i).mul (Real.hasDerivAt_exp s)
    have hm : AntitoneOn w (Iic 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        (fun s hs => (hw s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hw s (show s ∈ Iic (0 : ℝ) from interior_subset hs)).hasDerivWithinAt)
      intro s hs
      have hs0 : s ∈ Iic (0 : ℝ) := interior_subset hs
      have hn : growth (x s) i + 1 ≤ 0 := by linarith [(hb s hs0).1]
      have hn' := mul_nonpos_of_nonneg_of_nonpos (hp s hs0 i) hn
      dsimp [dw, field]
      linarith only [mul_nonpos_of_nonpos_of_nonneg hn' (Real.exp_pos s).le]
    have hw0 : w t ≤ 0 := by
      apply ge_of_tendsto Real.tendsto_exp_atBot
      filter_upwards [eventually_le_atBot t] with s hs
      calc w t ≤ w s := hm (hs.trans ht) ht hs
           _ ≤ Real.exp s := mul_le_of_le_one_left (Real.exp_pos s).le (hb s (hs.trans ht)).2.le
    have := nonpos_of_mul_nonpos_left hw0 (Real.exp_pos t)
    exact le_antisymm this (hp t ht i)

end
end Maths.Counterexample

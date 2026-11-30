import Maths.Counterexample.BoundaryFaces

/-! Every nonnegative past history confined to a sufficiently small neighborhood
of one of the four nodes converges to that node in backward time. -/
namespace Maths.Counterexample
open Set Filter Metric Topology
noncomputable section

private theorem forced_drift (k : Fin 4) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 (cycleNode k), (∀ i, 0 ≤ x i) →
      sinkDrift k x + sinkEnergy k x / 400000 ≤ L * x (invader k) := by
  let D := fun x => sinkDrift k x + sinkEnergy k x / 400000
  let j := invader k
  let P := fun x : State => Function.update x j 0
  let z := cycleNode k
  have hz : z j = 0 := by fin_cases k <;> norm_num [z,j,cycleNode,invader]
  have hP : Continuous P := continuous_pi fun i => by
    by_cases h : i = j
    · subst i; simpa [P] using (continuous_const : Continuous (fun _ : State => (0:ℝ)))
    · simpa [P, Function.update_of_ne h] using (continuous_apply i : Continuous (fun x : State => x i))
  have pz : P z = z := by ext i; by_cases h : i = j <;> simp [P,h,hz,Function.update_of_ne]
  have hD : ContDiff ℝ 1 D := by
    fin_cases k <;> simp [D,sinkDrift,sinkEnergy,cycleNode,Fin.sum_univ_succ,field,growth] <;> fun_prop
  obtain ⟨K,hK⟩ := hD.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := closedBall z 1) (isCompact_closedBall _ _)
  have hlim : Tendsto P (𝓝 z) (𝓝 z) := by
    simpa only [pz] using (hP.continuousAt (x := z)).tendsto
  have hball : closedBall z 1 ∈ 𝓝 z := closedBall_mem_nhds z (by norm_num)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [hball,hlim.eventually hball,hlim.eventually (sink_drift_near_node k)] with x hx hy hd
  intro hn
  have hp (i) : 0 ≤ P x i := by
    by_cases h : i = j <;> simp [P,h,Function.update_of_ne,hn]
  have hval : D (P x) ≤ 0 := by
    have := hd hp (by simp [P,j])
    dsimp [D]; linarith
  have hdist : dist x (P x) ≤ x j := by
    apply (dist_pi_le_iff (hn j)).mpr
    intro i
    by_cases h : i = j
    · subst i; simp [P,abs_of_nonneg (hn j)]
    · simp [P,Function.update_of_ne h, hn]
  have hle := (hK.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
  rw [Real.dist_eq] at hle
  change D x ≤ _
  linarith [(abs_le.mp hle).2]

theorem resident_backward_limit (k : Fin 4) :
    ∃ U : Set State, IsOpen U ∧ cycleNode k ∈ U ∧ ∀ x : ℝ → State,
      (∀ t, t ≤ 0 → x t ∈ U) →
      (∀ t, t ≤ 0 → ∀ i, HasDerivAt (fun s => x s i) (field (x t) i) t) →
      (∀ t, t ≤ 0 → ∀ i, 0 ≤ x t i) → Tendsto x atBot (𝓝 (cycleNode k)) := by
  obtain ⟨L,hL,hforce⟩ := forced_drift k
  have hnode : 1 ≤ growth (cycleNode k) (invader k) := by
    rw [cycle_invasion_rates]; fin_cases k <;> norm_num [cycleRates,invader]
  have he1 : ∀ᶠ z in 𝓝 (cycleNode k), sinkEnergy k z < 1 :=
    (sinkEnergy_continuous k).continuousAt.eventually (eventually_lt_nhds
      (by rw [sinkEnergy_node]; norm_num : sinkEnergy k (cycleNode k) < 1))
  obtain ⟨U,hU,ho,hmem⟩ := _root_.mem_nhds_iff.mp ((hforce.and (invader_rate_near_source k)).and he1)
  refine ⟨U,ho,hmem,?_⟩
  intro x hx hd hn
  let u := fun s => x s (invader k)
  let W := fun s => sinkEnergy k (x s)
  let A := 2*(L+1)
  have hA : 0 < A := by dsimp [A]; linarith
  have hu (s : ℝ) (hs : s ≤ 0) : 0 ≤ u s := hn s hs _
  have gu (s : ℝ) (hs : s ≤ 0) : u s/2 ≤ field (x s) (invader k) := by
    have hg : (1:ℝ)/2 ≤ growth (x s) (invader k) := by linarith [(hU (hx s hs)).1.2.1]
    exact (by simpa [field,u,div_eq_mul_inv] using mul_le_mul_of_nonneg_left hg (hu s hs))
  let v := fun s => u s * Real.exp (-s/2)
  have vincr : MonotoneOn v (Iic 0) := by
    let d := fun s => (field (x s) (invader k) - u s/2)*Real.exp (-s/2)
    have dv (s : ℝ) (hs : s ≤ 0) : HasDerivAt v (d s) s := by
      convert (hd s hs (invader k)).mul (((hasDerivAt_id s).neg.div_const 2).exp) using 1 <;>
        first | rfl | (dsimp [v,d,u]; ring)
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
      (fun s hs => (dv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dv s (show s ∈ Iic (0:ℝ) from interior_subset hs)).hasDerivWithinAt)
      (fun s hs => mul_nonneg (sub_nonneg.mpr (gu s (show s ∈ Iic (0:ℝ) from interior_subset hs))) (Real.exp_pos _).le)
  have ub (s : ℝ) (hs : s ≤ 0) : u s ≤ u 0 * Real.exp (s/2) := by
    have hv := vincr (show s ∈ Iic (0:ℝ) from hs) (show (0:ℝ) ∈ Iic 0 from self_mem_Iic) hs
    simp [v] at hv
    have hh := mul_le_mul_of_nonneg_right hv (Real.exp_pos (s/2)).le
    simpa [mul_assoc, ← Real.exp_add, neg_div] using hh
  let Y := fun s => (W s - A*u s)*Real.exp (s/400000)
  have ydecr : AntitoneOn Y (Iic 0) := by
    let d := fun s => (sinkDrift k (x s) - A*field (x s) (invader k) +
      (W s-A*u s)/400000)*Real.exp (s/400000)
    have dY (s : ℝ) (hs : s ≤ 0) : HasDerivAt Y (d s) s := by
      convert ((sinkEnergy_hasDerivAt k (hd s hs)).sub ((hd s hs (invader k)).const_mul A)).mul
        (((hasDerivAt_id s).div_const 400000).exp) using 1 <;>
        first | rfl | (dsimp [Y,d,W,u]; ring)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
      (fun s hs => (dY s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dY s (show s ∈ Iic (0:ℝ) from interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have hs0 : s ∈ Iic (0:ℝ) := interior_subset hs
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hforce' := (hU (hx s hs0)).1.1 (hn s hs0)
    change sinkDrift k (x s) + W s / 400000 ≤ L * u s at hforce'
    have ha := mul_le_mul_of_nonneg_left (gu s hs0) hA.le
    dsimp only [A] at ha ⊢
    nlinarith only [hforce',ha,hu s hs0,mul_nonneg hL (hu s hs0)]
  have hW (s : ℝ) (hs : s ≤ 0) : W s ≤ A*u s := by
    have hy : Y s ≤ 0 := by
      apply ge_of_tendsto (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const
        (by norm_num : (0:ℝ)<400000)))
      filter_upwards [eventually_le_atBot s] with a ha
      apply (ydecr (ha.trans hs) hs ha).trans
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (sub_le_self _ (mul_nonneg hA.le (hu a (ha.trans hs))) |>.trans (hU (hx a (ha.trans hs))).2.le)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hy (Real.exp_pos _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,he⟩ := small_sink_energy k hε
  have hdecay : Tendsto (fun t : ℝ => (A*u 0)*Real.exp (t/2)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const
      (by norm_num : (0:ℝ)<2))).const_mul (A*u 0)
  filter_upwards [eventually_le_atBot (0:ℝ),hdecay.eventually (Iio_mem_nhds hη)] with t ht hsmall
  apply he _ (hn t ht)
  exact (hW t ht).trans ((mul_le_mul_of_nonneg_left (ub t ht) hA.le).trans
    (by simpa [mul_assoc] using hsmall.le))

end
end Maths.Counterexample

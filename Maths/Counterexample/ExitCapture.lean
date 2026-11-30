import Maths.Counterexample.CompactEdges
import Maths.Counterexample.BoundaryFaces
import Maths.Counterexample.BackwardLimit
import Maths.Counterexample.BranchUniqueness
import Maths.Counterexample.CycleAttraction

/-! Uniform capture of nearby trajectories at their first exit from a node
ball. The capture set is any open neighborhood of the exit points of all
entire nonnegative orbits whose past stays in the ball. -/

namespace Maths.Counterexample

open Set Filter Topology
noncomputable section

/-- If an open set contains the exits of all complete backward-trapped
orbits, it captures every first exit from a sufficiently small neighborhood
of the node, uniformly over the starting point and over the exit time. -/
theorem first_exit_capture (k : Fin 4) {r : ℝ} (hr : 0 < r)
    (W : Set Orthant) (hW : IsOpen W)
    (capture : ∀ x : ℝ → Orthant,
      (∀ t, HasDerivAt (fun s => (x s : State)) (field (x t)) t) →
      (∀ t ≤ 0, dist (x t : State) (cycleNode k) ≤ r) →
      dist (x 0 : State) (cycleNode k) = r → x 0 ∈ W) :
    ∃ δ > (0:ℝ), ∀ z : Orthant, dist z.val (cycleNode k) < δ →
      ∀ T ≥ (0:ℝ), dist (orthantFlow T z : State) (cycleNode k) = r →
      (∀ s ∈ Icc 0 T, dist (orthantFlow s z : State) (cycleNode k) ≤ r) →
      orthantFlow T z ∈ W := by
  let E := cycleNode k
  obtain ⟨O,hO,hOW⟩ := isOpen_induced_iff.mp hW
  obtain ⟨flow,K,hflow,hLip⟩ := box_flow 50 (by norm_num)
  have hbox (z : Orthant) (hz : dist z.val E ≤ 1) : z.val ∈ Icc 0 (upperBox 50) := by
    refine ⟨z.2,fun i => ?_⟩
    have h := (dist_le_pi_dist z.val E i).trans hz
    rw [Real.dist_eq,abs_le] at h
    dsimp [E] at h
    fin_cases k <;> fin_cases i <;> norm_num [cycleNode,upperBox] at h ⊢ <;> linarith
  have hE : E ∈ Icc 0 (upperBox 50) := by
    constructor <;> intro i <;> fin_cases k <;> fin_cases i <;> norm_num [E,cycleNode,upperBox]
  have hstat : ForwardSolution (fun _ => E) := by
    intro t _ i; simpa [E,cycle_equilibria] using hasDerivAt_const t (E i)
  have hfix (t : ℝ) (ht : 0 ≤ t) : flow E t = E :=
    forward_unique (hflow E hE).2.1 hstat (hflow E hE).1 ht
  have hspec (z : Orthant) (hz : dist z.val E ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
      (orthantFlow t z : State) = flow z.val t := by
    rw [orthantFlow_coe ht]
    apply forward_unique (globalOrbit_spec z).2 (hflow _ (hbox z hz)).2.1 _ ht
    exact (globalOrbit_spec z).1.trans (hflow _ (hbox z hz)).1.symm
  by_contra! h
  let δ (n : ℕ) := min 1 ((r/2) / Real.exp (K*(n:ℝ)))
  have hp (n : ℕ) : 0 < δ n := lt_min zero_lt_one (div_pos (by positivity) (Real.exp_pos _))
  choose z hz T ht he hnear hbad using fun n : ℕ => h (δ n) (hp n)
  have hb (n : ℕ) : dist (z n).val E ≤ 1 := (hz n).le.trans (min_le_left ..)
  let X := fun n => flow (z n).val
  have heq (n : ℕ) (t : ℝ) (h : 0 ≤ t) : (orthantFlow t (z n) : State) = X n t :=
    hspec _ (hb n) _ h
  have hgt (n : ℕ) : (n:ℝ) < T n := by
    by_contra! hn
    have hgr := hLip (z n).val E (T n) (ht n)
    rw [hfix _ (ht n)] at hgr
    change dist (X n (T n)) E ≤ _ at hgr
    rw [← heq n _ (ht n), he n] at hgr
    have hr' := mul_le_mul (hz n).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn K.coe_nonneg))
      (Real.exp_pos _).le (hp n).le
    have hdiv := (le_div_iff₀ (Real.exp_pos _)).mp (min_le_right 1 ((r/2)/Real.exp (K*(n:ℝ))))
    linarith [hgr.trans hr']
  have hT := tendsto_atTop_mono (fun n => (hgt n).le) tendsto_natCast_atTop_atTop
  let A := fun t : ℝ => (⋂ (_ : t ≤ 0), Metric.closedBall E r) ∩
    ⋂ (_ : t = 0), (Metric.sphere E r ∩ Oᶜ)
  have hA (t : ℝ) : IsClosed (A t) := (isClosed_iInter fun _ => Metric.isClosed_closedBall).inter
    (isClosed_iInter fun _ => Metric.isClosed_sphere.inter hO.isClosed_compl)
  let shifted := fun n t => X n (max 0 (T n + t))
  have hcon (t : ℝ) : ∀ᶠ n in atTop, shifted n t ∈ A t := by
    filter_upwards [hT.eventually_gt_atTop (-t)] with n hn
    have hpos : 0 ≤ T n + t := by linarith
    simp only [shifted,max_eq_right hpos,A,mem_inter_iff,mem_iInter,Metric.mem_closedBall,
      Metric.mem_sphere, mem_compl_iff]
    constructor
    · intro ht'; rw [← heq n _ hpos]
      exact hnear n _ ⟨hpos,by linarith⟩
    · rintro rfl
      rw [add_zero,← heq n _ (ht n)]
      exact ⟨he n,fun ho => hbad n (hOW ▸ ho)⟩
  obtain ⟨x,hx,hm⟩ := compact_shifted_trajectories shifted (Icc 0 (upperBox 50))
    isCompact_Icc (convex_Icc ..)
    (fun n t => (hflow _ (hbox _ (hb n))).2.2 _ (le_max_left ..))
    (solution_shift_windows X T hT (fun n => (hflow _ (hbox _ (hb n))).2.1)) A hA hcon
  let y := fun t => (⟨x t,(hm t).2.1⟩ : Orthant)
  have hcap := capture y hx (fun t ht => mem_iInter.mp (hm t).1.1 ht)
    (mem_iInter.mp (hm 0).1.2 rfl).1
  have ho : x 0 ∈ O := by change y 0 ∈ (Subtype.val ⁻¹' O); rw [hOW]; exact hcap
  exact (mem_iInter.mp (hm 0).1.2 rfl).2 ho

/-- A uniform open local catchment for the stay-or-exit alternative. -/
theorem stays_or_exit_captured (k : Fin 4) {r : ℝ} (hr : 0 < r)
    (W : Set Orthant) (hW : IsOpen W)
    (capture : ∀ x : ℝ → Orthant,
      (∀ t, HasDerivAt (fun s => (x s : State)) (field (x t)) t) →
      (∀ t ≤ 0, dist (x t : State) (cycleNode k) ≤ r) →
      dist (x 0 : State) (cycleNode k) = r → x 0 ∈ W) :
    ∃ V : Set Orthant, IsOpen V ∧ (∀ p : Orthant, p.val = cycleNode k → p ∈ V) ∧
      ∀ z ∈ V, (∀ t ≥ (0:ℝ), dist (orthantFlow t z : State) (cycleNode k) ≤ r) ∨
        ∃ T ≥ (0:ℝ), (∀ t ∈ Icc 0 T, dist (orthantFlow t z : State) (cycleNode k) ≤ r) ∧
          dist (orthantFlow T z : State) (cycleNode k) = r ∧ orthantFlow T z ∈ W := by
  obtain ⟨δ,hδ,hd⟩ := first_exit_capture k hr W hW capture
  let V := {z : Orthant | dist z.val (cycleNode k) < min δ r}
  refine ⟨V, isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const,
    fun p hp => ?_,fun z hz => ?_⟩
  · change dist p.val _ < _
    rw [hp,dist_self]
    exact lt_min hδ hr
  · by_cases hs : ∀ t ≥ (0:ℝ), dist (orthantFlow t z : State) (cycleNode k) ≤ r
    · exact Or.inl hs
    push Not at hs
    obtain ⟨b,hb,hex⟩ := hs
    have hc : Continuous (fun t => dist (orthantFlow t z : State) (cycleNode k)) :=
      (continuous_subtype_val.comp (continuous_orthantFlow.comp
        (continuous_id.prodMk continuous_const))).dist continuous_const
    have hz' : dist z.val (cycleNode k) < min δ r := hz
    obtain ⟨T,hT,he,hh⟩ := first_exit hc hb
      (by simpa using hz'.le.trans (min_le_right ..)) hex.le
    exact Or.inr ⟨T,hT.1,hh,he,hd _ (hz'.trans_le (min_le_left ..)) T hT.1 he hh⟩

/-- A forward orbit confined to a sufficiently small node neighborhood
has zero invading coordinate. The terminal-facet theorem then gives
convergence to the node. -/
theorem forward_trapped_converges (k : Fin 4) :
    ∃ U : Set State, IsOpen U ∧ cycleNode k ∈ U ∧ ∀ z : Orthant,
      (∀ t ≥ (0:ℝ), (orthantFlow t z : State) ∈ U) →
      Tendsto (fun t => (orthantFlow t z : State)) atTop (𝓝 (cycleNode k)) := by
  let j := invader k
  let E := cycleNode k
  have hr : (1:ℝ)/2 < growth E j := by
    dsimp [E,j]; rw [cycle_invasion_rates]; fin_cases k <;> norm_num [cycleRates,invader]
  have hzj : E j = 0 := by fin_cases k <;> norm_num [E,j,cycleNode,invader]
  have hc : Continuous (fun z : State => growth z j) := by
    generalize j = i
    fin_cases i <;> simp [growth] <;> fun_prop
  obtain ⟨V,hV,hm,hs⟩ := (terminal_stable_and_attracts k).2
  let U := V ∩ {z : State | (1:ℝ)/2 < growth z j} ∩ {z : State | z j < 1}
  refine ⟨U,(hV.inter (isOpen_lt continuous_const hc)).inter
    (isOpen_lt (continuous_apply j) continuous_const),⟨⟨hm,hr⟩,by change E j < 1; rw [hzj]; norm_num⟩,?_⟩
  intro z hu
  let x := globalOrbit z
  have hx : ForwardSolution x := (globalOrbit_spec z).2
  have he (s : ℝ) (hs : 0 ≤ s) : (orthantFlow s z : State) = x s := orthantFlow_coe hs z
  have hmem (s : ℝ) (hs : 0 ≤ s) : x s ∈ U := he s hs ▸ hu s hs
  have hzero : z.val j = 0 := by
    by_contra hn
    have hp0 : 0 < z.val j := lt_of_le_of_ne (z.2 j) (Ne.symm hn)
    have hp (s : ℝ) (hs : 0 ≤ s) : 0 < x s j :=
      (forward_support hx j hs).2.mpr (by change 0 < globalOrbit z 0 j; rw [(globalOrbit_spec z).1]; exact hp0)
    have hineq (b : ℝ) (hb : 0 ≤ b) : z.val j ≤ Real.exp (-(b/2)) := by
      have hdec := invader_before_exit (rateMin := (1:ℝ)/2)
        (fun s (hs : s ∈ Icc 0 b) => hx s hs.1 j)
        (fun s hs => hp s hs.1) (fun s hs => by
          change _ ≤ x s j * growth (x s) j
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hmem s hs.1).1.2) (hp s hs.1).le)
        (t := 0) ⟨le_rfl,hb⟩
      have hu' : x b j < 1 := (hmem b hb).2
      change globalOrbit z 0 j ≤ _ at hdec
      rw [(globalOrbit_spec z).1] at hdec
      have h' := hdec.trans (mul_le_of_le_one_left (Real.exp_pos _).le hu'.le)
      convert h' using 3
      ring
    have hlim : Tendsto (fun b : ℝ => Real.exp (-(b/2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
    exact hp0.not_ge (ge_of_tendsto hlim ((eventually_ge_atTop (0:ℝ)).mono hineq))
  have hzV : z.val ∈ V := by simpa using (hu 0 le_rfl).1.1
  rw [Metric.tendsto_nhds]
  intro e he'
  filter_upwards [hs e he'] with t h using h z hzV hzero

private theorem shifted_solution {x : ℝ → Orthant}
    (hd : ∀ t, HasDerivAt (fun u => (x u : State)) (field (x t)) t) (s : ℝ) :
    ForwardSolution (fun t => (x (s+t) : State)) := by
  intro t _
  apply hasDerivAt_pi.mp
  have hh : HasDerivAt (fun v : ℝ => s+v) 1 t := (hasDerivAt_id t).const_add s
  simpa [Function.comp_def] using (hd (s+t)).scomp t hh

theorem orthantFlow_of_entire {x : ℝ → Orthant}
    (hd : ∀ t, HasDerivAt (fun u => (x u : State)) (field (x t)) t) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    orthantFlow t (x s) = x (s+t) := by
  apply Subtype.ext
  rw [orthantFlow_coe ht]
  exact forward_unique (globalOrbit_spec (x s)).2 (shifted_solution hd s)
    (by simpa using (globalOrbit_spec (x s)).1) ht

/-- Every full orbit whose past remains in a sufficiently small node ball
and whose present lies on the sphere exits along the unique outgoing edge. -/
theorem backward_exit_on_edge (k : Fin 4) :
    ∃ ρ > (0:ℝ), ∀ r, 0 < r → r ≤ ρ → ∀ x : ℝ → Orthant,
      (∀ t, HasDerivAt (fun s => (x s : State)) (field (x t)) t) →
      (∀ t ≤ 0, dist (x t : State) (cycleNode k) ≤ r) →
      dist (x 0 : State) (cycleNode k) = r → ∃ a, x 0 = witnessEdge k a := by
  obtain ⟨L,hL,hnL,hlim⟩ := resident_backward_limit k
  obtain ⟨S,hS,hnS,hsupp⟩ := backward_trapped_support k
  obtain ⟨V,hV,hnV,hterm⟩ := (terminal_stable_and_attracts k).2
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp
    (((hL.inter hS).inter hV).mem_nhds (show cycleNode k ∈ (L ∩ S) ∩ V from ⟨⟨hnL,hnS⟩,hnV⟩))
  refine ⟨R/2,by positivity,?_⟩
  intro r hr hrR x hd htrap hrad
  let X := fun t => (x t : State)
  let Y := fun t => (witnessEdge k t : State)
  have hc (t : ℝ) := hasDerivAt_pi.mp (hd t)
  have hin (t : ℝ) (ht : t ≤ 0) : X t ∈ (L ∩ S) ∩ V := hB (show X t ∈ Metric.ball (cycleNode k) R by
    change dist (x t : State) (cycleNode k) < R
    linarith [htrap t ht])
  have bx := hlim X (fun t ht => (hin t ht).1.1) (fun t _ => hc t) (fun t _ => (x t).2)
  have absents := hsupp X (fun t ht => (hin t ht).1.2) (fun t _ => hc t) (fun t _ => (x t).2)
  have support0 (t : ℝ) (i : Fin 6) :
      (X t i = 0 ↔ X 0 i = 0) ∧ (0 < X t i ↔ 0 < X 0 i) := by
    rcases le_total (0:ℝ) t with ht | ht
    · simpa [X] using forward_support (shifted_solution hd 0) i ht
    · have h := forward_support (shifted_solution hd t) i (neg_nonneg.mpr ht)
      simpa [X] using And.intro h.1.symm h.2.symm
  have hp0 : 0 < X 0 (invader k) := by
    by_contra! hn
    have hz0 := le_antisymm hn ((x 0).2 _)
    obtain ⟨t,hcap,ht⟩ := ((hterm r hr).and (eventually_ge_atTop (0:ℝ))).exists
    have hm := hcap (x (-t)) (hin _ (neg_nonpos.mpr ht)).2 ((support0 _ _).1.mpr hz0)
    rw [orthantFlow_of_entire hd _ ht,neg_add_cancel,hrad] at hm
    exact lt_irrefl _ hm
  have hpY (t : ℝ) : 0 < Y t (invader k) := by
    apply (witnessEdge_face k t _).2.mpr
    have hz : cycleNode k (invader k) = 0 := by fin_cases k <;> norm_num [cycleNode,invader]
    simp [exitState,hz]
  have hY (t : ℝ) (i : Fin 6) (hi : cycleNode k i = 0) (hj : i ≠ invader k) : Y t i = 0 := by
    have hf := witnessEdge_face k t i
    exact le_antisymm (le_of_not_gt (fun hp => by simpa [exitState,hi,hj] using hf.2.mp hp)) hf.1
  obtain ⟨a,he⟩ := outgoing_orbits_meet k X Y hc (witness_is_boundary_cycle.1 k) bx
    (tendsto_subtype_rng.mp (witness_is_boundary_cycle.2.2.1 k))
    (fun t => (support0 t _).2.mpr hp0) hpY
    (fun t i hi hj => (support0 t i).1.mpr (absents 0 le_rfl i hi hj)) hY 0
  exact ⟨a,Subtype.ext he⟩

end
end Maths.Counterexample

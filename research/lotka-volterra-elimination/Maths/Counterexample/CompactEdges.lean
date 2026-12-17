import Maths.Counterexample.Connections
import Maths.Counterexample.EasyFaces
import Maths.Counterexample.EntropyExit
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Compactness of time-shifted Lotka–Volterra trajectories. Pointwise
compactness is enough here: the derivative of the limiting curve follows
from a common quadratic remainder estimate rather than an interchange of
derivatives and limits. -/

namespace Maths.Counterexample
open Set Filter Topology

private theorem euler_remainder {x : ℝ → State} {K : Set State}
    {B : ℝ} (hB : 0 ≤ B) {L : NNReal} (hL : LipschitzOnWith L field K)
    (hb : ∀ z ∈ K, ‖field z‖ ≤ B) {s t : ℝ}
    (hx : ∀ r ∈ uIcc s t, x r ∈ K)
    (hd : ∀ r ∈ uIcc s t, HasDerivAt x (field (x r)) r) :
    ‖x t-x s-(t-s) • field (x s)‖ ≤ (L:ℝ)*B*‖t-s‖^2 := by
  have hc : Convex ℝ (uIcc s t) := convex_Icc _ _
  have hspeed (r : ℝ) (hr : r ∈ uIcc s t) : ‖x r-x s‖ ≤ B*‖t-s‖ := by
    have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq => (hd q hq).hasDerivWithinAt) (fun q hq => hb _ (hx q hq))
      left_mem_uIcc hr
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hB)
  let y := fun r : ℝ => x r - (r-s) • field (x s)
  have hy (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt y (field (x r)-field (x s)) r := by
    simpa [y, Pi.sub_def] using (hd r hr).sub (((hasDerivAt_id r).sub_const s).smul_const (field (x s)))
  have hb' (r : ℝ) (hr : r ∈ uIcc s t) :
      ‖field (x r)-field (x s)‖ ≤ (L:ℝ)*(B*‖t-s‖) := by
    rw [← dist_eq_norm]
    refine (hL.dist_le_mul _ (hx r hr) _ (hx s left_mem_uIcc)).trans ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hspeed r hr) L.coe_nonneg
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hy r hr).hasDerivWithinAt) hb' left_mem_uIcc right_mem_uIcc
  simpa [y, sub_right_comm, pow_two, mul_assoc] using h

/-- Solutions of a fixed locally Lipschitz polynomial field, shifted to put their
exit at time zero, have an entire limiting solution whenever their compact box
is uniform and their intervals of validity exhaust the real line. Closed
constraints can encode both a nonzero exit density and backward estimates. -/
theorem compact_shifted_trajectories
    (x : ℕ → ℝ → State) (K : Set State) (hK : IsCompact K) (hc : Convex ℝ K)
    (box : ∀ n t, x n t ∈ K)
    (windows : ∀ s t, ∀ᶠ n in atTop, ∀ r ∈ uIcc s t,
      HasDerivAt (x n) (field (x n r)) r)
    (A : ℝ → Set State) (hA : ∀ t, IsClosed (A t))
    (constraints : ∀ t, ∀ᶠ n in atTop, x n t ∈ A t) :
    ∃ z : ℝ → State, (∀ t, HasDerivAt z (field (z t)) t) ∧ ∀ t, z t ∈ A t ∩ K := by
  obtain ⟨L, hL⟩ := smooth_field.contDiffOn.exists_lipschitzOnWith (by decide) hc hK
  have hn : Continuous (fun z => ‖field z‖) := smooth_field.continuous.norm
  obtain ⟨b, hb⟩ := (hK.image hn).bddAbove
  let B := max 0 b
  have hb' (p : State) (hp : p ∈ K) : ‖field p‖ ≤ B :=
    (hb (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  let p := Ultrafilter.of (atTop : Filter ℕ)
  let T := {g : ℝ → State | ∀ s, g s ∈ K}
  have hT : IsCompact T := isCompact_pi_infinite (fun _ => hK)
  have hmem : T ∈ (p.map x) := by
    change {n : ℕ | x n ∈ T} ∈ (p : Filter ℕ)
    apply Filter.Eventually.of_forall
    exact fun n => box n
  obtain ⟨z, hz, hlim⟩ := hT.ultrafilter_le_nhds' (p.map x) hmem
  have htend : Tendsto x (p : Filter ℕ) (𝓝 z) := hlim
  have atTime := tendsto_pi_nhds.mp htend
  have hlift : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let C := (L:ℝ)*B
  have hrem (s t : ℝ) : ‖z t-z s-(t-s) • field (z s)‖ ≤ C*‖t-s‖^2 := by
    have hfield := (smooth_field.continuous.continuousAt (x := z s)).tendsto.comp (atTime s)
    apply le_of_tendsto (((atTime t).sub (atTime s)).sub
      (hfield.const_smul (t-s))).norm
    filter_upwards [hlift (windows s t)] with n hwin
    exact euler_remainder (le_max_left _ _) hL hb' (fun r _ => box n r) hwin
  refine ⟨z, ?_, fun t => ⟨(hA t).mem_of_tendsto (atTime t) (hlift (constraints t)), hz t⟩⟩
  intro s
  rw [hasDerivAt_iff_tendsto]
  have hzero : Tendsto (fun t : ℝ => C*‖t-s‖) (𝓝 s) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 s)).sub_const s).norm.const_mul C
  apply squeeze_zero (fun t => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) _ hzero
  intro t
  by_cases he : t = s
  · simp [he]
  have hp : 0 < ‖t-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [inv_mul_eq_div, div_le_iff₀ hp]
  simpa [pow_two, mul_assoc] using hrem s t

noncomputable section

theorem solution_shift_windows (X : ℕ → ℝ → State) (T : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (hx : ∀ n, ForwardSolution (X n)) (s t : ℝ) :
    ∀ᶠ n in atTop, ∀ r ∈ uIcc s t,
      HasDerivAt (fun v => X n (max 0 (T n+v)))
        (field (X n (max 0 (T n+r)))) r := by
  filter_upwards [hT.eventually_gt_atTop (-(min s t))] with n hn
  intro r hr
  have hp : 0 < T n+r := by linarith [hr.1]
  rw [max_eq_right hp.le]
  have hh : HasDerivAt (fun v : ℝ => T n + v) 1 r := (hasDerivAt_id r).const_add (T n)
  have hd := (hasDerivAt_pi.mpr (hx n _ hp.le)).scomp r hh
  apply (by simpa [Function.comp_def] using hd :
    HasDerivAt (fun v => X n (T n+v)) (field (X n (T n+r))) r).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show -T n < r by linarith)] with v hv
  change -T n < v at hv
  rw [max_eq_right (by linarith : 0 ≤ T n+v)]

theorem first_exit {f : ℝ → ℝ} (hf : Continuous f) {r b : ℝ}
    (hb : 0 ≤ b) (hstart : f 0 ≤ r) (hfinish : r ≤ f b) :
    ∃ T ∈ Icc (0:ℝ) b, f T = r ∧ ∀ t ∈ Icc (0:ℝ) T, f t ≤ r := by
  let S := Icc (0:ℝ) b ∩ f ⁻¹' {r}
  have hn : S.Nonempty := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb hf.continuousOn ⟨hstart,hfinish⟩
    exact ⟨t,ht,he⟩
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨T,hT,hm⟩ := hc.exists_isLeast hn
  refine ⟨T,hT.1,hT.2,fun t ht => ?_⟩
  by_contra! h
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨hstart,h.le⟩
  have hu' : u ∈ S := ⟨⟨hu.1,hu.2.trans (ht.2.trans hT.1.2)⟩,he⟩
  have e := le_antisymm hu.2 (ht.2.trans (hm hu'))
  exact (ne_of_gt h) (e ▸ he)

/-- The source together with its single invader specifies the relative interior
of each connecting face. -/
def SourceFace (k : Fin 4) (z : State) := RelintFace (exitState k 0 1) z

theorem sourceFace_converges (k : Fin 4) {x : ℝ → State} (hx : ForwardSolution x)
    (hf : SourceFace k (x 0)) : Tendsto x atTop (𝓝 (cycleNode (k+1))) := by
  have hrel (t : ℝ) (ht : 0 ≤ t) := relint_preserved hx hf ht
  have easy (d : State) (he : ∀ i, 0 < exitState k 0 1 i ↔ 0 < d i)
      (t : ℝ) (ht : 0 ≤ t) : RelintFace d (x t) := fun i =>
    ⟨(hrel t ht i).1, (hrel t ht i).2.trans (he i)⟩
  fin_cases k
  · apply face1346_converges hx (easy weights1346 _)
    intro i; fin_cases i <;> norm_num [exitState,cycleNode,invader,weights1346]
  · apply face12346_converges hx (easy weights12346 _)
    intro i; fin_cases i <;> norm_num [exitState,cycleNode,invader,weights12346]
  · apply hard_face_from_initial hx
    constructor
    · have h := hf 2
      norm_num [exitState,cycleNode,invader] at h
      linarith
    · intro i hi
      apply (hf i).2.mpr
      fin_cases i <;> norm_num [exitState,cycleNode,invader] at *
  · apply face12356_converges hx (easy weights12356 _)
    intro i; fin_cases i <;> norm_num [exitState,cycleNode,invader,weights12356]

private theorem node_nonneg (k : Fin 4) : 0 ≤ cycleNode k := by
  intro i; fin_cases k <;> fin_cases i <;> norm_num [cycleNode]

private theorem node_invader_zero (k : Fin 4) : cycleNode k (invader k) = 0 := by
  fin_cases k <;> norm_num [cycleNode,invader]

private theorem sourceFace_seed (k : Fin 4) {ε : ℝ} (he : 0 < ε) :
    SourceFace k (exitState k 0 ε) := by
  intro i
  by_cases h : i = invader k
  · subst i; simp [exitState,node_invader_zero,he,he.le]
  · simpa [exitState,h] using (show (0:ℝ) ≤ cycleNode k i from node_nonneg k i)

private theorem seed_dist (k : Fin 4) {ε : ℝ} (he : 0 ≤ ε) :
    dist (exitState k 0 ε) (cycleNode k) ≤ ε := by
  apply (dist_pi_le_iff he).2
  intro i
  by_cases h : i = invader k <;> simp [exitState,h,abs_of_nonneg he, he]

private theorem resident_min (k : Fin 4) (i : Fin 6) (h : 0 < cycleNode k i) :
    1/4 ≤ cycleNode k i := by
  fin_cases k <;> fin_cases i <;> norm_num [cycleNode] at *

private theorem nodes_separated (k : Fin 4) : 1/2 < dist (cycleNode (k+1)) (cycleNode k) := by
  have hd := dist_le_pi_dist (cycleNode (k+1)) (cycleNode k) (invader k)
  fin_cases k <;> norm_num [cycleNode,invader,Real.dist_eq] at hd ⊢ <;> linarith

/-- A seed started in the single invading coordinate exits a small ball in
finite time. By taking progressively smaller seeds, that first exit can be
delayed for any prescribed time. -/
private theorem seeded_exits (k : Fin 4) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/8) :
    ∃ (X : ℕ → ℝ → State) (ε T : ℕ → ℝ),
      Tendsto T atTop atTop ∧ ∀ n, 0 < ε n ∧ X n 0 = exitState k 0 (ε n) ∧
      ForwardSolution (X n) ∧ (∀ t, 0 ≤ t → X n t ∈ Icc 0 (upperBox 50)) ∧
      0 ≤ T n ∧ dist (X n (T n)) (cycleNode k) = r ∧
      ∀ s ∈ Icc 0 (T n), dist (X n s) (cycleNode k) ≤ r := by
  obtain ⟨flow,K,hflow,hLip⟩ := box_flow 50 (by norm_num)
  let E := cycleNode k
  let ε := fun n : ℕ => (r/2) / Real.exp (K*(n:ℝ))
  have hp (n : ℕ) : 0 < ε n := div_pos (by positivity) (Real.exp_pos _)
  have hε (n : ℕ) : ε n ≤ r/2 := by
    apply div_le_self (by positivity) (Real.one_le_exp (by positivity))
  have hbox {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
      exitState k 0 a ∈ Icc 0 (upperBox 50) := by
    constructor <;> intro i <;> fin_cases k <;> fin_cases i <;>
      norm_num [exitState,cycleNode,invader,upperBox] <;> linarith
  have hzero : exitState k 0 0 = E := by funext i; simp [exitState,E]
  have hbE : E ∈ Icc 0 (upperBox 50) := hzero ▸ hbox (a:=0) le_rfl (by norm_num)
  have hE : ForwardSolution (fun _ => E) := by
    intro t _ i
    simpa [E,cycle_equilibria] using hasDerivAt_const t (E i)
  have hfix (t : ℝ) (ht : 0 ≤ t) : flow E t = E :=
    forward_unique (hflow E hbE).2.1 hE (hflow E hbE).1 ht
  let X := fun n => flow (exitState k 0 (ε n))
  have hX (n : ℕ) := hflow _ (hbox (hp n).le (by linarith [hε n]))
  have hexit (n : ℕ) : ∃ T ≥ 0, dist (X n T) E = r ∧
      (∀ s ∈ Icc 0 T, dist (X n s) E ≤ r) ∧ (n:ℝ) < T := by
    let f := fun t : ℝ => dist (X n (max 0 t)) E
    have cont : Continuous f := by
      have hc : ContinuousOn (X n) (Ici 0) := fun t ht =>
        (hasDerivAt_pi.mpr ((hX n).2.1 t ht)).continuousAt.continuousWithinAt
      exact (hc.comp_continuous (continuous_const.max continuous_id)
        (fun v => show (0:ℝ) ≤ max 0 v from le_max_left ..)).dist
        continuous_const
    have htarget := sourceFace_converges k (hX n).2.1 ((hX n).1.symm ▸ sourceFace_seed k (hp n))
    have hfar : ∀ᶠ t in atTop, r < dist (X n t) E :=
      (htarget.dist (tendsto_const_nhds (x:=E))).eventually (eventually_gt_nhds (by change r < dist _ (cycleNode k); linarith [nodes_separated k] :
        r < dist (cycleNode (k+1)) E))
    obtain ⟨b,hb,hb'⟩ := (hfar.and (eventually_ge_atTop (0:ℝ))).exists
    have hs : f 0 ≤ r := by
      change dist (X n (max 0 0)) E ≤ r
      simp only [max_self]
      rw [show X n 0 = _ from (hX n).1]
      linarith [seed_dist k (hp n).le,hε n]
    obtain ⟨T,hT,he,hd⟩ := first_exit cont hb' hs (by simpa [f,max_eq_right hb'] using hb.le)
    have hrad : dist (X n T) E = r := by simpa [f,max_eq_right hT.1] using he
    refine ⟨T,hT.1,hrad,fun s hs => ?_,?_⟩
    · simpa [f,max_eq_right hs.1] using hd s hs
    · by_contra! h
      have hgr := hLip (exitState k 0 (ε n)) E T hT.1
      rw [hfix T hT.1] at hgr
      have heq : ε n * Real.exp (K*(n:ℝ)) = r/2 := by
        dsimp [ε]; field_simp
      have he' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h K.coe_nonneg)
      have hle := mul_le_mul (seed_dist k (hp n).le) he' (Real.exp_pos _).le (hp n).le
      change dist (X n T) E ≤ _ at hgr
      linarith [hgr.trans hle]
  choose T hT he hd hn using hexit
  exact ⟨X,ε,T,tendsto_atTop_mono (fun n => (hn n).le) tendsto_natCast_atTop_atTop,
    fun n => ⟨hp n,(hX n).1,(hX n).2.1,(hX n).2.2,hT n,he n,hd n⟩⟩

/-- Each consecutive pair of the four saddles is joined by a complete orbit
in the relative interior of its prescribed connecting face. -/
theorem entire_cycle_edge (k : Fin 4) :
    ∃ z : ℝ → State, (∀ t, HasDerivAt z (field (z t)) t) ∧ (∀ t, SourceFace k (z t)) ∧
      Tendsto z atBot (𝓝 (cycleNode k)) ∧ Tendsto z atTop (𝓝 (cycleNode (k+1))) := by
  let E := cycleNode k
  let j := invader k
  have hr0 : 1 ≤ growth E j := by
    dsimp [E,j]; rw [cycle_invasion_rates]; fin_cases k <;> norm_num [cycleRates,invader]
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (invader_rate_near_source k)
  let r := min (ρ/2) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr' : r ≤ 1/8 := min_le_right ..
  have rate {y : State} (hy : dist y E ≤ r) : (1:ℝ)/2 ≤ growth y j := by
    have h := hsub (show y ∈ Metric.ball E ρ by
      change dist y E < ρ
      linarith [min_le_left (ρ/2) (1/8:ℝ)])
    linarith [h.1]
  obtain ⟨X,ε,T,hT,hX⟩ := seeded_exits k r hr hr'
  have hx (n : ℕ) := (hX n).2.2.1
  have htime (n : ℕ) := (hX n).2.2.2.2.1
  have hrad (n : ℕ) := (hX n).2.2.2.2.2.1
  have hnear (n : ℕ) := (hX n).2.2.2.2.2.2
  have hpos (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : 0 < X n s j := by
    apply (forward_support (hx n) j hs).2.mpr
    rw [(hX n).2.1]; simpa [exitState,j,node_invader_zero] using (hX n).1
  have habsent (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (i : Fin 6) (hi : i ≠ j) (hi' : E i = 0) :
      X n s i = 0 := by
    apply (forward_support (hx n) i hs).1.mpr
    rw [(hX n).2.1]
    simp [exitState,show i ≠ invader k from hi,show cycleNode k i = 0 from hi']
  have hres (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T n)) :
      dist (X n t) E ≤ 4000000 * X n t j :=
    seed_distance_control k (hx n) (hX n).1 (hX n).2.1
      (fun s hs => (hnear n s hs).trans (by linarith)) (fun s hs => rate (hnear n s hs)) t ht
  have hdec (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T n)) :
      X n t j ≤ r * Real.exp (-(1/2:ℝ)*(T n-t)) := by
    have hd := invader_before_exit (rateMin := (1:ℝ)/2)
      (fun s (hs : s ∈ Icc 0 (T n)) => hx n s hs.1 j)
      (fun s hs => hpos n s hs.1) (fun s hs => by
        change _ ≤ X n s j * growth (X n s) j
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (rate (hnear n s hs)) (hpos n s hs.1).le) ht
    have hc := dist_le_pi_dist (X n (T n)) E j
    rw [hrad n] at hc
    have he : E j = 0 := node_invader_zero k
    rw [he, Real.dist_eq,sub_zero,abs_of_pos (hpos n _ (htime n))] at hc
    exact hd.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  let H : Set State := ⋂ (i : Fin 6) (_ : i ≠ j ∧ E i = 0), {p | p i = 0}
  let A := fun t : ℝ => (H ∩ ⋂ (_ : t ≤ 0),
    (Metric.closedBall E r ∩ {p : State | dist p E ≤ 4000000*p j}) ∩
      Metric.closedBall E (4000000*r*Real.exp (t/2))) ∩
    ⋂ (_ : t = 0), Metric.sphere E r
  have hclosed (t : ℝ) : IsClosed (A t) := by
    refine IsClosed.inter (IsClosed.inter ?_ (isClosed_iInter fun _ => ?_))
      (isClosed_iInter fun _ => Metric.isClosed_sphere)
    · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    · exact (Metric.isClosed_closedBall.inter
        (isClosed_le (continuous_id.dist continuous_const) (continuous_const.mul (continuous_apply j)))).inter
          Metric.isClosed_closedBall
  let shifted := fun n t => X n (max 0 (T n+t))
  have hcon (t : ℝ) : ∀ᶠ n in atTop, shifted n t ∈ A t := by
    filter_upwards [hT.eventually_gt_atTop (-t)] with n hn
    have ht : 0 ≤ T n + t := by linarith
    simp only [shifted,max_eq_right ht,A,H,mem_inter_iff,mem_iInter,mem_ofPred_eq,
      Metric.mem_closedBall, Metric.mem_sphere]
    refine ⟨⟨fun i hi => habsent n _ ht i hi.1 hi.2, fun ht' => ?_⟩, fun e => ?_⟩
    · have hh : T n+t ∈ Icc 0 (T n) := ⟨ht, by linarith⟩
      refine ⟨⟨hnear n _ hh,hres n _ hh⟩,?_⟩
      have hh' := hdec n _ hh
      rw [show -(1/2:ℝ)*(T n-(T n+t)) = t/2 by ring] at hh'
      linarith [hres n _ hh,mul_assoc (4000000:ℝ) r (Real.exp (t/2))]
    · simpa [e] using hrad n
  obtain ⟨z,hz,hm⟩ := compact_shifted_trajectories shifted (Icc 0 (upperBox 50))
    isCompact_Icc (convex_Icc ..)
    (fun n t => (hX n).2.2.2.1 _ (le_max_left ..))
    (solution_shift_windows X T hT hx) A hclosed hcon
  have hfwd : ForwardSolution z := fun t _ => hasDerivAt_pi.mp (hz t)
  have her (t : ℝ) (ht : t ≤ 0) := mem_iInter.mp (hm t).1.1.2 ht
  have hrad0 : dist (z 0) E = r := mem_iInter.mp (hm 0).1.2 rfl
  have hf0 : SourceFace k (z 0) := by
    intro i
    refine ⟨(hm 0).2.1 i,?_⟩
    by_cases h : i = j
    · subst i
      have h := (her 0 le_rfl).1.2
      change dist (z 0) E ≤ 4000000*z 0 j at h
      rw [hrad0] at h
      simp [exitState,j,node_invader_zero]
      linarith
    · by_cases hi : E i = 0
      · have he : z 0 i = 0 := mem_iInter.mp (mem_iInter.mp (hm 0).1.1.1 i) ⟨h,hi⟩
        simp [exitState,show i ≠ invader k from h,show cycleNode k i = 0 from hi,he]
      · have hp : 0 < E i := lt_of_le_of_ne (node_nonneg k i) (Ne.symm hi)
        have hm := resident_min k i hp
        have hd := dist_le_pi_dist (z 0) E i
        rw [hrad0,Real.dist_eq,abs_le] at hd
        have hpz : 0 < z 0 i := by linarith
        simp [exitState,show i ≠ invader k from h,hpz,show 0 < cycleNode k i from hp]
  have hall (t : ℝ) : SourceFace k (z t) := by
    rcases le_total 0 t with ht | ht
    · exact relint_preserved hfwd hf0 ht
    · let y := fun s : ℝ => z (t+s)
      have hy : ForwardSolution y := by
        intro s _
        apply hasDerivAt_pi.mp
        have hh : HasDerivAt (fun v : ℝ => t+v) 1 s := (hasDerivAt_id s).const_add t
        simpa [y,Function.comp_def] using (hz (t+s)).scomp s hh
      intro i
      have hs := (forward_support hy i (neg_nonneg.mpr ht)).2
      simp [y] at hs
      exact ⟨(hm t).2.1 i,hs.symm.trans (hf0 i).2⟩
  refine ⟨z,hz,hall,?_,sourceFace_converges k hfwd hf0⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun t : ℝ => Real.exp (t/2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num))
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _
    (by simpa using he.const_mul (4000000*r))
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht using (her t ht).2

end
end Maths.Counterexample

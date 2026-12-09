import Maths.LotkaVolterraObstructions.CaptureFlow
import Maths.LotkaVolterraObstructions.NodeRigidity

namespace RelayChain.NodeCapture
open Family Set Filter Topology Metric
noncomputable section

abbrev entrant {m : ℕ} (k : Fin 4) : Species m := .inl (invader k)

private theorem negative_past_zero {u g : ℝ → ℝ} {M c : ℝ} (hc : 0<c)
    (ode : ∀ t ≤ 0, HasDerivAt u (u t*g t) t)
    (hn : ∀ t ≤ 0, 0 ≤ u t) (hu : ∀ t ≤ 0, u t ≤ M)
    (hg : ∀ t ≤ 0, g t ≤ -c) : ∀ t ≤ 0, u t = 0 := by
  let v := fun t => u t * Real.exp (c*t)
  have vd (t : ℝ) (ht : t ≤ 0) : HasDerivAt v (u t*Real.exp (c*t)*(g t+c)) t := by
    convert (ode t ht).mul (((hasDerivAt_id t).const_mul c).exp) using 1
    · rfl
    · simp only [id_eq,mul_one]; ring
  have dec : AntitoneOn v (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic (0:ℝ))
      (fun t ht => (vd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (vd t (interior_subset (s:=Iic 0) ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht0 : t ≤ 0 := interior_subset (s:=Iic 0) ht
    rw [(vd t ht0).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hn t ht0) (Real.exp_pos _).le) (by linarith [hg t ht0])
  have lim : Tendsto v atBot (𝓝 0) := by
    apply squeeze_zero' ((eventually_le_atBot (0:ℝ)).mono (fun t ht => mul_nonneg (hn t ht) (Real.exp_pos _).le))
      ((eventually_le_atBot (0:ℝ)).mono (fun t ht => mul_le_mul_of_nonneg_right (hu t ht) (Real.exp_pos _).le))
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hc).2 tendsto_id)).const_mul M
  intro t ht
  have bound : v t ≤ 0 := ge_of_tendsto lim ((eventually_le_atBot t).mono (fun s hs => dec (hs.trans ht) ht hs))
  exact le_antisymm (nonpos_of_mul_nonpos_left bound (Real.exp_pos _)) (hn t ht)

private def good {m : ℕ} (k : Fin 4) (z : Orthant m) : Prop :=
  (∀ i, node m k i / 2 ≤ z.val i) ∧ (1/2 : ℝ) ≤ rate z.val (entrant k) ∧
    ∀ i, node m k i = 0 → i ≠ entrant k → rate z.val i ≤ -(1/2)

private theorem radius (m : ℕ) (k : Fin 4) :
    ∃ R > (0:ℝ), ∀ z ∈ closedBall (center m k) R, good k z := by
  let p := center m k
  have res : ∀ᶠ z : Orthant m in 𝓝 p, ∀ j, node m k j/2 ≤ z.val j := by
    rw [Filter.eventually_all]
    intro j
    by_cases h : 0 < node m k j
    · have hc : Continuous (fun z : Orthant m => z.val j) := (continuous_apply j).comp continuous_subtype_val
      exact ((tendsto_order.mp (hc.continuousAt (x:=p))).1 _ (by change node m k j/2 < node m k j; linarith)).mono (fun _ hh => hh.le)
    · exact .of_forall (fun z => (by linarith : node m k j/2 ≤ 0).trans (z.2 j))
  have rateCont (j : Species m) : Continuous (fun z : Orthant m => rate z.val j) := (smooth_rate m j).continuous.comp continuous_subtype_val
  have ri : 1/2 < rate p.val (entrant k) := by
    fin_cases k <;> norm_num [p,center,entrant,invader,node_rate,invasionTable]
  have grows := ((tendsto_order.mp ((rateCont (entrant k)).continuousAt (x:=p))).1 _ ri).mono (fun _ h => h.le)
  have dies : ∀ᶠ z : Orthant m in 𝓝 p, ∀ i, node m k i=0 → i ≠ entrant k → rate z.val i ≤ -(1/2) := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : node m k i = 0 ∧ i ≠ entrant k
    · have neg : rate p.val i < -(1/2) := by
        obtain ⟨hz,ne⟩ := h
        cases i with
        | inr j => exact ((node_relay_pos m k j).ne' hz).elim
        | inl j =>
          change rate (node m k) (.inl j) < -(1/2)
          rw [node_rate]
          fin_cases k <;> fin_cases j <;> norm_num [entrant,invader,invasionTable,node,lift,nodeCore] at *
      exact ((tendsto_order.mp ((rateCont i).continuousAt (x:=p))).2 _ neg).mono (fun _ hz _ _ => hz.le)
    · exact .of_forall (fun _ e n => (h ⟨e,n⟩).elim)
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhds_iff.mp (res.and (grows.and dies))
  refine ⟨δ/2,half_pos hδ,fun z hz => @inside z (show dist z p < δ from (show dist z p ≤ δ/2 from hz).trans_lt (half_lt_self hδ))⟩

theorem entire_evolution {m : ℕ} {x : ℝ → Orthant m}
    (ode : ∀ t, HasDerivAt (fun s => (x s).val) (field (x t).val) t) : Evolution x := by
  intro t s hs
  apply Subtype.ext
  rw [flow_val hs]
  apply BoxFlow.forward_unique field (smooth_field m) (x:=fun u => (x (t+u)).val) _ (orbit_sol _) _ hs
  · intro u _
    have plus : HasDerivAt (fun v : ℝ => t+v) 1 u := by simpa using (hasDerivAt_id u).const_add t
    simpa [Function.comp_def] using (ode (t+u)).scomp u plus
  · simp [orbit_zero]

theorem entire_support {m : ℕ} {x : ℝ → Orthant m} (rel : Evolution x) (t : ℝ) (i : Species m) :
    ((x t).val i=0 ↔ (x 0).val i=0) ∧ (0<(x t).val i ↔ 0<(x 0).val i) := by
  rcases le_total (0:ℝ) t with ht|ht
  · simpa [← rel 0 t ht] using flow_support (x 0) t ht i
  · have eqn := rel t (-t) (neg_nonneg.mpr ht)
    rw [add_neg_cancel] at eqn
    have h := flow_support (x t) (-t) (neg_nonneg.mpr ht) i
    rw [← eqn] at h
    exact ⟨h.1.symm,h.2.symm⟩

private theorem coord_upper {m : ℕ} {k : Fin 4} {z : Orthant m} {R : ℝ}
    (hz : z ∈ closedBall (center m k) R) (i : Species m) : z.val i ≤ node m k i + R := by
  have h : dist (z.val i) (node m k i) ≤ R := (dist_le_pi_dist z.val (node m k) i).trans hz
  rw [Real.dist_eq,abs_le] at h
  linarith [h.2]

private theorem absent_zero {m : ℕ} {k : Fin 4} {x : ℝ → Orthant m} {R : ℝ}
    (area : ∀ z ∈ closedBall (center m k) R, good k z) (rel : Evolution x)
    (past : ∀ t ≤ 0, x t ∈ closedBall (center m k) R) :
    ∀ t i, node m k i = 0 → i ≠ entrant k → (x t).val i = 0 := by
  intro t i ha hi
  have hz := negative_past_zero (c := 1/2) (by norm_num)
    (fun s _ => hasDerivAt_pi.mp (Branch.complete_deriv rel s) i) (fun s _ => (x s).2 i)
    (fun s hs => coord_upper (past s hs) i) (fun s hs => (area _ (past s hs)).2.2 i ha hi)
  exact (entire_support rel t i).1.mpr (hz 0 le_rfl)

private theorem resident_only {m : ℕ} {k : Fin 4} {x : ℝ → Orthant m} {R : ℝ}
    (area : ∀ z ∈ closedBall (center m k) R, good k z) (rel : Evolution x)
    (past : ∀ t ≤ 0, x t ∈ closedBall (center m k) R) (inv0 : (x 0).val (entrant k)=0) : x 0=center m k := by
  classical
  let A := Finset.univ.filter (fun i => node m k i=0)
  have cert := NodeRigidity.node_rigid m k A (fun i hi => by simp [A,hi])
  apply Subtype.ext
  refine cert _ (Branch.complete_deriv rel) ⟨fun i => node m k i+R,fun t ht => ⟨(x t).2,coord_upper (past t ht)⟩⟩ ?_
    (fun t ht => (area _ (past t ht)).1)
  intro t ht i hi
  by_cases eqn : i=entrant k
  · subst i; exact (entire_support rel t _).1.mpr inv0
  · exact absent_zero area rel past t i (Finset.mem_filter.mp hi).2 eqn

private theorem all_confined_fixed {m : ℕ} {k : Fin 4} {x : ℝ → Orthant m} {R : ℝ}
    (area : ∀ z ∈ closedBall (center m k) R, good k z) (rel : Evolution x)
    (bounded : ∀ t, x t ∈ closedBall (center m k) R) : x 0 = center m k := by
  let i : Species m := entrant k
  have hz := negative_past_zero (u:=fun t => (x (-t)).val i) (g:=fun t => -rate (x (-t)).val i) (c := 1/2) (by norm_num)
    (fun t _ => by
      have hd := (hasDerivAt_pi.mp (Branch.complete_deriv rel (-t)) i).scomp t (hasDerivAt_neg t)
      convert hd using 1 <;> simp [Function.comp_def,field])
    (fun t _ => (x (-t)).2 i) (fun t _ => coord_upper (bounded (-t)) i)
    (fun t _ => neg_le_neg (area _ (bounded (-t))).2.1)
  exact resident_only area rel (fun t _ => bounded t) (by simpa [i] using hz 0 le_rfl)


/-- Every orbit remaining in a sufficiently small open neighborhood of the
node converges to that node. All coordinates are allowed initially. -/
theorem forward_trapped_converges (m : ℕ) (k : Fin 4) :
    ∃ U : Set (Orthant m), IsOpen U ∧ center m k ∈ U ∧ ∀ z : Orthant m,
      (∀ t ≥ 0, flow t z ∈ U) → Tendsto (fun t => flow t z) atTop (𝓝 (center m k)) := by
  obtain ⟨R,hR,area⟩ := radius m k
  let p := center m k
  let K := closedBall p R
  refine ⟨ball p R,isOpen_ball,mem_ball_self hR,?_⟩
  intro z stay
  by_contra fail
  simp only [Metric.tendsto_nhds,eventually_atTop] at fail
  push Not at fail
  obtain ⟨ε,hε,bad⟩ := fail
  choose T ht hfar using fun n : ℕ => bad (n:ℝ)
  have lim := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  let A := fun t : ℝ => K ∩ ⋂ (_ : t=0), {z : Orthant m | ε ≤ dist z p}
  have closeA (t : ℝ) : IsClosed (A t) := isClosed_closedBall.inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have adm (t : ℝ) : ∀ᶠ n in atTop, flow (T n+t) z ∈ A t := by
    filter_upwards [lim.eventually_ge_atTop (-t)] with n hn
    refine ⟨ball_subset_closedBall (stay (T n+t) (by linarith)),?_⟩
    apply mem_iInter.mpr
    rintro rfl
    simpa [Set.mem_ofPred_eq] using hfar n
  obtain ⟨x,rel,all⟩ := compact_shift (z:=fun _ => z) lim (compact_ball p R)
    (fun _ t ht => ball_subset_closedBall (stay t ht)) A closeA adm
  have eqn := all_confined_fixed area rel (fun t => (all t).1)
  have far : ε ≤ dist (x 0) p := mem_iInter.mp (all 0).2 rfl
  simp [eqn,p,not_le_of_gt hε] at far

/-- Stability and a basin of attraction on the entire invader-deleted facet,
which includes points with additional zero coordinates. -/
theorem terminal_stable_and_attracts (m : ℕ) (k : Fin 4) :
    (∀ ε > (0:ℝ), ∃ V : Set (Orthant m), IsOpen V ∧ center m k ∈ V ∧
      ∀ z ∈ V, z.val (entrant k)=0 → ∀ t ≥ 0, dist (flow t z) (center m k) < ε) ∧
    ∃ V : Set (Orthant m), IsOpen V ∧ center m k ∈ V ∧
      ∀ z ∈ V, z.val (entrant k)=0 → Tendsto (fun t => flow t z) atTop (𝓝 (center m k)) := by
  obtain ⟨R,hR,area⟩ := radius m k
  let i : Species m := entrant k
  let D := {z : Orthant m | z.val i=0}
  have closed : IsClosed D := isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have invariant (z : Orthant m) (hz : z ∈ D) (t : ℝ) (ht : 0 ≤ t) : flow t z ∈ D :=
    ((flow_support z t ht i).1).mpr hz
  have stable (ε : ℝ) (he : 0 < ε) : ∃ V : Set (Orthant m), IsOpen V ∧ center m k ∈ V ∧
      ∀ z ∈ V, z.val i=0 → ∀ t ≥ 0, dist (flow t z) (center m k) < ε := by
    let r := min R (ε/2)
    have hr : 0 < r := lt_min hR (half_pos he)
    have hRr : r ≤ R := min_le_left ..
    obtain ⟨V,hV,src,options⟩ := stays_or_exit_on k hr closed invariant ∅ isOpen_empty (fun x rel inD past touch => by
      have eqn := resident_only area rel (fun t ht => (past t ht).trans hRr) (inD 0)
      exact (hr.ne' (by simpa [eqn] using touch.symm)).elim)
    refine ⟨V,hV,src,?_⟩
    intro z hz zero
    rcases options z hz zero with stays|⟨T,_,_,_,impossible⟩
    · exact fun t ht => (stays t ht).trans_lt ((min_le_right R (ε/2)).trans_lt (half_lt_self he))
    · exact impossible.elim
  refine ⟨stable,?_⟩
  obtain ⟨U,hU,hp,attract⟩ := forward_trapped_converges m k
  obtain ⟨ε,he,inside⟩ := Metric.isOpen_iff.mp hU _ hp
  obtain ⟨V,hV,src,stay⟩ := stable ε he
  exact ⟨V,hV,src,fun z hz zi => attract z (fun t ht => inside (stay z hz zi t ht))⟩

/-- A backward-confined complete orbit that actually exits from a node has
precisely the source-resident coordinates and the invading coordinate active,
and its negative-time limit is the node. -/
theorem backward_exit_data (m : ℕ) (k : Fin 4) :
    ∃ ρ > (0:ℝ), ∀ r, 0 < r → r ≤ ρ → ∀ x : ℝ → Orthant m, Evolution x →
      (∀ t ≤ 0, dist (x t) (center m k) ≤ r) → dist (x 0) (center m k) = r →
      Tendsto x atBot (𝓝 (center m k)) ∧ (∀ t, 0 < (x t).val (entrant k)) ∧
        ∀ t i, node m k i = 0 → i ≠ entrant k → (x t).val i = 0 := by
  obtain ⟨R,hR,area⟩ := radius m k
  refine ⟨R,hR,?_⟩
  intro r hr hrR x rel past touch
  have trapped (t : ℝ) (ht : t ≤ 0) : x t ∈ closedBall (center m k) R := (past t ht).trans hrR
  have pos : 0 < (x 0).val (entrant k) := by
    by_contra! h
    have eqn := resident_only area rel trapped (le_antisymm h ((x 0).2 _))
    exact hr.ne' (by simpa [eqn] using touch.symm)
  have abs := absent_zero area rel trapped
  refine ⟨?_,fun t => (entire_support rel t _).2.mpr pos,abs⟩
  let v := fun z : Orthant m => z.val (entrant k)
  have lim : Tendsto (v ∘ x) atBot (𝓝 0) := (FirstExit.invader_atBot (c := 1/2) (by norm_num)
    (fun t _ => hasDerivAt_pi.mp (Branch.complete_deriv rel t) (entrant k)) (fun t _ => (x t).2 _)
    (fun t ht => (area _ (trapped t ht)).2.1)).2
  exact FirstExit.past_limit_of_rigidity continuous_flow rel (compact_ball (center m k) R) trapped
    ((continuous_apply (entrant k)).comp continuous_subtype_val) lim
    (fun y bounded dynamics zero => resident_only area dynamics (fun t _ => bounded t) (zero 0))

end
end RelayChain.NodeCapture

#print axioms RelayChain.NodeCapture.terminal_stable_and_attracts
#print axioms RelayChain.NodeCapture.backward_exit_data

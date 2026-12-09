import Maths.LotkaVolterraObstructions.Branch

namespace RelayChain.Branch
open Family ThreeCore Set Filter Metric Topology
noncomputable section

private def kick {m : ℕ} (a : Orthant m) (i : Species m) (s : ℝ) : Orthant m :=
  ⟨Function.update a.val i (max 0 s), fun j => by
    by_cases h : j=i
    · subst j; simp
    · simpa [Function.update_of_ne h] using a.2 j⟩

private theorem continuous_kick {m : ℕ} (a : Orthant m) (i : Species m) : Continuous (kick a i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j; simpa [kick] using (continuous_const.max continuous_id : Continuous (fun s : ℝ => max 0 s))
  · simpa [kick,Function.update_of_ne h] using (continuous_const : Continuous (fun _ : ℝ => a.val j))

private theorem kick_zero {m : ℕ} {a : Orthant m} {i : Species m} (hi : a.val i = 0) : kick a i 0 = a := by
  apply Subtype.ext
  funext j
  by_cases h : j=i
  · subst j; simp [kick,hi]
  · simp [kick,Function.update_of_ne h]

private theorem kick_onFace {m : ℕ} {a : Orthant m} {i : Species m} {A : Finset (Species m)}
    (ha : OnFace a.val (insert i A)) (hi : i ∉ A) {s : ℝ} (hs : 0 < s) : OnFace (kick a i s).val A := by
  constructor
  · intro j hj
    have ne : j ≠ i := fun eq => hi (eq ▸ hj)
    simpa [kick,Function.update_of_ne ne] using ha.1 j (Finset.mem_insert_of_mem hj)
  · intro j hj
    by_cases eq : j=i
    · subst j; simpa [kick, max_eq_right hs.le] using hs
    · simpa [kick, Function.update_of_ne eq] using ha.2 j (by simp [eq,hj])

private def confinement {m : ℕ} (U : State m) (S : Finset (Species m)) : Set (Orthant m) :=
  {z | z.val ∈ Icc 0 U} ∩ {z | ∀ j ∈ S, z.val j = 0}

private theorem confinement_compact {m : ℕ} (U : State m) (S : Finset (Species m)) :
    IsCompact (confinement U S) := by
  have emb : Topology.IsClosedEmbedding (@Subtype.val (State m) (fun z => 0 ≤ z)) :=
    (isClosed_Ici (a := (0:State m))).isClosedEmbedding_subtypeVal
  apply (emb.isCompact_preimage (isCompact_Icc (a := (0:State m)) (b := U))).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const))

/-- The scalar invasion inequality and the positivity of all resident
coordinates continue to hold on one closed neighborhood of the source. -/
private theorem local_bounds {m : ℕ} (a : Orthant m) (i : Species m) (h : 0 < rate a.val i)
    {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ r < d ∧ ∀ z : Orthant m, dist z a ≤ r →
      rate a.val i / 2 ≤ rate z.val i ∧ ∀ j, a.val j/2 ≤ z.val j := by
  have e1 : ∀ᶠ z : Orthant m in 𝓝 a, rate a.val i/2 < rate z.val i :=
    (tendsto_order.mp (((smooth_rate m i).continuous.comp continuous_subtype_val).continuousAt (x:=a))).1 _ (by dsimp; linarith)
  have e2 : ∀ᶠ z : Orthant m in 𝓝 a, ∀ j, a.val j/2 ≤ z.val j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hp : 0 < a.val j
    · exact ((tendsto_order.mp (((continuous_apply j).comp continuous_subtype_val).continuousAt (x:=a))).1 _ (by linarith : a.val j/2 < a.val j)).mono (fun _ hz => hz.le)
    · exact .of_forall (fun z => (by linarith : a.val j/2 ≤ 0).trans (z.2 j))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (e1.and e2)
  refine ⟨min δ d/2,by positivity,by linarith [min_le_right δ d],?_⟩
  intro z hz
  have hh := @hball z (show z ∈ Metric.ball a δ from lt_of_le_of_lt hz (by linarith [min_le_left δ d,lt_min hδ hd]))
  exact ⟨hh.1.le,hh.2⟩

/-- A one-coordinate perturbation of a boundary node reaches the target
from arbitrarily close to the source, in a common compact invariant face. -/
private theorem escapes {m : ℕ} (a b : Orthant m) (i : Species m) (S : Finset (Species m))
    (src : OnFace a.val (insert i S)) (hi : i ∉ S)
    (endpoint : ∀ x : ℝ → State m, Solution x → OnFace (x 0) S → Tendsto x atTop (𝓝 b.val))
    {r : ℝ} (hr : r < dist b a) :
    ∃ U : State m, ∀ V ∈ 𝓝 a, ∃ z ∈ V, (∀ t ≥ 0, flow t z ∈ confinement U S) ∧
      ∃ t ≥ 0, r ≤ dist (flow t z) a := by
  let B := max 3 (‖a.val‖+1)
  refine ⟨upper m B,?_⟩
  intro V hV
  have eq0 := kick_zero (src.1 i (Finset.mem_insert_self ..))
  have near : Tendsto (kick a i) (𝓝[>] 0) (𝓝 a) := by
    have h : Tendsto (kick a i) (𝓝[>] 0) (𝓝 (kick a i 0)) := (continuous_kick a i).continuousAt.continuousWithinAt
    rwa [eq0] at h
  have ev := near.eventually (inter_mem hV (Metric.ball_mem_nhds a (show (0:ℝ)<1 by norm_num)))
  obtain ⟨s,⟨hsV,hsball⟩, hpos⟩ := (ev.and self_mem_nhdsWithin).exists
  let z := kick a i s
  have hface : OnFace z.val S := kick_onFace src hi hpos
  have hb : max 3 ‖z.val‖ ≤ B := by
    apply max_le (le_max_left ..)
    apply le_trans _ (le_max_right ..)
    have hv : dist z.val a.val < 1 := hsball
    rw [dist_eq_norm] at hv
    linarith [norm_sub_norm_le z.val a.val]
  refine ⟨z,hsV,?_,?_⟩
  · intro t ht
    have box := orbit_box z ht
    refine ⟨?_,fun j hj => ?_⟩
    · change (flow t z).val ∈ Icc 0 (upper m B)
      rw [flow_val ht]
      exact ⟨box.1,box.2.trans (upper_mono hb)⟩
    · exact ((flow_support z t ht j).1).2 (hface.1 j hj)
  · have target := endpoint (orbit z) (orbit_sol z) (by simpa [orbit_zero] using hface)
    have lim : Tendsto (fun t => flow t z) atTop (𝓝 b) := by
      apply tendsto_subtype_rng.mpr
      apply target.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (flow_val ht z).symm
    obtain ⟨t,ht,hfar⟩ := ((eventually_ge_atTop (0:ℝ)).and ((tendsto_order.mp (lim.dist (tendsto_const_nhds (x:=a)))).1 _ hr)).exists
    exact ⟨t,ht,hfar.le⟩


/-- One resident-rigidity estimate, a positive invasion rate, and attraction
within the connecting face suffice for an all-real heteroclinic orbit of the
actual relay equations. The proof obtains the invading orbit by first exit. -/
theorem face_orbit_of_rigidity {m : ℕ} (a b : Orthant m) {i : Species m} {S : Finset (Species m)}
    (different : b ≠ a) (fixed_a : field a.val = 0)
    (src : OnFace a.val (insert i S)) (hi : i ∉ S)
    (invasion : 0 < rate a.val i) (rigid : ResidentRigid a.val (insert i S))
    (endpoint : ∀ x : ℝ → State m, Solution x → OnFace (x 0) S → Tendsto x atTop (𝓝 b.val)) :
    ∃ x : ℝ → Orthant m, (∀ t, ∀ s ≥ 0, x (t+s) = flow s (x t)) ∧
      (∀ t, OnFace (x t).val S) ∧ Tendsto x atBot (𝓝 a) ∧ Tendsto x atTop (𝓝 b) := by
  obtain ⟨r,hr,hd,good⟩ := local_bounds a i invasion (dist_pos.mpr different)
  obtain ⟨U,escaping⟩ := escapes a b i S src hi endpoint hd
  have compact := confinement_compact U S
  obtain ⟨x,hK,rel,touch,before⟩ := FirstExit.compact_first_exit continuous_flow
    (fun s hs t ht z => flow_add hs ht z) (fixed a fixed_a) hr compact escaping
  let N := confinement U S ∩ Metric.closedBall a r
  have cN : IsCompact N := compact.inter_right isClosed_closedBall
  have inN (t : ℝ) (ht : t ≤ 0) : x t ∈ N := ⟨hK t,before t ht⟩
  let v := fun z : Orthant m => z.val i
  have inv0 : Tendsto (v ∘ x) atBot (𝓝 0) := (FirstExit.invader_atBot (half_pos invasion)
    (fun t _ => hasDerivAt_pi.mp (complete_deriv rel t) i)
    (fun t _ => (x t).2 i) (fun t ht => (good _ (before t ht)).1)).2
  have rigidOn (y : ℝ → Orthant m)
      (dynamics : ∀ t, ∀ s ≥ 0, y (t+s) = flow s (y t))
      (confined : ∀ t ≤ 0, y t ∈ N) (absent : ∀ t ≤ 0, v (y t) = 0) : y 0 = a := by
    apply Subtype.ext
    apply rigid (fun t => (y t).val) (complete_deriv dynamics)
    · exact ⟨U,fun t ht => (confined t ht).1.1⟩
    · intro t ht j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact absent t ht
      · exact (confined t ht).1.2 j hj
    · exact fun t ht => (good _ (confined t ht).2).2
  have past : Tendsto x atBot (𝓝 a) := FirstExit.past_limit_of_rigidity continuous_flow rel cN inN
    ((continuous_apply i).comp continuous_subtype_val) inv0
    (fun y bounds dynamics absent => rigidOn y dynamics (fun t _ => bounds t) (fun t _ => absent t))
  have enters : 0 < v (x 0) := by
    by_contra! hn
    have hz : v (x 0) = 0 := le_antisymm hn ((x 0).2 i)
    have eq := rigidOn x rel inN (fun t ht => by
      apply ((flow_support (x t) (-t) (neg_nonneg.mpr ht) i).1).mp
      have bridge := rel t (-t) (neg_nonneg.mpr ht)
      rw [add_neg_cancel] at bridge
      rw [← bridge]
      exact hz)
    exact hr.ne' (by simpa [eq] using touch.symm)
  have face : OnFace (x 0).val S := by
    refine ⟨(hK 0).2,?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j; exact enters
    · have h := src.2 j (by simp [eq,hj])
      exact (half_pos h).trans_le ((good _ (before 0 le_rfl)).2 j)
  refine ⟨x,rel,?_,past,tendsto_subtype_rng.mpr (endpoint _ (fun t _ => complete_deriv rel t) face)⟩
  intro t
  refine ⟨(hK t).2,?_⟩
  intro j hj
  by_cases ht : 0 ≤ t
  · have h := (flow_support (x 0) t ht j).2.mpr (face.2 j hj)
    rw [← rel 0 t ht, zero_add] at h
    exact h
  · have ht' : 0 ≤ -t := by linarith
    apply (flow_support (x t) (-t) ht' j).2.mp
    rw [← rel t (-t) ht', add_neg_cancel]
    exact face.2 j hj

theorem connection_of_rigidity {m : ℕ} (a b : Orthant m) {i : Species m} {S : Finset (Species m)}
    (different : b ≠ a) (fixed_a : field a.val = 0)
    (src : OnFace a.val (insert i S)) (hi : i ∉ S) (hS : S.Nonempty)
    (invasion : 0 < rate a.val i) (rigid : ResidentRigid a.val (insert i S))
    (endpoint : ∀ x : ℝ → State m, Solution x → OnFace (x 0) S → Tendsto x atTop (𝓝 b.val)) :
    BoundaryConnection a.val b.val := by
  obtain ⟨x,rel,hface,hpast,hfuture⟩ :=
    face_orbit_of_rigidity a b different fixed_a src hi invasion rigid endpoint
  obtain ⟨j,hj⟩ := hS
  exact ⟨fun t => (x t).val,complete_deriv rel,
    fun t => ⟨(x t).2,j,(hface t).1 j hj⟩,tendsto_subtype_rng.mp hpast,tendsto_subtype_rng.mp hfuture⟩

end
end RelayChain.Branch

#print axioms RelayChain.Branch.connection_of_rigidity

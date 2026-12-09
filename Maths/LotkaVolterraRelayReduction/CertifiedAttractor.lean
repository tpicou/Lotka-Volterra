import Maths.LotkaVolterraRelayReduction.FacetDynamics
import Maths.LotkaVolterraRelayReduction.CompactCapture
import Maths.LotkaVolterraRelayReduction.CharacteristicAttraction

namespace Maths.LotkaVolterraRelayReduction.CertifiedCycle
open Set Filter Topology Function CertifiedFace RelayChain.BoxFlow Maths.Counterexample
open scoped BoundedContinuousFunction
noncomputable section
variable {n m k : ℕ} [NeZero n] [NeZero k]

theorem closure_edges_inside {X κ : Type*} [MetricSpace X] [CompactSpace X] [Finite κ]
    (e : κ → ℝ → X) (cont : ∀ a, Continuous (e a)) (p : κ → X) (next : κ → κ)
    (past : ∀ a, Tendsto (e a) atBot (𝓝 (p a)))
    (future : ∀ a, Tendsto (e a) atTop (𝓝 (p (next a))))
    {O : Set X} (op : IsOpen O) (nodes : ∀ a, p a ∈ O) (edges : ∀ a t, e a t ∈ O) :
    closure (⋃ a, range (e a)) ⊆ O := by
  have cover (a : κ) : ∃ K : Set X, IsCompact K ∧ range (e a) ⊆ K ∧ K ⊆ O := by
    obtain ⟨A,hA,na,ao⟩ := exists_compact_subset op (nodes a)
    obtain ⟨B,hB,nb,bo⟩ := exists_compact_subset op (nodes (next a))
    obtain ⟨l,hl⟩ := eventually_atBot.mp ((past a).eventually (isOpen_interior.mem_nhds na))
    obtain ⟨r,hr⟩ := eventually_atTop.mp ((future a).eventually (isOpen_interior.mem_nhds nb))
    refine ⟨(A ∪ e a '' Icc l r) ∪ B,(hA.union (isCompact_Icc.image (cont a))).union hB,?_,
      union_subset (union_subset ao (fun _ ⟨t,_,eq⟩ => eq ▸ edges a t)) bo⟩
    rintro _ ⟨t,rfl⟩
    by_cases h : t ≤ l
    · exact Or.inl (Or.inl (interior_subset (hl t h)))
    by_cases h' : r ≤ t
    · exact Or.inr (interior_subset (hr t h'))
    exact Or.inl (Or.inr ⟨t,⟨le_of_not_ge h,le_of_not_ge h'⟩,rfl⟩)
  choose K compact inside sub using cover
  exact (closure_minimal (iUnion_mono inside) (isCompact_iUnion compact).isClosed).trans (iUnion_subset sub)

namespace Geometry
variable (C : Packet n m k) (G : Geometry n k)

/-- The previously specified cycle has an attracting neighborhood for the
actual ambient LV flow. Each finite-time support and both limits are explicit. -/
def IsAttractor (M : Model (G.ambient C).field (G.ambient C).upper) : Prop :=
  ∃ p : Fin k → Space C G, (∀ a i, (p a).val i = (C.node a i : ℝ)) ∧
  ∃ e : Fin k → ℝ → Space C G, (∀ a, Evolution M (e a)) ∧
    (∀ a t i, 0 < (e a t).val i ↔ ∃ j, (C.face a).order j = i) ∧
    (∀ a, Tendsto (e a) atBot (𝓝 (p a))) ∧
    (∀ a, Tendsto (e a) atTop (𝓝 (p (a+1)))) ∧
    CharacteristicAttraction.CycleStable (fun z t => M.flow t z) (closure (⋃ a, range (e a)))

variable {C G}

private theorem open_allowed : IsOpen {z : Space C G | G.allowed C (fun i => 0 < z.val i)} := by
  have op (j : Fin n) : IsOpen {z : Space C G | 0 < z.val j} :=
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtype_val)
  have sub (a : Fin k) (b : Fin m) : IsOpen {z : Space C G | ∀ i ≠ b, 0 < z.val ((C.face a).order i)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => op _
  unfold allowed
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro d
  by_cases h : G.covers C d
  · simp only [h,true_and]
    exact (op d).union ((sub _ _).union (sub _ _))
  · simpa [h] using op d

/-- A finite facet cover and signed rational certificates suffice for genuine
asymptotic stability of the heteroclinic cycle in the ambient invariant box. -/
theorem attracts_of_conditions (fit : C.Fits) (valid : ∀ a, (C.face a).Conditions) (geo : G.Valid C)
    (M : Model (G.ambient C).field (G.ambient C).upper) : G.IsAttractor C M := by
  classical
  let D := G.ambient C
  let N := fun a => Classical.choice ((C.face a).data.model_of_caps (valid a).1.caps)
  choose path law pos start finish using fun a => (C.face a).source.connection_of_conditions
    (valid a).2.1 (valid a).1 (C.face a).target (valid a).2.2 (N a)
  let e := fun a t => lift fit geo (path a t)
  let p := fun a => lift fit geo ((C.face a).source.base (valid a).2.1)
  have pval (a i) : (p a).val i = (C.node a i : ℝ) := by
    change extend _ (fun j => ((C.face a).source.source.node j : ℝ)) i = _
    rw [extend_cast,(fit.1 a).2.2.2.1]
  have lawE (a : Fin k) : Evolution M (e a) := lift_law fit geo M (N a) (path a) (law a)
  have cont (a : Fin k) : Continuous (e a) :=
    (continuous_iff_continuousAt.mpr fun t => (evolution_deriv M (lawE a) t).continuousAt).subtype_mk _
  have supp (a t i) : 0 < (e a t).val i ↔ ∃ j, (C.face a).order j = i := by
    by_cases mem : ∃ j, (C.face a).order j = i
    · obtain ⟨j,rfl⟩ := mem
      change 0 < extend _ _ _ ↔ _
      rw [extend_at (inj fit a)]; exact iff_of_true (pos a t j) ⟨j,rfl⟩
    · have zero : (e a t).val i = 0 := extend_off _ (fun j h => mem ⟨j,h⟩)
      simp [zero,mem]
  have src (a : Fin k) : Tendsto (e a) atBot (𝓝 (p a)) :=
    (continuous_lift fit geo a).continuousAt.tendsto.comp (start a)
  have dst (a : Fin k) : Tendsto (e a) atTop (𝓝 (p (a+1))) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    rw [pval,← (fit.1 a).2.2.2.2.1 i,← extend_cast]
    by_cases mem : ∃ j, (C.face a).order j = i
    · obtain ⟨j,rfl⟩ := mem
      simpa [e,lift,extend_at (inj fit a),Sink.point] using tendsto_pi_nhds.mp (finish a) j
    · have off := fun (z : Fin m → ℝ) => extend_off (order:=(C.face a).order) z (fun j h => mem ⟨j,h⟩)
      simpa [e,lift,off] using (tendsto_const_nhds (f:=atTop (α:=ℝ)) (x:=(0:ℝ)))
  refine ⟨p,pval,e,lawE,supp,src,dst,?_⟩
  let cycle := closure (⋃ a, range (e a))
  let H : Set (Space C G) := {z | ∃ i, z.val i = 0}
  let U : Set (Space C G) := {z | G.allowed C (fun i => 0 < z.val i)}
  have cu : cycle ⊆ U := by
    apply closure_edges_inside e cont p (fun a => a+1) src dst open_allowed
    · intro a
      change G.allowed C (fun i => 0 < (p a).val i)
      simp_rw [pval,Rat.cast_pos]; exact geo.2.2.2 a
    · intro a t
      change G.allowed C (fun i => 0 < (e a t).val i)
      simp_rw [supp]; exact geo.2.2.1 a
  obtain ⟨K,compact,neigh,sub⟩ := exists_compact_between isClosed_closure.isCompact open_allowed cu
  have np (a : Fin k) : p a ∈ cycle := mem_closure_of_tendsto (src a)
    (.of_forall fun t => mem_iUnion.mpr ⟨a,t,rfl⟩)
  have closedH : IsClosed H := by
    change IsClosed {z : Space C G | ∃ i, z.val i = 0}
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have preserve (s : ℝ) (hs : 0 ≤ s) : MapsTo (M.flow s) H H := by
    rintro z ⟨i,zero⟩
    refine ⟨i,le_antisymm (le_of_not_gt (fun hp => ((support_flow M z i hs).mp hp).ne' zero))
      ((M.flow s z).property.1 i)⟩
  have inv (s : ℝ) (hs : 0 ≤ s) : MapsTo (M.flow s) cycle cycle := by
    apply Set.MapsTo.closure _ (M.continuous.comp (continuous_const.prodMk continuous_id))
    rintro z hz
    obtain ⟨a,t,rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨a,t+s,lawE a t s hs⟩
  have back (x : ℝ → Space C G) (xl : Evolution M x) (stay : ∀ t ≤ 0, x t ∈ K)
      (absence : x 0 ∈ H) : x 0 ∈ cycle := by
    obtain ⟨d,zero⟩ := absence
    let a := G.facetOf d
    have off (t : ℝ) : (x t).val d = 0 := le_antisymm
      (le_of_not_gt (fun hp => ((throughout M x xl t d).mp hp).ne' zero)) ((x t).property.1 d)
    have witness (z : Space C G) (hz : z ∈ K) (hd : z.val d = 0) :
        G.covers C d ∧ Guard (C.face a).source (restrict geo a z).val :=
      ((sub hz) d).resolve_left (fun hp => hp.ne' hd)
    have cover := (witness _ (stay 0 le_rfl) zero).1
    let y := fun t => restrict geo a (x t)
    have yl : Evolution (N a) y := restrict_law fit geo d cover M x xl off (N a)
    have same (t : ℝ) : lift fit geo (y t) = x t := lift_restrict fit geo d cover _ (off t)
    have cluster (z : Side C a) (hz : MapClusterPt z atBot y) : Guard (C.face a).source z.val := by
      have zk : lift fit geo z ∈ K :=
        (compact.isClosed.preimage (continuous_lift fit geo a)).mem_of_mapClusterPt hz
          ((eventually_le_atBot (0:ℝ)).mono (fun t ht => by change lift fit geo (y t) ∈ K; rw [same]; exact stay t ht))
      have zd : (lift fit geo z).val d = 0 :=
        (isClosed_eq (((continuous_apply d).comp continuous_subtype_val).comp (continuous_lift fit geo a)) continuous_const).mem_of_mapClusterPt
          hz (.of_forall fun t => by change (lift fit geo (y t)).val d = 0; rw [same]; exact off t)
      have hz' := (witness _ zk zd).2
      have retract : (restrict geo a (lift fit geo z)).val = z.val := funext fun j => extend_at (inj fit a) _ j
      rwa [retract] at hz'
    rcases classify_of_conditions (C.face a).source (valid a).2.1 (C.face a).target (valid a).2.2 (valid a).1
      (N a) (path a) (law a) (pos a) (start a) y yl (witness _ (stay 0 le_rfl) zero).2 cluster with h | h | ⟨t,ht⟩
    · have eq : x 0 = p a := by rw [← same]; exact congrArg (lift fit geo) (Subtype.ext h)
      rw [eq]; exact np a
    · have eq : x 0 = p (a+1) := by
        apply Subtype.ext
        funext i
        rw [← same,pval]
        change extend _ (y 0).val i = _
        rw [h,← (fit.1 a).2.2.2.2.1 i,← extend_cast]; rfl
      rw [eq]; exact np _
    · rw [← same,← ht]
      exact subset_closure (mem_iUnion.mpr ⟨a,t,rfl⟩)
  have relative := CompactCapture.uniform M.continuous M.add isClosed_closure closedH compact.isClosed
    neigh inv back preserve
  let v : Fin n → Space C G →ᵇ ℝ := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩
  let g : Fin n → Space C G →ᵇ ℝ := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun z => D.rate z.val i,continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val))⟩
  apply CharacteristicAttraction.of_boundary M.flow M.continuous M.zero M.add v g (fun _ z => z.property.1 _)
    (fun i z t ht => hasDerivAt_pi.mp (M.deriv z t ht) i) (fun i => (C.q i : ℝ))
    (fun i => by exact_mod_cast fit.2.1 i) p (fun a => a+1) _ e cont src dst
    (fun a s t ht => by simpa [add_comm] using (lawE a s t ht).symm) _ relative
  · intro a
    change (∑ i, (C.q i : ℝ)*((C.r i : ℝ) + ∑ j, (C.A i j : ℝ)*(p a).val j)) < 0
    simp_rw [pval]
    exact_mod_cast fit.2.2.1 a
  · intro a t
    obtain ⟨i,absent⟩ := (fit.1 a).2.2.2.2.2
    exact ⟨i,extend_off _ absent⟩

theorem attracts (fit : C.Fits) (valid : ∀ a, (C.face a).Valid) (geo : G.Valid C)
    (M : Model (G.ambient C).field (G.ambient C).upper) : G.IsAttractor C M :=
  attracts_of_conditions fit (fun a => (C.face a).conditions (valid a)) geo M

end Geometry
end
end Maths.LotkaVolterraRelayReduction.CertifiedCycle

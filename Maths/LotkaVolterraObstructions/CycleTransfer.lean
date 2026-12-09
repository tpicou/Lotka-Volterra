import Maths.LotkaVolterraObstructions.CycleSet
import Maths.LotkaVolterraObstructions.AttractorTransfer
import Maths.LotkaVolterraObstructions.RegionBox

namespace RelayChain.Cycle
open Family Transverse Set Filter Function Topology
noncomputable section

/-- Uniform attraction of one neighborhood, together with Lyapunov stability at all forward times. -/
def AsymptoticallyStable (m : ℕ) : Prop :=
  (∃ W : Set (Orthant m), IsOpen W ∧ Cycle.set m ⊆ W ∧
    ∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
      ∀ᶠ t : ℝ in atTop, ∀ z ∈ W, flow t z ∈ O) ∧
  (∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
    ∃ V : Set (Orthant m), IsOpen V ∧ Cycle.set m ⊆ V ∧
      ∀ z ∈ V, ∀ t : ℝ, 0 ≤ t → flow t z ∈ O)

theorem stable_of_boundary (m : ℕ)
    (hb : ∃ B : Set (Orthant m), IsOpen B ∧ Cycle.set m ⊆ B ∧
      ∀ O : Set (Orthant m), IsOpen O → Cycle.set m ⊆ O →
        ∀ᶠ t : ℝ in atTop, ∀ z ∈ B, transverseProduct z.val = 0 → flow t z ∈ O) :
    AsymptoticallyStable m := by
  let f := fun (z : Orthant m) (t : ℝ) => flow t z
  have hf : Continuous (Function.uncurry f) := continuous_flow.comp continuous_swap
  obtain ⟨T,hT,U,hU,hGU,hC⟩ := transverse_contraction_from_connections
    (fun (z : Orthant m) t => (flow t z).val) (continuous_subtype_val.comp hf)
    (fun k a => (edge m k a).val) (edge m) (fun k => k+1)
    (fun k => continuous_subtype_val.comp (continuous_edge m k))
    (fun k => tendsto_subtype_rng.mp (edge_src m k))
    (fun k => tendsto_subtype_rng.mp (edge_tgt m k))
    (fun k a t ht => by simpa [add_comm] using congrArg Subtype.val (edge_translate m k a t ht).symm)
  let F : Orthant m → Orthant m := flow T
  have iter (n : ℕ) (z : Orthant m) : F^[n] z = flow ((n:ℝ)*T) z := by
    induction n with
    | zero => simp [flow_zero]
    | succ n ih =>
      rw [iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul,
        flow_add (mul_nonneg (Nat.cast_nonneg _) hT.le) hT.le]
  let P := fun z : Orthant m => transverseProduct z.val
  have hn (z : Orthant m) : 0 ≤ P z := by
    dsimp [P,transverseProduct]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (z.2 _) _) (pow_nonneg (z.2 _) _))
      (pow_nonneg (z.2 _) _)) (pow_nonneg (z.2 _) _)
  obtain ⟨B,hB,hGB,hat⟩ := hb
  have sampling : Tendsto (fun n : ℕ => (n:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  obtain ⟨n,hn',W,hW,hGW,hatW⟩ := AttractorTransfer.boundary_attractor_of_contraction
    (F := F) (continuous_flow.comp (continuous_const.prodMk continuous_id))
    (compact_set m) (invariant_set m T hT.le)
    (P := P) (continuous_transverseProduct.comp continuous_subtype_val) hn (set_product_zero m)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num : -(1/2:ℝ)<0))
    hU hGU (fun z hz => by
      have hc := hC z hz (flow 0 z).2 (fun _ ht => hasDerivAt_pi.mp (flow_deriv z ht.1))
      simpa [P,F,flow_zero] using hc) hB hGB (fun O hO hGO => by
      filter_upwards [sampling.eventually (hat O hO hGO)] with j hj
      intro z hz hp
      rw [iter]
      exact hj z hz hp)
  have hmT : 0 < (n:ℝ)*T := mul_pos (Nat.cast_pos.mpr hn') hT
  have same : F^[n] = (fun z => flow ((n:ℝ)*T) z) := funext (iter n)
  rw [same] at hatW
  have hi := fun z hz t ht => invariant_set m t ht (x := z) hz
  have attr := AttractorTransfer.continuous_time_of_sampled_attraction f hf flow_zero
    (fun z _ _ hs ht => flow_add hs ht z) (compact_set m) hi hmT hatW
  exact ⟨⟨W,hW,hGW,attr⟩,AttractorTransfer.stable_of_uniform_attraction f hf
    (compact_set m) hW hGW hi attr⟩

/-- The attracting neighborhood contains a nonempty open set of strictly positive
initial data. Its trajectories stay strictly positive and approach the cycle in distance. -/
theorem positive_basin_of_stable (m : ℕ) (hs : AsymptoticallyStable m) :
    ∃ V : Set (Orthant m), IsOpen V ∧ V.Nonempty ∧
      (∀ z ∈ V, ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < (flow t z).val i) ∧
      (∀ z ∈ V, Tendsto (fun t : ℝ => Metric.infDist (flow t z) (Cycle.set m)) atTop (𝓝 0)) := by
  obtain ⟨W,hW,hGW,hat⟩ := hs.1
  let S := {z : Orthant m | ∀ i, 0 < z.val i}
  have hop : IsOpen S := by
    simp only [S, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have ha : point m 0 ∈ interior W := hW.interior_eq.symm ▸ hGW (node_mem m 0)
  have hcl := Barriers.positive_approach ha
  obtain ⟨z, _, hz⟩ := mem_closure_iff_nhds.mp hcl univ univ_mem
  refine ⟨W ∩ S,hW.inter hop,⟨z,hz⟩,fun x hx t ht i => (flow_support x t ht i).2.mpr (hx.2 i),?_⟩
  intro x hx
  rw [Metric.tendsto_nhds]
  intro ε he
  let O := {q : Orthant m | Metric.infDist q (Cycle.set m) < ε}
  have hO : IsOpen O := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hGO : Cycle.set m ⊆ O := fun q hq => by simpa [O,Metric.infDist_zero_of_mem hq] using he
  filter_upwards [hat O hO hGO] with t ht
  have hdist : Metric.infDist (flow t x) (Cycle.set m) < ε := ht x hx.1
  simpa [Real.dist_eq,sub_zero,abs_of_nonneg Metric.infDist_nonneg] using hdist

end
end RelayChain.Cycle

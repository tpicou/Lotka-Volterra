import Maths.SixSpeciesClassification.PerturbedBox

namespace Maths.SixSpeciesClassification.WitnessReturn
open Set Filter Topology MeasureTheory Maths.Counterexample
noncomputable section

private instance : LocallyCompactSpace Orthant :=
  (show IsClosed {z : State | ∀ i, 0 ≤ z i} by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).locallyCompactSpace

def integral (z : Orthant) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, transverseRate (orthantFlow t z).val

private theorem continuous_integral (T : ℝ) : Continuous (fun z => integral z T) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => transverseRate (orthantFlow t z).val) (μ := volume)
    (continuous_transverseRate.comp (continuous_subtype_val.comp
      (continuous_orthantFlow.comp continuous_swap))) 0 T

private theorem cycle_window : ∃ T > (0:ℝ), ∀ z ∈ cycleSet witnessEdge, integral z T ≤ -1 := by
  let e := fun k t => (witnessEdge k t).val
  obtain ⟨T,hT,win⟩ := common_window_on_connections e (fun k => k+1)
    (fun k => continuous_subtype_val.comp (continuous_witnessEdge k))
    (fun k => tendsto_subtype_rng.mp (witness_is_boundary_cycle.2.2.1 k))
    (fun k => tendsto_subtype_rng.mp (witness_is_boundary_cycle.2.2.2 k))
  refine ⟨T,hT,?_⟩
  change closure (⋃ k, range (witnessEdge k)) ⊆ (fun z => integral z T) ⁻¹' Iic (-1 : ℝ)
  apply closure_minimal _ (isClosed_Iic.preimage (continuous_integral T))
  intro z hz
  obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hz
  change integral (witnessEdge k a) T ≤ -1
  calc
    _ = ∫ t in (0:ℝ)..T, transverseRate (e k (t+a)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      exact congrArg (fun a : Orthant => transverseRate a.val) (witnessEdge_translate k a t ht.1)
    _ = ∫ t in a..(a+T), transverseRate (e k t) := by
      simpa [add_comm T a] using intervalIntegral.integral_comp_add_right
        (f := fun t => transverseRate (e k t)) (a := 0) (b := T) a
    _ ≤ -1 := win k a

private theorem integral_add (z : Orthant) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    integral z (s+t) = integral z s + integral (orthantFlow s z) t := by
  let g := fun u => transverseRate (orthantFlow u z).val
  have cg : Continuous g := continuous_transverseRate.comp (continuous_subtype_val.comp
    (continuous_orthantFlow.comp (continuous_id.prodMk continuous_const)))
  change (∫ u in (0:ℝ)..(s+t), g u) = (∫ u in (0:ℝ)..s, g u) + _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 s)
    (cg.intervalIntegrable s (s+t))]
  congr 1
  calc
    (∫ u in s..(s+t), g u) = ∫ u in (0:ℝ)..t, g (u+s) := by
      simpa [add_comm t s] using (intervalIntegral.integral_comp_add_right g (a := 0) (b := t) s).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht] at hu
      dsimp [g]
      rw [add_comm u s,orthantFlow_add hs hu.1]

/-- A single compact neighborhood and positive time with strict return and
strictly negative integrated transverse growth for the actual W6 flow. -/
theorem witness_block : ∃ (N : Set Orthant) (L : ℝ), IsCompact N ∧ 0 < L ∧
    (∃ z ∈ N, ∀ i, 0 < z.val i) ∧
    ∀ z ∈ N, orthantFlow L z ∈ interior N ∧ integral z L < -(1/4 : ℝ) := by
  obtain ⟨T,hT,win⟩ := cycle_window
  let O := {z | integral z T < -(1/2 : ℝ)}
  have oO : IsOpen O := isOpen_lt (continuous_integral T) continuous_const
  have GO : cycleSet witnessEdge ⊆ O := fun z hz => lt_of_le_of_lt (win z hz) (by norm_num)
  obtain ⟨V,oV,GV,stays⟩ := witness_cycle_attracts.2 O oO GO
  obtain ⟨W,oW,GW,attr⟩ := witness_cycle_attracts.1
  obtain ⟨N,cN,GN,NVW⟩ := exists_compact_between witness_cycle_compact
    (oV.inter oW) (subset_inter GV GW)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (attr (interior N) isOpen_interior GN)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (a/T))
  have hn' : 0 < (n:ℝ) := (le_max_left ..).trans_lt hn
  have hit : a ≤ (n:ℝ)*T := ((div_lt_iff₀ hT).mp ((le_max_right ..).trans_lt hn)).le
  have pos : ∃ z ∈ interior N, ∀ i, 0 < z.val i := by
    obtain ⟨z,hz,hp,_⟩ := positive_orbit_with_arbitrarily_small_densities
      (fun y t => orthantFlow t y)
      (show (cycleSet witnessEdge).Nonempty from ⟨witnessEdge 0 0,subset_closure (mem_iUnion.mpr ⟨0,0,rfl⟩)⟩)
      GN isOpen_interior witness_on_boundary (fun U oU GU =>
        (attr U oU GU).mono fun _ h x hx => h x (NVW (interior_subset hx)).2)
    exact ⟨z,hz,hp⟩
  obtain ⟨z,hz,hp⟩ := pos
  refine ⟨N,n*T,cN,mul_pos hn' hT,⟨z,interior_subset hz,hp⟩,?_⟩
  intro z hz
  refine ⟨ha _ hit z (NVW hz).2,?_⟩
  have sum (m : ℕ) : integral z (m*T) ≤ -(m:ℝ)/2 := by
    induction m with
    | zero => simp [integral]
    | succ m ih =>
      have step := stays z (NVW hz).1 (m*T) (by positivity)
      change integral (orthantFlow (m*T) z) T < -(1/2:ℝ) at step
      rw [Nat.cast_succ,add_mul,one_mul,integral_add z (s := (m:ℝ)*T) (by positivity) hT.le]
      linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by exact Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hn'))
  linarith [sum n]

end
end Maths.SixSpeciesClassification.WitnessReturn

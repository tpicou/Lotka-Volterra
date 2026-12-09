import Maths.LotkaVolterraObstructions.Barriers
import Mathlib.Topology.Maps.Proper.Basic

namespace RelayChain.Barriers
open Family Filter Set Topology
noncomputable section

def source (m : ℕ) : Orthant m := ⟨node m 0, node_nonnegative m 0⟩

private def lower (m : ℕ) : State m
  | .inl i => if i = 0 then 1/2 else -1
  | .inr _ => 1/2

/-- A compact invariant box whose relative interior contains A. Two
types of coordinates have uniform positive lower bounds throughout. -/
theorem base_region (m : ℕ) :
    ∃ K : Set (Orthant m), IsCompact K ∧ Invariant K ∧ source m ∈ interior K ∧
      ∀ z ∈ K, 0 < z.val (.inl 0) ∧ ∀ j : Fin m, 0 < z.val (.inr j) := by
  let B := 4+‖node m 0‖
  have hB : 3 ≤ B := by dsimp [B]; linarith [norm_nonneg (node m 0)]
  let U := upper m B
  let K : Set (Orthant m) := Subtype.val ⁻¹' Icc (lower m) U
  have comp : IsCompact K := (isClosed_Ici (a := (0 : State m))).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage isCompact_Icc
  have top (i : Species m) : node m 0 i < U i := by
    apply lt_of_lt_of_le _ (upper_ge hB m i)
    have hi := norm_le_pi_norm (node m 0) i
    exact ((le_abs_self _).trans hi).trans_lt (by dsimp [B]; linarith)
  have bottom (i : Species m) : lower m i < node m 0 i := by
    cases i with
    | inl i => fin_cases i <;> norm_num [node,lift,nodeCore,lower]
    | inr j =>
      have hj := Nat.cast_nonneg (α := ℝ) j.val
      norm_num [node,lift,nodeCore,lower]
      linarith
  have core : source m ∈ interior K := by
    let V := ⋂ i : Species m, {z : Orthant m | lower m i < z.val i ∧ z.val i < U i}
    have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)).inter
        (isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hV.mem_nhds (mem_iInter.mpr (fun i => ⟨bottom i,top i⟩))) (by
        intro z hz
        have hv := mem_iInter.mp hz
        exact ⟨fun i => (hv i).1.le,fun i => (hv i).2.le⟩))
  refine ⟨K,comp,?_,core,?_⟩
  · intro z hz T hT
    change lower m ≤ (flow T z).val ∧ (flow T z).val ≤ U
    rw [flow_val hT]
    have hb : z.val ∈ Icc 0 U := ⟨z.2,hz.2⟩
    obtain ⟨ψ,_,hψ,_⟩ := BoxFlow.box_solutions field (smooth_field m) U
      (fun i => (by linarith : 0 ≤ B).trans (upper_ge hB _ i))
      (fun y _ i hi => by simp [field,hi]) (upper_inward hB)
    obtain ⟨hzero,hsol,hbox⟩ := hψ z.val hb
    have matchT := BoxFlow.forward_unique _ (smooth_field m) (orbit_sol z) hsol
      ((orbit_zero z).trans hzero.symm) hT
    refine ⟨?_,matchT ▸ (hbox T hT).2⟩
    intro i
    cases i with
    | inl i =>
      by_cases hi : i = 0
      · subst i
        have h := first_lower (orbit_sol z) (fun t ht => (orbit_box z ht).1) hT
        rw [orbit_zero] at h
        exact (le_min (by norm_num [lower]) (hz.1 _)).trans h
      · exact (show lower m (.inl i) ≤ 0 by simp [lower,hi]).trans ((orbit_box z hT).1 _)
    | inr j =>
      have nonnegEntry (t : ℝ) (ht : 0 ≤ t) (i : Fin (m+1)) : 0 ≤ entry (orbit z t) i := by
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [entry]; exact (orbit_box z ht).1 _
        · simpa [entry] using (orbit_box z ht).1 (.inr k)
      apply neg_le_neg_iff.mp
      apply BoxFlow.scalar_barrier (c := -(lower m (.inr j)))
        (fun t ht => (hasDerivAt_pi.mp (orbit_sol z t ht) (.inr j)).neg)
        (by change -orbit z 0 (.inr j) ≤ _; rw [orbit_zero]; exact neg_le_neg (hz.1 _)) _ T hT
      intro t ht hlow
      apply neg_nonpos.mpr
      apply mul_nonneg ((orbit_box z ht).1 _)
      change 0 ≤ 1+entry (orbit z t) j.castSucc - (orbit z t) (.inr j)
      change -(1/2:ℝ) ≤ -((orbit z t) (.inr j)) at hlow
      linarith [nonnegEntry t ht j.castSucc]
  · intro z hz
    exact ⟨lt_of_lt_of_le (by norm_num [lower]) (hz.1 (.inl 0)),
      fun j => lt_of_lt_of_le (by norm_num [lower]) (hz.1 (.inr j))⟩

theorem positive_approach {m : ℕ} {K : Set (Orthant m)} {a : Orthant m}
    (ha : a ∈ interior K) : a ∈ closure {z : Orthant m | z ∈ K ∧ ∀ i, 0 < z.val i} := by
  let p (u : ℝ) : Orthant m := ⟨fun i => a.val i + max 0 u,
    fun i => add_nonneg (a.2 i) (le_max_left 0 u)⟩
  have hc : Continuous p := Continuous.subtype_mk
    (continuous_pi fun i => continuous_const.add (continuous_const.max continuous_id)) _
  have p0 : p 0 = a := by ext i; simp [p]
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), p u ∈ K :=
    hc.continuousAt.preimage_mem_nhds (p0 ▸ mem_interior_iff_mem_nhds.mp ha)
  rw [mem_closure_iff_nhds]
  intro V hV
  have hV' : ∀ᶠ u in 𝓝 (0:ℝ), p u ∈ V := hc.continuousAt.preimage_mem_nhds (p0 ▸ hV)
  have pos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,huV,huK⟩ := (pos.and ((hV'.and hn).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨p u,huV,huK,fun i => add_pos_of_nonneg_of_pos (a.2 i) (lt_of_lt_of_le hu (le_max_right ..))⟩

end
end RelayChain.Barriers

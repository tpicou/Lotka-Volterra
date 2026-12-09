import Maths.LotkaVolterraObstructions.BoundaryMeasures
import Maths.LotkaVolterraObstructions.Semiflow
import Maths.LotkaVolterraObstructions.Transverse
import Maths.SixSpeciesClassification.InvariantAverage

/-! Uniform finite time contraction on the protected boundary of the actual
relay semiflow, independently of the existence or structure of connections. -/
namespace RelayChain.BoundaryWindow
open MeasureTheory Set Family BoundarySupports Transverse
open scoped BoundedContinuousFunction
noncomputable section
variable {m : ℕ}

theorem transverse_eq (x : State m) : transverse x = transverseRate x := by
  norm_num [transverse, transverseRate, Fin.sum_univ_succ, invader, weights]
  ring

private theorem product_zero (x : State m) : transverseProduct x = 0 ↔
    x (.inl 3) = 0 ∨ x (.inl 1) = 0 ∨ x (.inl 4) = 0 ∨ x (.inl 2) = 0 := by
  simp [transverseProduct, or_assoc]

/-- Every protected compact forward-invariant set admits a single positive
observation time for which all its boundary points beat any supplied bound. -/
theorem common_window (K : Set (Orthant m)) (hK : IsCompact K)
    (hinv : ∀ z ∈ K, ∀ t ≥ (0:ℝ), flow t z ∈ K)
    (hone : ∀ z ∈ K, 0 < z.val (.inl 0))
    (hz : ∀ z ∈ K, ∀ j : Fin m, 0 < z.val (.inr j))
    (hR : ∀ z ∈ K, 0 < z.val (.inl 1) + z.val (.inl 2))
    (hS : ∀ z ∈ K, 0 < z.val (.inl 2) + z.val (.inl 3) + z.val (.inl 4))
    (bound : ℝ) :
    ∃ T > (0:ℝ), ∀ z ∈ K, transverseProduct z.val = 0 →
      (∫ t in (0:ℝ)..T, transverseRate (flow t z).val) < bound := by
  let D := K ∩ {z : Orthant m | transverseProduct z.val = 0}
  have hD : IsCompact D := hK.inter_right
    (isClosed_eq (continuous_transverseProduct.comp continuous_subtype_val) continuous_const)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have dinv (z : D) {t : ℝ} (ht : 0 ≤ t) : flow t z.val ∈ D := by
    refine ⟨hinv _ z.2.1 t ht, (product_zero _).mpr ?_⟩
    simpa only [(flow_support z.val t ht _).1] using (product_zero _).mp z.2.2
  have alltime (z : D) (t : ℝ) : flow t z.val ∈ D := by
    by_cases ht : 0 ≤ t
    · exact dinv z ht
    · have he : flow t z.val = z.val := by
        apply Subtype.ext
        simpa [flow, max_eq_left (le_of_not_ge ht)] using orbit_zero z.val
      rw [he]
      exact z.property
  let F : ℝ → D → D := fun t z => ⟨flow t z.val, alltime z t⟩
  have hF : Continuous (Function.uncurry F) := Continuous.subtype_mk
    (continuous_flow.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  have h0 (x : D) : F 0 x = x := Subtype.ext (flow_zero x.val)
  have hadd (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) (x : D) :
      F s (F t x) = F (t+s) x := Subtype.ext (flow_add ht hs x.val).symm
  let v : Species m → D →ᵇ ℝ := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun z => z.val.val i, (continuous_apply i).comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  let g : D →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => transverseRate z.val.val, continuous_transverseRate.comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  obtain ⟨T,hT,hw⟩ := Maths.SixSpeciesClassification.TimeAverage.exists_negative_block F
    (fun x => hF.comp (continuous_id.prodMk continuous_const))
    (fun t _ => hF.comp (continuous_const.prodMk continuous_id)) hadd g bound (by
      intro μ hi
      have hn := BoundaryMeasures.mean_margin μ v F hF h0 (fun t ht => hi t ht.1)
        (fun i z t ht => hasDerivAt_pi.mp (flow_deriv z.val ht.1) i)
        (fun i z => z.val.property i) (fun z => hone _ z.2.1)
        (fun j z => hz _ z.2.1 j) (fun z => hR _ z.2.1) (fun z => hS _ z.2.1) (by
          intro z
          rcases (product_zero _).mp z.2.2 with h | h | h | h
          · exact ⟨.inl 3,h⟩
          · exact ⟨.inl 1,h⟩
          · exact ⟨.inl 4,h⟩
          · exact ⟨.inl 2,h⟩)
      simp only [transverse_eq] at hn
      change (∫ z : D, transverseRate z.val.val ∂(μ : Measure D)) < 0
      exact lt_of_le_of_lt hn (by norm_num))
  exact ⟨T,hT, fun z zk zb => hw ⟨z,zk,zb⟩⟩

end
end RelayChain.BoundaryWindow

#print axioms RelayChain.BoundaryWindow.common_window

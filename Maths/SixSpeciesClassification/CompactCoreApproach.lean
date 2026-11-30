import Maths.SixSpeciesClassification.FiniteEndpointLocalization

/-! Ambient approach lifts to the intersection with a compact invariant
phase space. The ambient resident core need not be contained in that space. -/

open Set Filter Function Topology

namespace Maths.SixSpeciesClassification.CompactCoreApproach
open FiniteEndpointLocalization
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem subtype_approaches (K : Set X) [CompactSpace K]
    (f : K → K) (x : K) (M : Set X)
    (limit : Tendsto (fun n : ℕ => (f^[n] x).val) atTop (𝓝ˢ M)) :
    Approaches f x (Subtype.val ⁻¹' M) := by
  intro O hO contains
  let A : Set X := Subtype.val '' Oᶜ
  have hA : IsCompact A := hO.isClosed_compl.isCompact.image continuous_subtype_val
  have hMA : M ⊆ Aᶜ := by
    intro z hz
    rintro ⟨w,hw,rfl⟩
    exact hw (contains hz)
  have eventual := limit.eventually (hA.isClosed.isOpen_compl.mem_nhdsSet.mpr hMA)
  filter_upwards [eventual] with n hn
  by_contra hno
  exact hn ⟨f^[n] x,hno,rfl⟩

theorem approaches_of_tendsto (f : X → X) (x : X) (M : Set X)
    (limit : Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝ˢ M)) :
    Approaches f x M :=
  fun _O hO contains => limit.eventually (hO.mem_nhdsSet.mpr contains)

end
end Maths.SixSpeciesClassification.CompactCoreApproach

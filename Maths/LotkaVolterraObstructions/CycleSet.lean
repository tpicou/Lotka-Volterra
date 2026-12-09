import Maths.LotkaVolterraObstructions.Cycle
import Maths.LotkaVolterraObstructions.Transverse

/-! The compact cycle formed by the four chosen complete orbits and their endpoints. -/
namespace RelayChain.Cycle
open Family Transverse Set Filter Topology
noncomputable section

def «set» (m : ℕ) : Set (Orthant m) := closure (⋃ k, range (edge m k))

theorem edge_mem (m : ℕ) (k : Fin 4) (t : ℝ) : edge m k t ∈ Cycle.set m :=
  subset_closure (mem_iUnion.mpr ⟨k,t,rfl⟩)

theorem node_mem (m : ℕ) (k : Fin 4) : point m k ∈ Cycle.set m :=
  isClosed_closure.mem_of_tendsto (edge_src m k) (.of_forall (edge_mem m k))

instance orthant_locallyCompact (m : ℕ) : LocallyCompactSpace (Orthant m) :=
  (isClosed_Ici (a := (0:State m))).locallyCompactSpace

private theorem compact_edge {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] (f : ℝ → E) (hf : Continuous f) {a b : E}
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    IsCompact (closure (range f)) := by
  obtain ⟨A, hA, haA, _⟩ := exists_compact_subset isOpen_univ (mem_univ a)
  obtain ⟨B, hB, hbB, _⟩ := exists_compact_subset isOpen_univ (mem_univ b)
  obtain ⟨l, hl⟩ := eventually_atBot.mp (ha.eventually (isOpen_interior.mem_nhds haA))
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hb.eventually (isOpen_interior.mem_nhds hbB))
  have hK : IsCompact ((A ∪ f '' Icc l r) ∪ B) := (hA.union (isCompact_Icc.image hf)).union hB
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  rintro _ ⟨t, rfl⟩
  by_cases h : t ≤ l
  · exact Or.inl (Or.inl (interior_subset (hl t h)))
  by_cases h' : r ≤ t
  · exact Or.inr (interior_subset (hr t h'))
  exact Or.inl (Or.inr ⟨t, ⟨le_of_not_ge h, le_of_not_ge h'⟩, rfl⟩)

theorem compact_set (m : ℕ) : IsCompact (Cycle.set m) := by
  have hu := isCompact_iUnion fun k => compact_edge _ (continuous_edge m k) (edge_src m k) (edge_tgt m k)
  exact hu.of_isClosed_subset isClosed_closure
    (closure_minimal (iUnion_mono fun _ => subset_closure) hu.isClosed)

theorem invariant_set (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : MapsTo (flow t) (Cycle.set m) (Cycle.set m) := by
  apply Set.MapsTo.closure _ (continuous_flow.comp (continuous_const.prodMk continuous_id))
  rintro z hz
  obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨k,a+t,edge_translate m k a t ht⟩

theorem edge_product_zero (m : ℕ) (k : Fin 4) (t : ℝ) : transverseProduct (edge m k t).val = 0 := by
  have hz := (edge_face m k t).1
  fin_cases k
  · have h := hz (.inl 1) (by simp [absent,ThreeCore.abAbsent])
    simp [transverseProduct]
    exact Or.inl (Or.inl (Or.inr h))
  · have h := hz (.inl 4) (by simp [absent,ThreeCore.bcAbsent])
    simp [transverseProduct]
    exact Or.inl (Or.inr h)
  · have h := hz (.inl 2) (by simp [absent])
    simp [transverseProduct]
    exact Or.inr h
  · have h := hz (.inl 3) (by simp [absent,ThreeCore.eaAbsent])
    simp [transverseProduct]
    exact Or.inl (Or.inl (Or.inl h))

theorem set_product_zero (m : ℕ) : ∀ z ∈ Cycle.set m, transverseProduct z.val = 0 := by
  apply closure_minimal _ (isClosed_eq (continuous_transverseProduct.comp continuous_subtype_val) continuous_const)
  rintro z hz
  obtain ⟨k,a,rfl⟩ := mem_iUnion.mp hz
  exact edge_product_zero m k a

end
end RelayChain.Cycle

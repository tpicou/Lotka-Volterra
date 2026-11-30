import Maths.SixSpeciesClassification.ProfileAAmbientPastReturn
import Maths.SixSpeciesClassification.ResidentCoreHomoclinic
import Maths.SixSpeciesClassification.CompactSetApproach
import Maths.SixSpeciesClassification.ProfileAProperGraphCommon

/-! Actual core endpoints supply the full finite-graph connection contract. -/
namespace Maths.SixSpeciesClassification.ProfileAAmbientConnections
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores
noncomputable section

/-- A resident family may be restricted to the supports whose attractors have
already been constructed in the induction on support size. -/
structure Patch (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) where
  carrier : Fin 64 → Set (CompactBoxFlow.Box U)
  compact : ∀ s, IsCompact (carrier s)
  invariant : ∀ s t, 0 ≤ t → model.flow t '' carrier s = carrier s
  exact_support : ∀ s z, z ∈ carrier s → ExactSupport U s z
  eligible : ∀ s, (carrier s).Nonempty → Eligible B r s
  ready : ∀ s, (carrier s).Nonempty → Available B r U model s
  data : ∀ s, Available B r U model s → ∃ D : CoreData B r U model s, D.carrier = carrier s

def Patch.of_available (B : Interaction) (r U : State) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) : Patch B r U model := by
  classical
  let get (s : Fin 64) (h : Available B r U model s) :=
    Classical.choice (exists_core_of_available B r U hU model s h)
  let carrier (s : Fin 64) := if h : Available B r U model s then (get s h).carrier else ∅
  refine ⟨carrier,?_,?_,?_,?_,?_,?_⟩
  · intro s; by_cases h : Available B r U model s
    · simpa [carrier,h] using (get s h).compact
    · simp [carrier,h]
  · intro s t ht; by_cases h : Available B r U model s
    · simpa [carrier,h] using (get s h).invariant t ht
    · simp [carrier,h]
  · intro s z hz; by_cases h : Available B r U model s
    · exact (get s h).exact_support (by simpa [carrier,h] using hz)
    · simp [carrier,h] at hz
  · intro s hn; by_cases h : Available B r U model s
    · exact (get s h).nonempty_iff.mp (by simpa [carrier,h] using hn)
    · simp [carrier,h] at hn
  · intro s hn; by_contra h; simp [carrier,h] at hn
  · intro s h; exact ⟨get s h,by simp [carrier,h]⟩

def Patch.of_data {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U} (D : Data B r U model)
    (ready : ∀ s, Available B r U model s) : Patch B r U model :=
  ⟨fun s => (D s).carrier,fun s => (D s).compact,fun s => (D s).invariant,
    fun s _ h => (D s).exact_support h,fun s => (D s).nonempty_iff.mp,
    fun s _ => ready s,fun s _ => ⟨D s,rfl⟩⟩

theorem connection_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (a b : Fin 64) (past : Tendsto path atBot (𝓝ˢ (D.carrier a)))
    (future : Tendsto path atTop (𝓝ˢ (D.carrier b))) :
    (a = b → path 0 ∈ (D.carrier a)) ∧
    (a ≠ b → ProfileAProperGraphCommon.WeakEdge B r a.val b.val) := by
  have keep (s : Fin 64) (t : ℝ) (ht : 0 ≤ t) :
      MapsTo (model.flow t) (D.carrier s) (D.carrier s) := by
    intro x hx
    exact (D.invariant s) t ht ▸ mem_image_of_mem (model.flow t) hx
  have resident (s : Fin 64) (z : CompactBoxFlow.Box U) (hz : z ∈ (D.carrier s))
      (i : Fin 6) (hi : i ∈ maskFace s.val) : 0 < z.val i :=
    (D.exact_support s z hz).1 i hi
  constructor
  · intro same
    subst b
    have absent := ResidentCoreHomoclinic.no_outsider_homoclinic_of_principal B r U principal model
      (maskFace a.val) (D.carrier a) (D.compact a) (keep a) (resident a) (fun z hz => (D.exact_support a z hz).2)
      path complete past future
    have exact (t : ℝ) : ExactSupport U a (path t) := by
      refine ⟨?_,absent t⟩
      intro i hi
      exact ResidentCoreConnection.positive_of_resident_limit B r U model path complete
        past i (fun z hz => resident a z hz i hi) t
    obtain ⟨y,hy,times,remote,returns⟩ := CompactSetApproach.exists_past_return
      path (D.carrier a) (D.compact a).isClosed past
    have ready := D.ready a ⟨y,hy⟩
    obtain ⟨E,ident⟩ := D.data a ready
    rw [← ident]
    exact ProfileAAmbientPastReturn.actual_past_return_of_available B r U model a ready
      (D.eligible a ⟨y,hy⟩) E path exact complete times remote y (D.exact_support a y hy) returns
  · intro different
    have signs := ResidentCoreConnection.weak_edge_of_principal B r U principal model
      (maskFace a.val) (maskFace b.val) (D.carrier a) (D.carrier b)
      (D.compact a) (D.compact b) (keep a) (keep b) (resident a) (resident b)
      (fun z hz => (D.exact_support a z hz).2) (fun z hz => (D.exact_support b z hz).2) path complete past future
    exact ⟨fun h => different (Fin.ext h),signs⟩

theorem connection_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (a b : Fin 64) (past : Tendsto path atBot (𝓝ˢ (D a).carrier))
    (future : Tendsto path atTop (𝓝ˢ (D b).carrier)) :
    (a = b → path 0 ∈ (D a).carrier) ∧
    (a ≠ b → ProfileAProperGraphCommon.WeakEdge B r a.val b.val) :=
  connection_of_patch B r U conditions.principal model (Patch.of_data D
    (available_of_conditions B r U conditions hU model)) path complete a b past future

theorem connection (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Data B r U model) (path : ℝ → CompactBoxFlow.Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (a b : Fin 64) (past : Tendsto path atBot (𝓝ˢ (D a).carrier))
    (future : Tendsto path atTop (𝓝ˢ (D b).carrier)) :
    (a = b → path 0 ∈ (D a).carrier) ∧
    (a ≠ b → ProfileAProperGraphCommon.WeakEdge B r a.val b.val) :=
  connection_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq) hU model D path complete a b past
    future

end
end Maths.SixSpeciesClassification.ProfileAAmbientConnections

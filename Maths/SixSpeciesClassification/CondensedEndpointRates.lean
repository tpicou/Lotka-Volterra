import Maths.SixSpeciesClassification.CondensedFlowLocalization
import Maths.SixSpeciesClassification.ResidentStrictGain

/-! The source and target tests on an actual boundary connection.
The common missing coordinate need not be the same for different paths. -/
namespace Maths.SixSpeciesClassification.CondensedResidentCores
open Set Filter Function Topology
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces
  ProfileARowCertificates ProfileAAmbientResidentCores ProfileACompensationRules
open CompactBoxFlow (Box)
noncomputable section

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U}

/-- This includes transient species present at neither endpoint. -/
def EndpointRates (D : Data B r U model) : Prop :=
  ∀ p : ℝ → Box U, (∀ t u, 0 ≤ u → model.flow u (p t) = p (t+u)) →
    ∀ a b : Fin 64, Tendsto p atBot (𝓝ˢ (D a).carrier) → Tendsto p atTop (𝓝ˢ (D b).carrier) →
    ∀ i : Fin 6, 0 < (p 0).val i →
      (i ∉ maskFace a.val → 0 < Rate B r a.val i) ∧ Rate B r b.val i ≤ 0

theorem endpoint_rates (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (D : Data B r U model) : EndpointRates D := by
  have keep (s : Fin 64) (t : ℝ) (ht : 0 ≤ t) :
      MapsTo (model.flow t) (D s).carrier (D s).carrier :=
    fun _ hz => (D s).invariant t ht ▸ mem_image_of_mem (model.flow t) hz
  intro p complete a b past future i hi
  exact ⟨fun missing => ResidentStrictGain.strict_source B r U principal model
    (maskFace a.val) (D a).carrier (D a).compact (keep a)
    (fun _ hz => ((D a).exact_support hz).1) (D a).absent p complete past i missing hi,
    ResidentCoreEndpoint.forward_rate_nonpositive_of_principal B r U principal model
    (maskFace b.val) (D b).carrier (D b).compact (keep b)
    (fun _ hz => ((D b).exact_support hz).1) (D b).absent p complete future i hi⟩

theorem EndpointRates.connection_signs {D : Data B r U model} (rates : EndpointRates D)
    {L : Set (Box U)} (boundary : ∀ x ∈ L, ∃ k, x.val k = 0)
    {a b : Fin 64} (edge : connection D L a b) :
    (∃ k, k ∉ maskFace a.val ∧ k ∉ maskFace b.val) ∧
    (∀ i ∈ maskFace b.val, i ∉ maskFace a.val → 0 < Rate B r a.val i) ∧
    (∀ i ∈ maskFace a.val, i ∉ maskFace b.val → Rate B r b.val i ≤ 0) := by
  obtain ⟨_,x,p,_,hp,_,complete,past,future⟩ := edge
  have src (i : Fin 6) (hi : i ∈ maskFace a.val) : 0 < (p 0).val i :=
    ResidentCoreConnection.positive_of_resident_limit B r U model p complete past i
      (fun _ hz => ((D a).exact_support hz).1 i hi) 0
  have tgt (i : Fin 6) (hi : i ∈ maskFace b.val) : 0 < (p 0).val i :=
    ResidentCoreConnection.positive_of_resident_limit B r U model p complete future i
      (fun _ hz => ((D b).exact_support hz).1 i hi) 0
  obtain ⟨k,hk⟩ := boundary (p 0) (by rw [hp]; exact x.property)
  exact ⟨⟨k,fun h => (src k h).ne' hk,fun h => (tgt k h).ne' hk⟩,
    fun i hi => (rates p complete a b past future i (tgt i hi)).1,
    fun i hi _ => (rates p complete a b past future i (src i hi)).2⟩

end
end Maths.SixSpeciesClassification.CondensedResidentCores

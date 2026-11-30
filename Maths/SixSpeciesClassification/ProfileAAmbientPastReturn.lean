import Maths.SixSpeciesClassification.ProfileAAmbientResidentCores
import Maths.SixSpeciesClassification.ResidentBackwardEntry

/-! Identification of the constructed ambient family with any constructed
resident hull, followed by actual past-return exclusion. -/
namespace Maths.SixSpeciesClassification.ProfileAAmbientPastReturn
open Set Filter Function Topology
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization ProfileAAmbientResidentCores
noncomputable section

theorem core_unique (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (eligible : Eligible B r s)
    (D E : CoreData B r U model s) : D.carrier = E.carrier := by
  apply Set.Subset.antisymm
  · exact E.maximal eligible D.carrier D.compact
      (fun z hz => D.exact_support hz) (D.invariant E.step E.step_pos.le)
  · exact D.maximal eligible E.carrier E.compact
      (fun z hz => E.exact_support hz) (E.invariant D.step D.step_pos.le)

theorem resident_image_eq_core (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (eligible : Eligible B r s)
    (D : ProfileAResidentFlowAttractor.Data U (maskFace s.val)
      (ClosedFaceFlow.flow B r U model (maskFace s.val)))
    (E : CoreData B r U model s) :
    Subtype.val '' D.residentSet = E.carrier := by
  let S := maskFace s.val
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  let R : Set (CompactBoxFlow.Box U) := Subtype.val '' D.residentSet
  have flowval (t : ℝ) (ht : 0 ≤ t) (z : Y) : (F t z).val = model.flow t z.val :=
    ClosedFaceFlow.flow_val B r U model S t ht z
  have invariant (t : ℝ) (ht : 0 ≤ t) : model.flow t '' R = R := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨F t z,D.invariant t ht ▸ mem_image_of_mem (F t) hz,flowval t ht z⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hpre : z ∈ F t '' D.residentSet := by rwa [D.invariant t ht]
      obtain ⟨y,hy,hey⟩ := hpre
      exact ⟨y.val,⟨y,hy,rfl⟩,(flowval t ht y).symm.trans (congrArg Subtype.val hey)⟩
  apply Set.Subset.antisymm
  · apply E.maximal eligible R (D.compact_residentSet.image continuous_subtype_val)
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨fun i hi => D.floor_pos.trans_le (D.lower z hz i hi),
        (ClosedFaceFlow.zero_iff U S z.val).mp z.property⟩
    · exact invariant E.step E.step_pos.le
  · let A : Set Y := Subtype.val ⁻¹' E.carrier
    have compactA : IsCompact A :=
      (E.compact.isClosed.preimage continuous_subtype_val).isCompact
    have invA : F D.sampled.step '' A = A := by
      apply Subset.antisymm
      · rintro _ ⟨y,hy,rfl⟩
        change (F D.sampled.step y).val ∈ E.carrier
        rw [flowval _ D.sampled.step_pos.le]
        exact E.invariant _ D.sampled.step_pos.le ▸ mem_image_of_mem (model.flow D.sampled.step) hy
      · intro y hy
        have hpre : y.val ∈ model.flow D.sampled.step '' E.carrier := by
          rwa [E.invariant _ D.sampled.step_pos.le]
        obtain ⟨x,hx,hexy⟩ := hpre
        let v : Y := ⟨x,(ClosedFaceFlow.zero_iff U S x).mpr (E.absent x hx)⟩
        refine ⟨v,hx,?_⟩
        apply Subtype.ext
        exact (flowval _ D.sampled.step_pos.le v).trans hexy
    have subset := ProfileAResidentMaximal.maximal U S F D
      ((ClosedFaceFlow.continuous_flow B r U model S).comp
        (continuous_const.prodMk continuous_id))
      (ClosedFaceFlow.flow_zero B r U model S) A compactA
      (fun y hy => (E.exact_support hy).1) invA
    intro z hz
    let y : Y := ⟨z,(ClosedFaceFlow.zero_iff U S z).mpr (E.absent z hz)⟩
    exact ⟨y,subset hz,rfl⟩

/-- A complete exact-support path with any positive resident past return
point already belongs to the corresponding ambient family core at time zero.
The return times are arbitrary real times tending to negative infinity. -/
theorem actual_past_return_of_available (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (ready : Available B r U model s) (eligible : Eligible B r s) (E : CoreData B r U model s)
    (path : ℝ → CompactBoxFlow.Box U) (support : ∀ t, ExactSupport U s (path t))
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (times : ℕ → ℝ) (remote : Tendsto times atTop atBot)
    (y : CompactBoxFlow.Box U) (positive : ExactSupport U s y)
    (returns : Tendsto (fun n => path (times n)) atTop (𝓝 y)) : path 0 ∈ E.carrier := by
  classical
  by_cases hs : s.val = 0
  · have hempty : maskFace s.val = ∅ := by rw [hs]; decide
    obtain ⟨z,hz⟩ := E.nonempty_iff.mpr eligible
    have he : path 0 = z := by
      apply Subtype.ext
      funext i
      have hi : i ∉ maskFace s.val := by rw [hempty]; exact Finset.notMem_empty i
      exact ((support 0).2 i hi).trans (E.absent z hz i hi).symm
    rwa [he]
  · let S := maskFace s.val
    let Y := ClosedFaceFlow.Space U S
    obtain ⟨D⟩ := ready (Nat.pos_of_ne_zero hs) eligible
    let p : ℝ → Y := fun t => ⟨path t,(ClosedFaceFlow.zero_iff U S (path t)).mpr (support t).2⟩
    let z : Y := ⟨y,(ClosedFaceFlow.zero_iff U S y).mpr positive.2⟩
    have complete' : ∀ t u, 0 ≤ u → ClosedFaceFlow.flow B r U model S u (p t) = p (t+u) := by
      intro t u hu
      apply Subtype.ext
      exact (ClosedFaceFlow.flow_val B r U model S u hu (p t)).trans (complete t u hu)
    have returns' : Tendsto (fun n => p (times n)) atTop (𝓝 z) :=
      tendsto_subtype_rng.mpr returns
    have hm := ResidentBackwardEntry.actual_past_return B r U model S D p complete'
      times remote z positive.1 returns'
    rw [← resident_image_eq_core B r U model s eligible D E]
    exact ⟨p 0,hm,rfl⟩

theorem actual_past_return_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (eligible : Eligible B r s) (E : CoreData B r U model s)
    (path : ℝ → CompactBoxFlow.Box U) (support : ∀ t, ExactSupport U s (path t))
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (times : ℕ → ℝ) (remote : Tendsto times atTop atBot)
    (y : CompactBoxFlow.Box U) (positive : ExactSupport U s y)
    (returns : Tendsto (fun n => path (times n)) atTop (𝓝 y)) : path 0 ∈ E.carrier :=
  actual_past_return_of_available B r U model s (available_of_conditions B r U conditions hU model s)
    eligible E path support complete times remote y positive returns

theorem actual_past_return (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (eligible : Eligible B r s) (E : CoreData B r U model s)
    (path : ℝ → CompactBoxFlow.Box U) (support : ∀ t, ExactSupport U s (path t))
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (times : ℕ → ℝ) (remote : Tendsto times atTop atBot)
    (y : CompactBoxFlow.Box U) (positive : ExactSupport U s y)
    (returns : Tendsto (fun n => path (times n)) atTop (𝓝 y)) : path 0 ∈ E.carrier :=
  actual_past_return_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq) hU model s eligible E path
    support complete times remote y positive returns

theorem no_interior_past_return (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (eligible : Eligible B r s) (E : CoreData B r U model s)
    (path : ℝ → CompactBoxFlow.Box U) (support : ∀ t, ExactSupport U s (path t))
    (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (outside : path 0 ∉ E.carrier) (times : ℕ → ℝ) (remote : Tendsto times atTop atBot)
    (y : CompactBoxFlow.Box U) (positive : ExactSupport U s y) :
    ¬ Tendsto (fun n => path (times n)) atTop (𝓝 y) :=
  fun returns => outside (actual_past_return B r q U hB hq heq hU model s eligible E
    path support complete times remote y positive returns)

end
end Maths.SixSpeciesClassification.ProfileAAmbientPastReturn

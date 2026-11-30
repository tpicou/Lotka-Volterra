import Maths.SixSpeciesClassification.ProfileAResidentMaximal

/-! One finite family of actual resident cores in the common ambient box.
The empty support is represented by the zero equilibrium. -/
namespace Maths.SixSpeciesClassification.ProfileAAmbientResidentCores
open Set Filter Function Topology
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
noncomputable section

def Eligible (B : Interaction) (r : State) (s : Fin 64) : Prop :=
  s.val < 63 ∧ Physical B r s.val

def ExactSupport (U : State) (s : Fin 64) (z : CompactBoxFlow.Box U) : Prop :=
  (∀ i ∈ maskFace s.val, 0 < z.val i) ∧ (∀ i ∉ maskFace s.val, z.val i = 0)

structure CoreData (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (s : Fin 64) where
  carrier : Set (CompactBoxFlow.Box U)
  compact : IsCompact carrier
  nonempty_iff : carrier.Nonempty ↔ Eligible B r s
  invariant : ∀ t ≥ 0, model.flow t '' carrier = carrier
  step : ℝ
  step_pos : 0 < step
  floor : ℝ
  floor_pos : 0 < floor
  lower : ∀ z ∈ carrier, ∀ i ∈ maskFace s.val, floor ≤ z.val i
  absent : ∀ z ∈ carrier, ∀ i ∉ maskFace s.val, z.val i = 0
  attracts : Eligible B r s → ∀ z, ExactSupport U s z →
    ∀ O, IsOpen O → carrier ⊆ O → ∀ᶠ t : ℝ in atTop, model.flow t z ∈ O
  maximal : Eligible B r s → ∀ A : Set (CompactBoxFlow.Box U), IsCompact A →
    (∀ z ∈ A, ExactSupport U s z) → model.flow step '' A = A → A ⊆ carrier

theorem CoreData.exact_support {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U} {s : Fin 64}
    (D : CoreData B r U model s) {z : CompactBoxFlow.Box U} (hz : z ∈ D.carrier) :
    ExactSupport U s z :=
  ⟨fun i hi => D.floor_pos.trans_le (D.lower z hz i hi),D.absent z hz⟩

theorem CoreData.empty_of_ineligible {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U} {s : Fin 64}
    (D : CoreData B r U model s) (hs : ¬Eligible B r s) : D.carrier = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact hs (D.nonempty_iff.mp ⟨z,hz⟩)

/-- A nonempty feasible support has an ambient core whenever its restricted flow has a trapping attractor. -/
def Available (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (s : Fin 64) : Prop :=
  0 < s.val → Eligible B r s → Nonempty (ProfileAResidentFlowAttractor.Data U (maskFace s.val)
    (ClosedFaceFlow.flow B r U model (maskFace s.val)))

theorem available_of_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (s : Fin 64) :
    Available B r U model s := fun hs e =>
  ProfileAResidentFlowAttractor.exists_data_of_face_conditions B r U conditions hU model s.val hs e.1 e.2

private theorem positive_core_of_available (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (hs : 0 < s.val) (eligible : Eligible B r s)
    (ready : Available B r U model s) :
    Nonempty (CoreData B r U model s) := by
  classical
  let S := maskFace s.val
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  obtain ⟨D⟩ := ready hs eligible
  let R : Set (CompactBoxFlow.Box U) := Subtype.val '' D.residentSet
  have flowval (t : ℝ) (ht : 0 ≤ t) (z : Y) : (F t z).val = model.flow t z.val :=
    ClosedFaceFlow.flow_val B r U model S t ht z
  have invariant (t : ℝ) (ht : 0 ≤ t) : model.flow t '' R = R := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨F t z,?_,flowval t ht z⟩
      exact D.invariant t ht ▸ mem_image_of_mem (F t) hz
    · rintro _ ⟨z,hz,rfl⟩
      have hpre : z ∈ F t '' D.residentSet := by rwa [D.invariant t ht]
      obtain ⟨y,hy,hey⟩ := hpre
      exact ⟨y.val,⟨y,hy,rfl⟩,(flowval t ht y).symm.trans (congrArg Subtype.val hey)⟩
  refine ⟨{
    carrier := R
    compact := D.compact_residentSet.image continuous_subtype_val
    nonempty_iff := ⟨fun _ => eligible,fun _ => D.nonempty_residentSet.image _⟩
    invariant := invariant
    step := D.sampled.step
    step_pos := D.sampled.step_pos
    floor := D.floor
    floor_pos := D.floor_pos
    lower := ?_
    absent := ?_
    attracts := ?_
    maximal := ?_
  }⟩
  · rintro _ ⟨z,hz,rfl⟩ i hi
    exact D.lower z hz i hi
  · rintro _ ⟨z,hz,rfl⟩ i hi
    exact (ClosedFaceFlow.zero_iff U S z.val).mp z.property i hi
  · intro _ z hz O hO hRO
    let y : Y := ⟨z,(ClosedFaceFlow.zero_iff U S z).mpr hz.2⟩
    have hnear := D.attracts y hz.1 (Subtype.val ⁻¹' O)
      (hO.preimage continuous_subtype_val) (fun v hv => hRO ⟨v,hv,rfl⟩)
    filter_upwards [hnear,eventually_ge_atTop (0:ℝ)] with t ht ht0
    change (F t y).val ∈ O at ht
    rwa [flowval t ht0 y] at ht
  · intro _ A hA exactA invA z hz
    let A' : Set Y := Subtype.val ⁻¹' A
    have compactA : IsCompact A' :=
      (hA.isClosed.preimage continuous_subtype_val).isCompact
    have invA' : F D.sampled.step '' A' = A' := by
      apply Subset.antisymm
      · rintro _ ⟨y,hy,rfl⟩
        change (F D.sampled.step y).val ∈ A
        rw [flowval _ D.sampled.step_pos.le]
        exact invA ▸ mem_image_of_mem (model.flow D.sampled.step) hy
      · intro y hy
        have hpre : y.val ∈ model.flow D.sampled.step '' A := by rwa [invA]
        obtain ⟨x,hx,hexy⟩ := hpre
        let v : Y := ⟨x,(ClosedFaceFlow.zero_iff U S x).mpr (exactA x hx).2⟩
        refine ⟨v,hx,?_⟩
        apply Subtype.ext
        exact (flowval _ D.sampled.step_pos.le v).trans hexy
    have subset := ProfileAResidentMaximal.maximal U S F D
      ((ClosedFaceFlow.continuous_flow B r U model S).comp
        (continuous_const.prodMk continuous_id))
      (ClosedFaceFlow.flow_zero B r U model S) A' compactA
      (fun y hy => (exactA y.val hy).1) invA'
    let y : Y := ⟨z,(ClosedFaceFlow.zero_iff U S z).mpr (exactA z hz).2⟩
    exact ⟨y,subset hz,rfl⟩

private theorem zero_core (B : Interaction) (r U : State) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) :
    Nonempty (CoreData B r U model 0) := by
  have hempty : maskFace 0 = ∅ := by decide
  have eligible : Eligible B r 0 := by
    refine ⟨by decide,?_⟩
    change ∀ i ∈ maskFace 0, 0 < formalFace B r (maskFace 0) i
    simp [hempty]
  let zero : CompactBoxFlow.Box U := ⟨0,⟨fun _ => le_rfl,fun i => (hU i).le⟩⟩
  have keepzero (t : ℝ) (ht : 0 ≤ t) : model.flow t zero = zero := by
    have hz : ClosedFaceFlow.outsideSum U ∅ zero = 0 := by
      apply (ClosedFaceFlow.zero_iff U ∅ zero).mpr
      intro i hi
      rfl
    have h := ClosedFaceFlow.keep B r U model ∅ t ht zero hz
    apply Subtype.ext
    funext i
    exact (ClosedFaceFlow.zero_iff U ∅ _).mp h i (by simp)
  have point (z : CompactBoxFlow.Box U) (hz : ExactSupport U 0 z) : z = zero := by
    apply Subtype.ext
    funext i
    exact hz.2 i (by change i ∉ maskFace 0; rw [hempty]; exact Finset.notMem_empty i)
  refine ⟨{
    carrier := {zero}
    compact := isCompact_singleton
    nonempty_iff := ⟨fun _ => eligible,fun _ => singleton_nonempty zero⟩
    invariant := fun t ht => by simp only [image_singleton,keepzero t ht]
    step := 1
    step_pos := zero_lt_one
    floor := 1
    floor_pos := zero_lt_one
    lower := ?_
    absent := ?_
    attracts := ?_
    maximal := ?_
  }⟩
  · intro z hz i hi
    have hempty' : maskFace (0 : Fin 64).val = ∅ := hempty
    rw [hempty'] at hi
    exact False.elim (Finset.notMem_empty i hi)
  · intro z hz i hi
    have he : z = zero := hz
    rw [he]
    rfl
  · intro _ z hz O hO hcontains
    rw [point z hz]
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [keepzero t ht]
    exact hcontains (mem_singleton zero)
  · intro _ A hA hsupport hinv z hz
    exact point z (hsupport z hz)

private theorem empty_core (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (s : Fin 64) (hs : ¬Eligible B r s) : Nonempty (CoreData B r U model s) := by
  refine ⟨{
    carrier := ∅
    compact := isCompact_empty
    nonempty_iff := ⟨fun h => False.elim (Set.not_nonempty_empty h),fun h => False.elim (hs h)⟩
    invariant := fun _ _ => image_empty _
    step := 1
    step_pos := zero_lt_one
    floor := 1
    floor_pos := zero_lt_one
    lower := fun _ h => False.elim h
    absent := fun _ h => False.elim h
    attracts := fun h => False.elim (hs h)
    maximal := fun h => False.elim (hs h)
  }⟩

theorem exists_core_of_available (B : Interaction) (r U : State)
    (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (s : Fin 64)
    (ready : Available B r U model s) :
    Nonempty (CoreData B r U model s) := by
  classical
  by_cases eligible : Eligible B r s
  · by_cases hs : s.val = 0
    · have hs0 : s = 0 := Fin.ext hs
      subst s
      exact zero_core B r U hU model
    · exact positive_core_of_available B r U model s (Nat.pos_of_ne_zero hs) eligible ready
  · exact empty_core B r U model s eligible

theorem exists_core_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (s : Fin 64) :
    Nonempty (CoreData B r U model s) :=
  exists_core_of_available B r U hU model s (available_of_conditions B r U conditions hU model s)

theorem exists_core (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (s : Fin 64) :
    Nonempty (CoreData B r U model s) :=
  exists_core_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq) hU model s

abbrev Data (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) :=
  (s : Fin 64) → CoreData B r U model s

/-- A single finite ambient family, including support zero and empty invalid
entries, is constructed from the original Profile A hypotheses. -/
theorem exists_data_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) :
    Nonempty (Data B r U model) :=
  ⟨fun s => Classical.choice (exists_core_of_face_conditions B r U conditions hU model s)⟩

theorem exists_data (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) :
    Nonempty (Data B r U model) :=
  exists_data_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq) hU model

end
end Maths.SixSpeciesClassification.ProfileAAmbientResidentCores

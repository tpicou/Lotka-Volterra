import Maths.SixSpeciesClassification.ProfileAGlobalMixtures

/-! Relative permanence on a selected resident face from its actual
finite physical-face mixture condition. All populations outside the face
are identically zero. This supplies resident dynamics for the boundary
assembly; it is not a whole-system permanence theorem. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.RelativeFacePersistence
open ProfileAFormalFaces ProfileARealization PositiveEquilibriumNormalization
open ResidentMeanBridge
noncomputable section

def extendState (S : Face) (x : S → ℝ) : State :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else 0

theorem growth_extend (B : Interaction) (r : State) (S : Face) (x : S → ℝ)
    (i : Fin 6) :
    growth B r (extendState S x) i = r i + ∑ j : S, B i j * x j := by
  change r i + (∑ j, B i j * extendState S x j) =
    r i + (∑ j : S, B i j * x j)
  congr 1
  calc
    (∑ j, B i j * extendState S x j) = ∑ j ∈ S, B i j * extendState S x j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      simp [extendState,hj]
    _ = ∑ j : S, B i j * extendState S x j := (Finset.sum_coe_sort S _).symm
    _ = ∑ j : S, B i j * x j := by
      apply Finset.sum_congr rfl
      intro j _
      simp [extendState,j.property]

def RelativePhysical (B : Interaction) (r : State) (S T : Face) : Prop :=
  T ⊂ S ∧ ∀ i ∈ T, 0 < formalFace B r T i

def RelativeEscapes (B : Interaction) (r : State) (S : Face) : Prop :=
  ∀ w : Face → ℝ, (∀ T, 0 ≤ w T) →
    (∀ T, ¬ RelativePhysical B r S T → w T = 0) → 0 < ∑ T, w T →
    ∃ i : S, 0 < ∑ T, w T * formalRate B r T i

theorem common_weights (B : Interaction) (r : State) (S : Face)
    (escape : RelativeEscapes B r S) :
    ∃ p : S → ℝ, (∀ i, 0 < p i) ∧ ∀ T : Face,
      RelativePhysical B r S T → 0 < ∑ i : S, p i * formalRate B r T i :=
  FiniteGrowthSeparation.positive_weights_of_selected_mixtures
    (fun (T : Face) (i : S) => formalRate B r T i) (RelativePhysical B r S) escape

/-- A relative formal-face certificate is a genuine physical-face
certificate for the subsystem, including its empty boundary face. -/
theorem face_weights_of_principal (B : Interaction) (r : State) (S : Face) (p : S → ℝ)
    (hB : PrincipalGrowth.PrincipalPositive 6 (-B))
    (weights : ∀ T : Face, RelativePhysical B r S T →
      0 < ∑ i : S, p i * formalRate B r T i) :
    FaceWeightedBoundary.FaceWeights (fun i j : S => B i j) (fun i : S => r i) p := by
  classical
  intro T hT x hresident habsent
  let R : Face := T.image (fun i : S => (i : Fin 6))
  have hRS : R ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  have hneq : R ≠ S := by
    intro heq
    apply hT
    apply Finset.eq_univ_of_forall
    intro i
    have hi : (i : Fin 6) ∈ R :=
      (congrArg (fun A : Face => (i : Fin 6) ∈ A) heq).mpr i.property
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    have hji' : j = i := Subtype.ext hji
    simpa only [hji'] using hj
  have absent (i : Fin 6) (hi : i ∉ R) : extendState S x i = 0 := by
    by_cases hiS : i ∈ S
    · have hiT : (⟨i,hiS⟩ : S) ∉ T := by
        intro h
        exact hi (Finset.mem_image.mpr ⟨⟨i,hiS⟩,h,rfl⟩)
      simp [extendState,hiS,habsent _ hiT]
    · simp [extendState,hiS]
  have resident (i : Fin 6) (hi : i ∈ R) : growth B r (extendState S x) i = 0 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    simpa only [growth_extend,affineGrowth] using (hresident j hj).2
  have heq := formalFace_unique_of_principal B r hB R (extendState S x) absent resident
  have phys : RelativePhysical B r S R := by
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hRS,hneq⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [← heq]
    simpa [extendState,j.property] using (hresident j hj).1
  have hw := weights R phys
  simpa only [formalRate,← heq,growth_extend,affineGrowth] using hw

theorem face_weights (B : Interaction) (r : State) (S : Face) (p : S → ℝ)
    (hB : RealizesCanonical B)
    (weights : ∀ T : Face, RelativePhysical B r S T →
      0 < ∑ i : S, p i * formalRate B r T i) :
    FaceWeightedBoundary.FaceWeights (fun i j : S => B i j) (fun i : S => r i) p :=
  face_weights_of_principal B r S p (ProfileAPrincipalMinors.original_principal_positive B hB) weights

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X]

/-- Every compact actual LV flow lying in S is uniformly persistent
relative to S once the finite relative mixture condition is supplied.
The lower bound is obtained from the existing boundary repeller theorem,
not included among the inputs. -/
theorem persistence_on_face (B : Interaction) (r : State) (S : Face)
    (hS : S.Nonempty) (hB : RealizesCanonical B)
    (escape : RelativeEscapes B r S)
    (v : Fin 6 → X →ᵇ ℝ) (F : ℝ → X → X)
    (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (hn : ∀ i x, 0 ≤ v i x) (outside : ∀ i, i ∉ S → ∀ x, v i x = 0)
    (hode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => v i (F s x))
      (v i (F t x) * affineGrowth B r (fun j => v j (F t x)) i) t) :
    ∃ d > (0:ℝ), ∀ x, (∀ i ∈ S, 0 < v i x) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ v i (F t x) := by
  classical
  let : Nonempty S := hS.to_subtype
  obtain ⟨p,hp,weights⟩ := common_weights B r S escape
  let w : S → X →ᵇ ℝ := fun i => v i
  let C := fun i j : S => B i j
  let a := fun i : S => r i
  have rates (x : X) (i : S) :
      affineGrowth B r (fun j => v j x) i = affineGrowth C a (fun j => w j x) i := by
    have ext : extendState S (fun j => w j x) = fun j => v j x := by
      funext j
      by_cases hj : j ∈ S
      · simp [extendState,hj,w]
      · simp [extendState,hj,outside j hj x]
    simpa only [ext,growth,affineGrowth,C,a,w] using
      growth_extend B r S (fun j => w j x) i
  have ode : ∀ i x, ∀ t > 0, HasDerivAt (fun s => w i (F s x))
      (w i (F t x) * affineGrowth C a (fun j => w j (F t x)) i) t := by
    intro i x t ht
    simpa only [rates,w] using hode i x t ht
  obtain ⟨T,hT,block⟩ := FaceWeightedBoundary.exists_boundary_block C a p hp
    (face_weights B r S p hB weights) w F hF h0 hadd (fun i x => hn i x) ode
  let g := rateFunction C a w
  obtain ⟨η,hη,product⟩ := RealMonomialPersistence.persistence_of_boundary_block
    F hF h0 hadd p hp w g (fun i x => hn i x)
    (by simpa only [g,rateFunction_apply] using ode) hT
    (by simpa only [g,rateFunction_apply] using block)
  obtain ⟨d,hd,coords⟩ := RealMonomialPersistence.coordinates_of_value
    p hp w (fun i x => hn i x) hη
  refine ⟨d,hd,fun x hx => ?_⟩
  filter_upwards [product x (fun i => hx i i.property)] with t ht i hi
  exact coords _ ht ⟨i,hi⟩

/-- Apply relative persistence to the closed invariant S-face of the
already constructed actual box semiflow. The box may be the single
absorbing model used for the full Profile A system. -/
theorem box_face_persistence (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (S : Face) (hS : S.Nonempty) (hB : RealizesCanonical B)
    (escape : RelativeEscapes B r S) :
    ∃ d > (0:ℝ), ∀ z : CompactBoxFlow.Box U,
      (∀ i, i ∉ S → z.val i = 0) → (∀ i ∈ S, 0 < z.val i) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ S, d ≤ (model.flow t z).val i := by
  classical
  let v := ProfileACompactFlow.populations U
  let V := fun z : CompactBoxFlow.Box U => ∑ i ∈ Finset.univ \ S, v i z
  have hn : ∀ i z, 0 ≤ v i z := ProfileACompactFlow.populations_nonnegative U
  have hV : Continuous V := continuous_finsetSum _ (fun i _ => (v i).continuous)
  have zero_iff (z : CompactBoxFlow.Box U) :
      V z = 0 ↔ ∀ i, i ∉ S → v i z = 0 := by
    dsimp only [V]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i z)]
    simp
  have preserve (i : Fin 6) (t : ℝ) (ht : 0 ≤ t) (z : CompactBoxFlow.Box U)
      (hz : v i z = 0) : v i (model.flow t z) = 0 := by
    have path : Continuous fun s => v i (model.flow s z) :=
      (v i).continuous.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
    let g := ProfileAPermanenceCriterion.rates B r U
    have rate : Continuous fun s => g i (model.flow s z) :=
      (g i).continuous.comp (model.continuous.comp (continuous_id.prodMk continuous_const))
    have he := TerminalTrap.coordinate_evolution
      (fun s => v i (model.flow s z)) (fun s => g i (model.flow s z)) path rate ht
      (fun s hs => ProfileACompactFlow.populations_ode B r U model i z s hs.1)
    simpa only [model.zero,hz,zero_mul] using he
  have keep : ∀ t ≥ 0, ∀ z, V z = 0 → V (model.flow t z) = 0 := by
    intro t ht z hz
    apply (zero_iff _).mpr
    intro i hi
    exact preserve i t ht z ((zero_iff z).mp hz i hi)
  let Y := {z : CompactBoxFlow.Box U // V z = 0}
  let H := BoundaryRepulsion.zeroFlow model.flow V keep
  let : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (isClosed_eq hV continuous_const).isCompact
  let w : Fin 6 → Y →ᵇ ℝ :=
    fun i => (v i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩
  have wval (i : Fin 6) (z : Y) : w i z = v i z.val := rfl
  have hH : Continuous (Function.uncurry H) :=
    BoundaryRepulsion.zeroFlow_continuous model.flow V keep model.continuous
  have hH0 (z : Y) : H 0 z = z := by
    apply Subtype.ext
    change model.flow (max 0 0) z.val = z.val
    simpa using model.zero z.val
  have hHadd := BoundaryRepulsion.zeroFlow_add model.flow V keep model.add
  have hode : ∀ i z, ∀ t > 0, HasDerivAt (fun s => w i (H s z))
      (w i (H t z) * affineGrowth B r (fun j => w j (H t z)) i) t := by
    intro i z t ht
    have heq : (fun s => w i (H s z)) =ᶠ[𝓝 t]
        (fun s => v i (model.flow s z.val)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      change v i (model.flow (max s 0) z.val) = v i (model.flow s z.val)
      rw [max_eq_left hs.le]
    have hd := (ProfileACompactFlow.populations_ode B r U model i z.val t ht).congr_of_eventuallyEq heq
    simpa only [wval,H,BoundaryRepulsion.zeroFlow,max_eq_left ht.le] using hd
  obtain ⟨d,hd,bounds⟩ := persistence_on_face B r S hS hB escape w H hH hH0 hHadd
    (fun i z => hn i z.val)
    (fun i hi z => (zero_iff z.val).mp z.property i hi) hode
  refine ⟨d,hd,fun z hz hp => ?_⟩
  have hVz : V z = 0 := (zero_iff z).mpr hz
  filter_upwards [eventually_ge_atTop (0:ℝ), bounds ⟨z,hVz⟩ hp] with t ht hb i hi
  change d ≤ v i (model.flow t z)
  simpa only [wval,H,BoundaryRepulsion.zeroFlow,max_eq_left ht] using hb i hi

end
end Maths.SixSpeciesClassification.RelativeFacePersistence

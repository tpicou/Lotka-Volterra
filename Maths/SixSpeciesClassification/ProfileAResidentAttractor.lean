import Maths.SixSpeciesClassification.ProfileAResidentPersistence
import Maths.SixSpeciesClassification.ClosedFaceFlow
import Maths.SixSpeciesClassification.CompactResidentTrapping
import Maths.SixSpeciesClassification.CompactTrappingAttractor

/-! Construct a positive compact trapping core and its maximal invariant
set for an actual sampled resident-face flow. All finite weight and growth
block inputs are derived from the original Profile A hypotheses. -/

open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Maths.SixSpeciesClassification.ProfileAResidentAttractor
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization ResidentMeanBridge
noncomputable section

structure Data (U : State) (S : Face)
    (F : ℝ → ClosedFaceFlow.Space U S → ClosedFaceFlow.Space U S) where
  step : ℝ
  step_pos : 0 < step
  floor : ℝ
  floor_pos : 0 < floor
  core : Set (ClosedFaceFlow.Space U S)
  compact_core : IsCompact core
  nonempty_core : core.Nonempty
  core_lower : ∀ z ∈ core, ∀ i ∈ S, floor ≤ z.val.val i
  strict_trapping : F step '' core ⊆ interior core
  enters_core : ∀ z, (∀ i ∈ S, 0 < z.val.val i) →
    ∃ N : ℕ, ∀ n ≥ N, (F step)^[n] z ∈ core
  residentSet : Set (ClosedFaceFlow.Space U S)
  residentSet_eq : residentSet = CompactTrappingAttractor.attractor (F step) core
  compact_residentSet : IsCompact residentSet
  nonempty_residentSet : residentSet.Nonempty
  invariant_step : F step '' residentSet = residentSet
  inside_core : residentSet ⊆ interior core
  attracts_core : ∀ O, IsOpen O → residentSet ⊆ O →
    ∀ᶠ n : ℕ in atTop, (F step)^[n] '' core ⊆ O

theorem exists_data_of_trapping (B : Interaction) (r U : State) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U) (S : Face)
    (T : ℝ) (hT : 0 < T) (V : ClosedFaceFlow.Space U S → ℝ) (hV : Continuous V)
    (η d : ℝ) (hd : 0 < d)
    (coords : ∀ z, η ≤ V z → ∀ i ∈ S, d ≤ z.val.val i)
    (trap : ∀ z, η ≤ V z → η < V (ClosedFaceFlow.flow B r U model S T z))
    (enters : ∀ z : ClosedFaceFlow.Space U S, (∀ i ∈ S, 0 < z.val.val i) →
      ∃ N : ℕ, ∀ n ≥ N, η ≤ V ((ClosedFaceFlow.flow B r U model S T)^[n] z)) :
    Nonempty (Data U S (ClosedFaceFlow.flow B r U model S)) := by
  classical
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  have hF := ClosedFaceFlow.continuous_flow B r U model S
  let K : Set Y := {z | η ≤ V z}
  have hK : IsCompact K := (isClosed_le continuous_const hV).isCompact
  let x : State := fun i => if i ∈ S then U i/2 else 0
  have hxbox : x ∈ Icc (0:State) U := by
    constructor <;> intro i <;> dsimp [x] <;> split_ifs <;> linarith [hU i]
  let zbox : CompactBoxFlow.Box U := ⟨x,hxbox⟩
  have hzbox : ClosedFaceFlow.outsideSum U S zbox = 0 := by
    apply (ClosedFaceFlow.zero_iff U S zbox).mpr
    intro i hi
    simp [zbox,x,hi]
  let z : Y := ⟨zbox,hzbox⟩
  have hzpos (i : Fin 6) (hi : i ∈ S) : 0 < z.val.val i := by
    change 0 < x i
    simp [x,hi,hU i]
  obtain ⟨N,hN⟩ := enters z hzpos
  have hKne : K.Nonempty := ⟨(F T)^[N] z,hN N le_rfl⟩
  have strict_trapping : F T '' K ⊆ interior K := by
    rintro _ ⟨y,hy,rfl⟩
    exact interior_maximal (fun y (hy : η < V y) => hy.le)
      (isOpen_lt continuous_const hV) (trap y hy)
  have keep : MapsTo (F T) K K := fun y hy => (trap y hy).le
  let M := CompactTrappingAttractor.attractor (F T) K
  have hFT : Continuous (F T) := hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hMc,hMn⟩ := CompactTrappingAttractor.compact_nonempty (F T) hFT hK hKne keep
  exact ⟨{
    step := T
    step_pos := hT
    floor := d
    floor_pos := hd
    core := K
    compact_core := hK
    nonempty_core := hKne
    core_lower := fun y hy i hi => coords y hy i hi
    strict_trapping := strict_trapping
    enters_core := enters
    residentSet := M
    residentSet_eq := rfl
    compact_residentSet := hMc
    nonempty_residentSet := hMn
    invariant_step := CompactTrappingAttractor.image_eq (F T) hFT hK keep
    inside_core := CompactTrappingAttractor.subset_interior (F T) strict_trapping
    attracts_core := fun O hO hMO => CompactTrappingAttractor.attracts_core (F T) hFT hK keep hO hMO
  }⟩

theorem exists_data_of_escape (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (escape : RelativeFacePersistence.RelativeEscapes B r (maskFace outer)) :
    Nonempty (Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) := by
  classical
  let S := maskFace outer
  have finite_nonempty : ∀ s : Fin 63, 0 < s.val → (maskFace s.val).Nonempty := by decide
  have hS : S.Nonempty := finite_nonempty ⟨outer,houterhi⟩ houterlo
  let : Nonempty S := hS.to_subtype
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  have hF := ClosedFaceFlow.continuous_flow B r U model S
  have h0 := ClosedFaceFlow.flow_zero B r U model S
  have hadd := ClosedFaceFlow.flow_add B r U model S
  let C := fun i j : S => B i j
  let a := fun i : S => r i
  let v : S → Y →ᵇ ℝ := fun i => ClosedFaceFlow.populations U S i
  have hn : ∀ i z, 0 ≤ v i z := fun i z => z.val.property.1 i
  have rates (z : Y) (i : S) :
      affineGrowth B r (fun j => ClosedFaceFlow.populations U S j z) i =
      affineGrowth C a (fun j => v j z) i := by
    have ext : RelativeFacePersistence.extendState S (fun j => v j z) =
        fun j => ClosedFaceFlow.populations U S j z := by
      funext j
      by_cases hj : j ∈ S
      · simp [RelativeFacePersistence.extendState,hj,v]
      · have hz := (ClosedFaceFlow.zero_iff U S z.val).mp z.property j hj
        simp [RelativeFacePersistence.extendState,hj]
        exact hz.symm
    simpa only [ext,growth,affineGrowth,C,a] using
      RelativeFacePersistence.growth_extend B r S (fun j => v j z) i
  have ode : ∀ i z, ∀ t > 0, HasDerivAt (fun s => v i (F s z))
      (v i (F t z) * affineGrowth C a (fun j => v j (F t z)) i) t := by
    intro i z t ht
    simpa only [rates,v,F] using ClosedFaceFlow.populations_ode B r U model S i z t ht
  obtain ⟨p,hp,weights⟩ := RelativeFacePersistence.common_weights B r S
    escape
  obtain ⟨T,hT,block⟩ := FaceWeightedBoundary.exists_boundary_block C a p hp
    (RelativeFacePersistence.face_weights_of_principal B r S p principal weights) v F hF h0 hadd hn ode
  let V := RealMonomialPersistence.value p v
  let g := rateFunction C a v
  let m := fun z => Real.exp (∫ t in (0:ℝ)..T, ∑ i, p i * g i (F t z))
  have hV : Continuous V := RealMonomialPersistence.continuous_value p hp v
  have hm : Continuous m := Real.continuous_exp.comp
    (BoundaryRepulsion.continuous_orbit_integral F hF
      (fun z => ∑ i, p i * g i z)
      (continuous_finsetSum _ (fun i _ => continuous_const.mul (g i).continuous)) hT.le)
  have evolve (z : Y) : V (F T z) = m z * V z := by
    simpa only [V,m,mul_comm] using RealMonomialPersistence.evolution F hF h0 p v g hn
      (by simpa only [g,rateFunction_apply] using ode) T hT.le z
  obtain ⟨η,hη,trap,enters⟩ := CompactResidentTrapping.exists_trapping_threshold
    (F T) V m hV hm (RealMonomialPersistence.value_nonnegative p v hn)
    (fun _ => Real.exp_pos _) evolve (by
      intro z hz
      apply Real.one_lt_exp_iff.mpr
      have hzero := (RealMonomialPersistence.value_eq_zero_iff p hp v hn z).mp hz
      simpa only [g,rateFunction_apply] using block z hzero)
  obtain ⟨d,hd,coords⟩ := RealMonomialPersistence.coordinates_of_value p hp v hn hη
  exact exists_data_of_trapping B r U hU model S T hT V hV η d hd
    (fun z hz i hi => coords z hz ⟨i,hi⟩) trap
    (fun z hz => enters z (RealMonomialPersistence.value_positive p v z (fun i => hz i i.property)))

theorem exists_data_of_face_conditions (B : Interaction) (r U : State)
    (conditions : ProfileAResidentPersistence.FaceConditions B r) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (houter : Physical B r outer) :
    Nonempty (Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) :=
  exists_data_of_escape B r U conditions.principal hU model outer houterlo houterhi
    (conditions.escape outer houterlo houterhi houter)

theorem exists_data (B : Interaction) (r q U : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (outer : Nat) (houterlo : 0 < outer) (houterhi : outer < 63)
    (houter : Physical B r outer) :
    Nonempty (Data U (maskFace outer) (ClosedFaceFlow.flow B r U model (maskFace outer))) :=
  exists_data_of_face_conditions B r U
    (ProfileAResidentPersistence.canonical_conditions B r q hB hq heq) hU model outer houterlo houterhi
    houter

end
end Maths.SixSpeciesClassification.ProfileAResidentAttractor

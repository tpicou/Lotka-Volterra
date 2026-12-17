import Maths.SixSpeciesClassification.Hybrid.Chain
import Maths.SixSpeciesClassification.Hybrid.Endpoints

/-! Adapted from ResidentFacetInduction. Only faces containing the terminal
prefix need attractors. A boundary chain is localized only after a saturated
law has forced all its points to contain the prefix. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction
open ProfileARowCertificates ProfileAAmbientResidentCores
open ProfileARealization PositiveEquilibriumNormalization ResidentMeanBridge
open ProfileAAmbientConnections (Patch)
noncomputable section

variable (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (acyclic : ¬ Cycle (feasible B r) (rate B r) (chosen B r))
    (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)

def facePhase (S : Hybrid.Face) : Phase B r (ClosedFaceFlow.Space U S) where
  F := ClosedFaceFlow.flow B r U model S
  v := ClosedFaceFlow.populations U S
  continuous := ClosedFaceFlow.continuous_flow B r U model S
  zero := ClosedFaceFlow.flow_zero B r U model S
  add := ClosedFaceFlow.flow_add B r U model S
  nn := fun i z => z.val.property.1 i
  ode := by
    intro i z t ht
    simpa only [rateFunction_apply] using ClosedFaceFlow.populations_ode B r U model S i z t ht

include principal acyclic

private theorem boundary_core (s : Fin 64)
    (available : ∀ a : Fin 64, chosen B r ⊆ maskFace a.val →
      (maskFace a.val).card < (maskFace s.val).card → Available B r U model a)
    (D : Patch B r U model)
    (K : TopologicalSpace.NonemptyCompacts (ClosedFaceFlow.Space U (maskFace s.val)))
    (chain : CompactChainLimits.InternallyChainTransitive (ClosedFaceFlow.flow B r U model (maskFace s.val) 1) (K : Set _))
    (fixed : ClosedFaceFlow.flow B r U model (maskFace s.val) 1 '' (K : Set _) = (K : Set _))
    (prefixIn : ∀ z ∈ (K : Set (ClosedFaceFlow.Space U (maskFace s.val))),
      ∀ i ∈ chosen B r, 0 < z.val.val i)
    (boundary : ∀ z ∈ (K : Set (ClosedFaceFlow.Space U (maskFace s.val))), ∃ i ∈ maskFace s.val, z.val.val i = 0) :
    ∃ a : Fin 64, maskFace a.val ⊂ maskFace s.val ∧
      ∀ z ∈ CompactFlowHull.hull (ClosedFaceFlow.flow B r U model (maskFace s.val)) 1 (K : Set _),
        z.val ∈ D.carrier a := by
  classical
  let S := maskFace s.val
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  let A := (Subtype.val : Y → CompactBoxFlow.Box U) '' (K : Set _)
  have val (z : Y) := ClosedFaceFlow.flow_val B r U model S 1 zero_le_one z
  have fixedA : model.flow 1 '' A = A := by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨F 1 z,fixed ▸ mem_image_of_mem (F 1) hz,val z⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,hy,eq⟩ := (show z ∈ F 1 '' (K : Set _) by rwa [fixed])
      exact ⟨y.val,⟨y,hy,rfl⟩,(val y).symm.trans (congrArg Subtype.val eq)⟩
  have chainA : CompactChainLimits.InternallyChainTransitive (model.flow 1) A := by
    rintro ε hε _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨n,hn,p,hp,hq,inside,jump⟩ := chain ε hε _ hx _ hy
    refine ⟨n,hn,fun j => (p j).val,congrArg Subtype.val hp,congrArg Subtype.val hq,
      fun j hj => ⟨p j,inside j hj,rfl⟩,?_⟩
    intro j hj
    rw [← val]
    exact jump j hj
  have support (z : Y) (hz : z ∈ (K : Set _)) : ProfileAStateSupport.support U z.val ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    have outside := (ClosedFaceFlow.zero_iff U S z.val).mp z.property
    refine ⟨fun i hi => by
      by_contra h
      exact ((ProfileAStateSupport.mem_support U z.val i).mp hi).ne' (outside i h),?_⟩
    obtain ⟨i,hi,zero⟩ := boundary z hz
    intro eq
    exact ((ProfileAStateSupport.mem_support U z.val i).mp (eq.symm ▸ hi)).ne' zero
  obtain ⟨a,only⟩ := core_of_small_set B r U principal (chosen B r) acyclic model D
    S.card available A (K.isCompact.image continuous_subtype_val) (K.nonempty.image _)
    fixedA chainA
    (by rintro _ ⟨z,hz,rfl⟩; exact prefixIn z hz)
    (by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨i,_,hi⟩ := boundary z hz
      exact ⟨i,hi⟩)
    (by rintro _ ⟨z,hz,rfl⟩; exact Finset.card_lt_card (support z hz))
  obtain ⟨z,hz⟩ := K.nonempty
  have id := ProfileAStateSupport.exact_support_index U z.val a (D.exact_support a z.val (only ⟨z,hz,rfl⟩))
  have face := ProfileAStateSupport.index_face U z.val
  rw [id] at face
  refine ⟨a,face ▸ support z hz,?_⟩
  rintro _ ⟨t,ht,w,hw,rfl⟩
  rw [ClosedFaceFlow.flow_val B r U model S t ht.1]
  exact D.invariant a t ht.1 ▸ mem_image_of_mem (model.flow t) (only ⟨w,hw,rfl⟩)

include hU

private theorem available_step (s : Fin 64) (contains : chosen B r ⊆ maskFace s.val)
    (available : ∀ a : Fin 64, chosen B r ⊆ maskFace a.val →
      (maskFace a.val).card < (maskFace s.val).card → Available B r U model a) :
    Available B r U model s := by
  classical
  intro hs eligible
  let S := maskFace s.val
  have nonempty : S.Nonempty := (by decide : ∀ a : Fin 64, 0 < a.val → (maskFace a.val).Nonempty) s hs
  let : Nonempty S := nonempty.to_subtype
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  let v := ClosedFaceFlow.populations U S
  let vr (i : S) := v i.val
  let g := rateFunction B r v
  let gr (i : S) := g i.val
  let p (_ : S) := (1:ℝ)
  let V := RealMonomialPersistence.value p vr
  let G : Y →ᵇ ℝ := ∑ i, p i • gr i
  have hp (i : S) : 0 < p i := zero_lt_one
  have nn (i : Fin 6) (x : Y) : 0 ≤ v i x := x.val.property.1 i
  have nr (i : S) := nn i.val
  have hF := ClosedFaceFlow.continuous_flow B r U model S
  have h0 := ClosedFaceFlow.flow_zero B r U model S
  have hadd := ClosedFaceFlow.flow_add B r U model S
  have ode (i : S) (x : Y) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => vr i (F u x)) (vr i (F t x) * gr i (F t x)) t :=
    (facePhase B r U model S).ode i.val x t ht
  have hV := RealMonomialPersistence.continuous_value p hp vr
  have nonneg := RealMonomialPersistence.value_nonnegative p vr nr
  have initial (x : Y) (hx : 0 < V x) (i : S) : 0 < vr i x := by
    apply lt_of_le_of_ne (nr i x)
    intro eq
    exact hx.ne' ((RealMonomialPersistence.value_eq_zero_iff p hp vr nr x).mpr ⟨i,eq.symm⟩)
  have hG (x : Y) : G x = ∑ i, p i * gr i x := by simp [G]
  have evolve (t : ℝ) (ht : 0 ≤ t) (x : Y) :
      V (F t x) = V x * Real.exp (∫ u in (0:ℝ)..t, G (F u x)) := by
    simpa only [hG,V] using RealMonomialPersistence.evolution F hF h0 p vr gr nr ode t ht x
  let D := Patch.of_available B r U hU model
  have exclude : CompactChainPersistence.ExcludesSaturation F V gr := by
    intro K chain fixed boundary μ inv carry saturated
    let E := facePhase B r U model S
    have onHull := E.prefix_on_hull principal S contains (K : Set Y) chain fixed μ inv carry
      (fun i hi => saturated ⟨i,hi⟩)
    have prefixIn (z : Y) (hz : z ∈ (K : Set Y)) : ∀ i ∈ chosen B r, 0 < z.val.val i :=
      onHull z ⟨0,⟨le_rfl,zero_le_one⟩,z,hz,h0 z⟩
    obtain ⟨a,sub,only⟩ := boundary_core B r U principal acyclic model s available D K chain fixed prefixIn (by
      intro z hz
      obtain ⟨i,hi⟩ := (RealMonomialPersistence.value_eq_zero_iff p hp vr nr z).mp (boundary hz)
      exact ⟨i.val,i.property,hi⟩)
    have exactAE : ∀ᵐ x ∂(μ : Measure Y), ExactSupport U a x.val :=
      carry.mono (fun x hx => D.exact_support a x.val (only x hx))
    exact E.no_saturated_core principal S (maskFace a.val) sub eligible.2 μ inv
      (fun i hi => saturated ⟨i,hi⟩) exactAE
  obtain ⟨d,hd,event⟩ := CompactChainPersistence.flow_persistence F hF h0 hadd vr gr ode
    V hV nonneg initial G evolve exclude
  have iterate (n : ℕ) (x : Y) : (F 1)^[n] x = F (n:ℝ) x := by
    induction n with
    | zero => simpa using (h0 x).symm
    | succ n ih => rw [iterate_succ_apply',ih,Nat.cast_succ]; exact hadd 1 zero_le_one _ (Nat.cast_nonneg n) x
  have weak (x : Y) (hx : 0 < V x) : ∃ n : ℕ, d/2 < V ((F 1)^[n] x) := by
    obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually (event x hx)).exists
    exact ⟨n,iterate n x ▸ (half_lt_self hd).trans_le hn⟩
  let m := Real.exp (-‖G‖)
  have loss (x : Y) : m * V x ≤ V (F 1 x) := by
    rw [evolve 1 zero_le_one,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (nonneg x)
    apply Real.exp_le_exp.mpr
    simpa using BoundaryRepulsion.orbit_integral_lower F
      (fun x => hF.comp (continuous_id.prodMk continuous_const)) G x zero_le_one le_rfl
  obtain ⟨η,hη,N,hN,trap,entry⟩ := CompactPersistence.trapping_iterate_of_weak (F 1) V
    (hF.comp (continuous_const.prodMk continuous_id)) hV (half_pos hd) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg G))) loss weak
  have step : (F 1)^[N] = F (N:ℝ) := funext (iterate N)
  rw [step] at trap entry
  obtain ⟨floor,hfloor,coords⟩ := RealMonomialPersistence.coordinates_of_value p hp vr nr hη
  apply ProfileAResidentFlowAttractor.exists_data_of_sample B r U model s.val hs eligible.1
  exact Classical.choice (ProfileAResidentAttractor.exists_data_of_trapping B r U hU model S
    (N:ℝ) (by exact_mod_cast hN) V hV η floor hfloor (fun x hx i hi => coords x hx ⟨i,hi⟩)
    trap (fun x hx => entry x (RealMonomialPersistence.value_positive p vr x (fun i => hx i i.property))))

/-- Availability for all physical proper faces containing the terminal
prefix. The empty and ineligible masks satisfy availability by definition. -/
theorem available_over_prefix (s : Fin 64) (contains : chosen B r ⊆ maskFace s.val) :
    Available B r U model s := by
  suffices h : ∀ n : ℕ, ∀ a : Fin 64, (maskFace a.val).card = n →
      chosen B r ⊆ maskFace a.val → Available B r U model a from h _ s rfl contains
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a size inc
    exact available_step B r U principal acyclic hU model a inc
      (fun b hb smaller => ih _ (size ▸ smaller) b rfl hb)

end
end Maths.SixSpeciesClassification.Hybrid

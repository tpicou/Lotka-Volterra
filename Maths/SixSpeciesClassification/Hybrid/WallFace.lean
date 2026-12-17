import Maths.SixSpeciesClassification.Hybrid.WallCore

/-! For each closed coordinate face intersect the compact box with the
forward invariant wall domain. Saturation is tested on this restricted
space. The resulting bound applies to every initial state of an allowed
exact support by eventual entry and a time shift. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallFace
open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction
open ProfileARowCertificates ProfileAAmbientResidentCores
open ProfileARealization PositiveEquilibriumNormalization ResidentMeanBridge
open ProfileAAmbientConnections (Patch)
open CompactBoxFlow (Box)
open WallFamily (Domain)
noncomputable section

abbrev Space (U : State) (S : Hybrid.Face) (K : Set (Box U)) :=
  {z : Box U // ClosedFaceFlow.outsideSum U S z = 0 ∧ z ∈ K}

def populations (U : State) (S : Hybrid.Face) (K : Set (Box U)) (i : Fin 6) :
    Space U S K →ᵇ ℝ :=
  (ProfileACompactFlow.populations U i).compContinuous ⟨Subtype.val,continuous_subtype_val⟩

def weight (U : State) (S : Hybrid.Face) : Box U → ℝ :=
  RealMonomialPersistence.value (fun _ : S => 1) (fun i => ProfileACompactFlow.populations U i.val)

variable (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (good : Hybrid.Face → Prop) (W : Domain model good)
    (S : Hybrid.Face)

theorem compact_space : CompactSpace (Space U S W.K) := by
  have closed : IsClosed {z : Box U | ClosedFaceFlow.outsideSum U S z = 0 ∧ z ∈ W.K} :=
    (isClosed_eq (ClosedFaceFlow.continuous_outsideSum U S) continuous_const).inter W.closed
  exact isCompact_iff_compactSpace.mp closed.isCompact

def flow (t : ℝ) (z : Space U S W.K) : Space U S W.K :=
  ⟨model.flow (max t 0) z.val,
    ClosedFaceFlow.keep B r U model S _ (le_max_right _ _) _ z.property.1,
    W.forward _ (le_max_right _ _) z.property.2⟩

theorem flow_val (t : ℝ) (ht : 0 ≤ t) (z : Space U S W.K) :
    (flow B r U model good W S t z).val = model.flow t z.val := by
  change model.flow (max t 0) _ = _
  rw [max_eq_left ht]

def phase : Phase B r (Space U S W.K) where
  F := flow B r U model good W S
  v := populations U S W.K
  continuous := by
    apply Continuous.subtype_mk
    exact model.continuous.comp ((continuous_fst.max continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd))
  zero := by
    intro z
    apply Subtype.ext
    rw [flow_val B r U model good W S 0 le_rfl,model.zero]
  add := by
    intro s hs t ht z
    apply Subtype.ext
    rw [flow_val B r U model good W S s hs, flow_val B r U model good W S t ht,
      flow_val B r U model good W S _ (add_nonneg ht hs),model.add s hs t ht]
  nn := fun i z => z.val.property.1 i
  ode := by
    intro i z t ht
    have heq : (fun s => populations U S W.K i (flow B r U model good W S s z)) =ᶠ[𝓝 t]
        (fun s => ProfileACompactFlow.populations U i (model.flow s z.val)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      change ProfileACompactFlow.populations U i (model.flow (max s 0) z.val) = _
      rw [max_eq_left hs.le]
    have hd := (ProfileACompactFlow.populations_ode B r U model i z.val t ht).congr_of_eventuallyEq heq
    have pval (j : Fin 6) (y : Space U S W.K) :
        populations U S W.K j y = ProfileACompactFlow.populations U j y.val := rfl
    simpa only [rateFunction_apply,pval,flow_val B r U model good W S t ht.le] using hd

variable (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (acyclic : WallCore.Acyclic B r good)
include principal acyclic W

private theorem boundary_core
    (available : ∀ a : Fin 64, good (maskFace a.val) →
      (maskFace a.val).card < S.card → Available B r U model a)
    (D : Patch B r U model)
    (K : TopologicalSpace.NonemptyCompacts (Space U S W.K))
    (chain : CompactChainLimits.InternallyChainTransitive (flow B r U model good W S 1) (K : Set _))
    (fixed : flow B r U model good W S 1 '' (K : Set _) = (K : Set _))
    (boundary : ∀ z ∈ (K : Set (Space U S W.K)), ∃ i ∈ S, z.val.val i = 0) :
    ∃ a : Fin 64, maskFace a.val ⊂ S ∧
      ∀ z ∈ CompactFlowHull.hull (flow B r U model good W S) 1 (K : Set _),
        z.val ∈ D.carrier a := by
  classical
  let Y := Space U S W.K
  let F := flow B r U model good W S
  let A := (Subtype.val : Y → CompactBoxFlow.Box U) '' (K : Set _)
  have val (z : Y) := flow_val B r U model good W S 1 zero_le_one z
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
    have outside := (ClosedFaceFlow.zero_iff U S z.val).mp z.property.1
    refine ⟨fun i hi => by
      by_contra h
      exact ((ProfileAStateSupport.mem_support U z.val i).mp hi).ne' (outside i h),?_⟩
    obtain ⟨i,hi,zero⟩ := boundary z hz
    intro eq
    exact ((ProfileAStateSupport.mem_support U z.val i).mp (eq.symm ▸ hi)).ne' zero
  obtain ⟨a,only⟩ := WallCore.core_of_small_set B r U principal good acyclic model D
    S.card available A (K.isCompact.image continuous_subtype_val) (K.nonempty.image _)
    fixedA chainA
    (by rintro _ ⟨z,hz,rfl⟩; exact W.seen _ z.property.2)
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
  rw [flow_val B r U model good W S t ht.1]
  exact D.invariant a t ht.1 ▸ mem_image_of_mem (model.flow t) (only ⟨w,hw,rfl⟩)

/-- Persistence on any visible feasible face, including the full box.
The same lower bound works for all starts of exact support S. -/
theorem eventual_weight (hU : ∀ i, 0 < U i)
    (visible : good S) (physical : feasible B r S)
    (available : ∀ a : Fin 64, good (maskFace a.val) →
      (maskFace a.val).card < S.card → Available B r U model a) :
    ∃ d > (0:ℝ), ∀ z : Box U, ProfileAStateSupport.support U z = S →
      ∀ᶠ t in atTop, d ≤ weight U S (model.flow t z) := by
  classical
  let Y := Space U S W.K
  let : CompactSpace Y := compact_space B r U model good W S
  let E := phase B r U model good W S
  let F := flow B r U model good W S
  let v := populations U S W.K
  let vr (i : S) := v i.val
  let g := rateFunction B r v
  let gr (i : S) := g i.val
  let p (_ : S) := (1:ℝ)
  let V := RealMonomialPersistence.value p vr
  let G : Y →ᵇ ℝ := ∑ i, p i • gr i
  have hp (i : S) : 0 < p i := zero_lt_one
  have nn (i : Fin 6) (x : Y) : 0 ≤ v i x := x.val.property.1 i
  have nr (i : S) := nn i.val
  have hF : Continuous (Function.uncurry F) := E.continuous
  have h0 : ∀ x, F 0 x = x := E.zero
  have hadd := E.add
  have ode (i : S) (x : Y) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => vr i (F u x)) (vr i (F t x) * gr i (F t x)) t :=
    E.ode i.val x t ht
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
    obtain ⟨a,sub,only⟩ := boundary_core B r U model good W S principal acyclic available D K chain fixed (by
      intro z hz
      obtain ⟨i,hi⟩ := (RealMonomialPersistence.value_eq_zero_iff p hp vr nr z).mp (boundary hz)
      exact ⟨i.val,i.property,hi⟩)
    have exactAE : ∀ᵐ x ∂(μ : Measure Y), ExactSupport U a x.val :=
      carry.mono (fun x hx => D.exact_support a x.val (only x hx))
    exact E.no_saturated_core principal S (maskFace a.val) sub physical μ inv
      (fun i hi => saturated ⟨i,hi⟩) exactAE
  obtain ⟨d,hd,event⟩ := CompactChainPersistence.flow_persistence F hF h0 hadd vr gr ode
    V hV nonneg initial G evolve exclude
  refine ⟨d,hd,W.lift_eventual visible (fun z => d ≤ weight U S z) ?_⟩
  intro z hz supp
  have outside : ClosedFaceFlow.outsideSum U S z = 0 := by
    apply (ClosedFaceFlow.zero_iff U S z).mpr
    intro i absent
    refine le_antisymm (le_of_not_gt ?_) (z.property.1 i)
    intro pos
    exact absent (supp ▸ (ProfileAStateSupport.mem_support U z i).mpr pos)
  let y : Y := ⟨z,outside,hz⟩
  have positive : 0 < V y := by
    apply RealMonomialPersistence.value_positive
    intro i
    exact (ProfileAStateSupport.mem_support U z i.val).mp (by rw [supp]; exact i.property)
  filter_upwards [event y positive,eventually_ge_atTop (0:ℝ)] with t hit ht
  change d ≤ weight U S (flow B r U model good W S t y).val at hit
  rw [flow_val B r U model good W S t ht] at hit
  exact hit

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``compact_space, ``flow_val, ``phase, ``boundary_core, ``eventual_weight] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallFace

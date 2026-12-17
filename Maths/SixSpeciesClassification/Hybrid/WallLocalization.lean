import Maths.SixSpeciesClassification.Hybrid.WallComponent
import Maths.SixSpeciesClassification.Hybrid.WallMixture
import Maths.SixSpeciesClassification.Hybrid.WallHull

/-! A saturated boundary law gives a finite mixture in one component
of the actual allowed invasion graph. The measure may charge points
between samples. We impose the support test only at positive weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallLocalization
open Maths.Counterexample Set Filter Function Topology MeasureTheory
open ProfileARowCertificates (maskFace)
open ProfileACompactFlow (vectorField)
open ProfileAAmbientConnections (Patch)
open ProfileAStateSupport (support mem_support)
open WallFamily (Domain)
open WallFace (Space flow flow_val populations)
open ResidentMeanBridge (rateFunction)
noncomputable section

def SaturatedFamily (B : Interaction) (r : State) (good : Hybrid.Face → Prop) : Prop :=
  let R := Edge (fun S => feasible B r S ∧ good S) (rate B r)
  ∃ root : Hybrid.Face, ∃ w : Hybrid.Face → ℝ,
    (∀ S, 0 ≤ w S) ∧ (∑ S, w S = 1) ∧
    (∀ S, 0 < w S → feasible B r S ∧ good S ∧ S ≠ Finset.univ ∧
      Relation.ReflTransGen R root S ∧ Relation.ReflTransGen R S root) ∧
    ∀ i : Species, (∑ S, w S * rate B r S i) ≤ 0

set_option maxHeartbeats 1000000 in
theorem exclude (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hU : ∀ i, 0 < U i) (model : CompactBoxFlow.Model (vectorField B r) U)
    (good : Hybrid.Face → Prop) (W : Domain model good)
    (acyclic : WallFacet.ProperAcyclic B r good) (none : ¬ SaturatedFamily B r good) :
    CompactChainPersistence.ExcludesSaturation (flow B r U model good W Finset.univ)
      (WallFace.weight U Finset.univ ∘ Subtype.val)
      (fun i : (Finset.univ : Hybrid.Face) =>
        rateFunction B r (populations U Finset.univ W.K) i.val) := by
  classical
  intro K chain fixed boundary μ inv carry saturated
  let S : Hybrid.Face := Finset.univ
  let Y := Space U S W.K
  let : CompactSpace Y := WallFace.compact_space B r U model good W S
  let E := WallFace.phase B r U model good W S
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
  have compactA : IsCompact A := K.isCompact.image continuous_subtype_val
  have inside : A ⊆ W.K := by rintro _ ⟨x,_,rfl⟩; exact x.property.2
  have onBoundary : ∀ z ∈ A, ∃ k, z.val k = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := (RealMonomialPersistence.value_eq_zero_iff
      (fun _ : S => 1) (fun _ => zero_lt_one)
      (fun j => ProfileACompactFlow.populations U j.val)
      (fun j => ProfileACompactFlow.populations_nonnegative U j.val) x.val).mp (boundary hx)
    exact ⟨i.val,hi⟩
  let D := Patch.of_available B r U hU model
  obtain ⟨a,_,paths⟩ := WallComponent.one_component B r U principal hU model good W
    acyclic D A compactA (K.nonempty.image _) fixedA chainA inside onBoundary
  have occupied := WallHull.ae_occupied D A fixedA
    (fun p complete start => WallFacet.endpoints principal hU good W acyclic D A compactA
      fixedA inside p complete start (onBoundary (p 0) start))
    (Subtype.val : Y → CompactBoxFlow.Box U) continuous_subtype_val (F 1) val
    (μ : Measure Y) (inv 1 zero_le_one) (by
      filter_upwards [carry] with y hy
      obtain ⟨t,ht,z,hz,rfl⟩ := hy
      exact ⟨t,ht,z.val,⟨z,hz,rfl⟩,(flow_val B r U model good W S t ht.1 z).symm⟩)
  let R := Edge (fun T => feasible B r T ∧ good T) (rate B r)
  let P := fun T => good T ∧ T ≠ Finset.univ ∧
    Relation.ReflTransGen R (maskFace a.val) T ∧ Relation.ReflTransGen R T (maskFace a.val)
  apply none
  refine ⟨maskFace a.val,WallMixture.decompose E principal μ inv
    (fun i => saturated ⟨i,Finset.mem_univ i⟩) P ?_⟩
  filter_upwards [occupied] with y hy
  obtain ⟨b,hyb,hb⟩ := hy
  intro T cell
  have eq : T = maskFace b.val := by
    have id := ProfileAStateSupport.exact_support_index U y.val b (D.exact_support b y.val hyb)
    have face := ProfileAStateSupport.index_face U y.val
    rw [id] at face
    rw [face]
    ext i
    rw [mem_support]
    exact cell i
  rw [eq]
  obtain ⟨x,hx,hxb⟩ := hb
  refine ⟨W.occupied D b (inside hx) hxb,?_,paths b ⟨x,hx,hxb⟩⟩
  intro all
  obtain ⟨i,hi⟩ := onBoundary x hx
  exact ((D.exact_support b x hxb).1 i (all.symm ▸ Finset.mem_univ i)).ne' hi

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``SaturatedFamily,``exclude] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallLocalization

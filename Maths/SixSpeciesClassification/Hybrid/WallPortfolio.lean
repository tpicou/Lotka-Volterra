import Maths.SixSpeciesClassification.Hybrid.WallLocalization
import Maths.SixSpeciesClassification.Hybrid.MinorFaces

/-! Acyclicity is required only when a common species is missing.
On the full boundary, exclusion of saturated families in a single
strong component takes the place of global graph acyclicity. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallPortfolio
open Maths.Counterexample
open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction
open ResidentMeanBridge (rateFunction)
open CompactBoxFlow (Box)
open ProfileACompactFlow (vectorField exists_ranked_absorbing_model)
open RelayChain.Obstructions (Admissible Embeds)
open WallFamily (Domain)
open WallFace (Space compact_space phase flow flow_val populations weight)
noncomputable section

section
variable (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hU : ∀ i, 0 < U i)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (good : Hybrid.Face → Prop) (W : Domain model good)
    (acyclic : WallFacet.ProperAcyclic B r good)
    (none : ¬ WallLocalization.SaturatedFamily B r good)
include principal hU W acyclic none

/-- In the restricted full box, the chain exclusion gives persistence
of the product of all six coordinates. Entry extends the same bound to
every positive initial state in the ambient box. -/
theorem eventual_weight (full : good Finset.univ) :
    ∃ d > (0:ℝ), ∀ z : Box U, ProfileAStateSupport.support U z = Finset.univ →
      ∀ᶠ t in atTop, d ≤ weight U Finset.univ (model.flow t z) := by
  classical
  let S : Hybrid.Face := Finset.univ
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
  have exclude : CompactChainPersistence.ExcludesSaturation F V gr :=
    WallLocalization.exclude B r U principal hU model good W acyclic none
  obtain ⟨d,hd,event⟩ := CompactChainPersistence.flow_persistence F hF h0 hadd vr gr ode
    V hV nonneg initial G evolve exclude
  refine ⟨d,hd,W.lift_eventual full (fun z => d ≤ weight U S z) ?_⟩
  intro z hz supp
  have outside : ClosedFaceFlow.outsideSum U S z = 0 :=
    (ClosedFaceFlow.zero_iff U S z).mpr (fun i absent => (absent (Finset.mem_univ i)).elim)
  let y : Y := ⟨z,outside,hz⟩
  have positive : 0 < V y := by
    apply RealMonomialPersistence.value_positive
    intro i
    exact (ProfileAStateSupport.mem_support U z i.val).mp (by rw [supp]; exact i.property)
  filter_upwards [event y positive,eventually_ge_atTop (0:ℝ)] with t hit ht
  change d ≤ weight U S (flow B r U model good W S t y).val at hit
  rw [flow_val B r U model good W S t ht] at hit
  exact hit

/-- A single lower bound for every coordinate, independent of the start. -/
theorem uniform_lower (full : good Finset.univ) :
    ∃ d > (0:ℝ), ∀ z : CompactBoxFlow.Box U, (∀ i, 0 < z.val i) →
      ∀ᶠ t in atTop, ∀ i, d ≤ (model.flow t z).val i := by
  let S : Hybrid.Face := Finset.univ
  let : Nonempty S := Finset.univ_nonempty.to_subtype
  obtain ⟨η,hη,event⟩ := eventual_weight B r U principal hU model good W acyclic none full
  obtain ⟨d,hd,coords⟩ := RealMonomialPersistence.coordinates_of_value (fun _ : S => 1)
    (fun _ => zero_lt_one) (fun i => ProfileACompactFlow.populations U i.val)
    (fun i => ProfileACompactFlow.populations_nonnegative U i.val) hη
  refine ⟨d,hd,fun z pos => ?_⟩
  have supp : ProfileAStateSupport.support U z = S := by
    ext i
    simp only [S,ProfileAStateSupport.mem_support,pos i,Finset.mem_univ]
  filter_upwards [event z supp] with t hit i
  exact coords _ hit ⟨i,Finset.mem_univ i⟩

end

/-- An absorbing domain, proper-face acyclicity and exclusion of the
localized boundary family suffice for full ecological permanence. -/
theorem permanent_of_domain {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (good : Hybrid.Face → Prop) (full : good Finset.univ)
    (domains : ∀ U : State, (∀ i, 0 < U i) →
      ∀ model : CompactBoxFlow.Model (vectorField B r) U, Nonempty (Domain model good))
    (acyclic : WallFacet.ProperAcyclic B r good)
    (none : ¬ WallLocalization.SaturatedFamily B r good) :
    Maths.LotkaVolterra.Permanent B r := by
  have principal := principal_of_admissible hn ha
  obtain ⟨rank,hrank⟩ := positive_rank_of_admissible hn ha
  obtain ⟨U,hU,model,absorb⟩ := exists_ranked_absorbing_model B r rank hrank hn
  obtain ⟨W⟩ := domains U hU model
  obtain ⟨d,hd,uniform⟩ := uniform_lower B r U principal hU model good W acyclic none full
  refine ⟨(admissible_global_bounds hn ha r).1, ?_⟩
  let hi := max (d+1) (Finset.univ.sup' Finset.univ_nonempty U)
  refine ⟨d,hi,hd,lt_of_lt_of_le (by linarith : d < d+1) (le_max_left _ _),
    fun x init sol => ?_⟩
  obtain ⟨a,_,z,hz,tail⟩ := absorb x init sol
  obtain ⟨L,hL⟩ := eventually_atTop.mp (uniform z hz)
  apply eventually_atTop.mpr
  refine ⟨a+max L 0, fun t ht i => ?_⟩
  have near := hL (t-a) (by linarith [le_max_left L 0])
  have id := tail (t-a) (by linarith [le_max_right L 0])
  rw [add_sub_cancel] at id
  rw [id]
  exact ⟨near i, ((model.flow (t-a) z).property.2 i).trans
    ((Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _))⟩

/-- Only active supports are tested against the determinant comparisons.
The strict-invasion prefix uses all feasible faces. -/
def visible (B : Interaction) (r : State) (S : Hybrid.Face) : Prop :=
  MinorFaces.Allowed B r S ∧ chosen B r ⊆ S

theorem permanent {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (acyclic : WallFacet.ProperAcyclic B r (visible B r))
    (none : ¬ WallLocalization.SaturatedFamily B r (visible B r)) :
    Maths.LotkaVolterra.Permanent B r := by
  refine permanent_of_domain hn ha r (visible B r)
    ⟨MinorFaces.allowed_full B r,Finset.subset_univ _⟩ ?_ acyclic none
  intro U _ model
  obtain ⟨walls⟩ := MinorFaces.domain model
  obtain ⟨pre⟩ := WallPrefix.prefix_domain (principal_of_admissible hn ha) model
  exact ⟨WallPrefix.inter walls pre⟩

theorem qualitative {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn))
    (exclude : ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
      ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
        WallFacet.ProperAcyclic B r (visible B r) ∧
          ¬ WallLocalization.SaturatedFamily B r (visible B r)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  intro B signs r eq
  have hb j := (signs j j).1.mpr (hn j)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  obtain ⟨acyclic,none⟩ := exclude B signs r eq
  exact permanent hb adm r acyclic none

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``eventual_weight, ``uniform_lower, ``permanent_of_domain, ``permanent, ``qualitative] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallPortfolio

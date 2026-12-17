import Maths.SixSpeciesClassification.Hybrid.WallPrefix

/-! Proper-face acyclicity suffices for endpoints of all complete
boundary paths in an invariant sampled set. A cycle whose supports
together cover all six species remains possible. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallFacet
open Maths.Counterexample Set Filter Topology
open CompactBoxFlow (Box)
open ProfileAStateSupport (support mem_support)
open ProfileACompactFlow (vectorField)
open ProfileAAmbientConnections (Patch)
open WallFamily (Domain)
noncomputable section

variable {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (vectorField B r) U}

def missing (k : Species) (S : Hybrid.Face) : Prop := k ∉ S

theorem zero_iff (k : Species) (z : Box U) :
    z.val k = 0 ↔ missing k (support U z) := by
  rw [missing,mem_support,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h (z.property.1 k)⟩

def onFacet (model : CompactBoxFlow.Model (vectorField B r) U) (k : Species) :
    Domain model (missing k) where
  K := {z | z.val k = 0}
  closed := isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const
  forward := by
    intro t ht z hz
    exact (CompletePathSupport.flow_zero_iff B r U model k t ht z).mpr hz
  seen := fun z hz => (zero_iff k z).mp hz
  entry := by
    intro z ok
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (CompletePathSupport.flow_zero_iff B r U model k t ht z).mpr ((zero_iff k z).mpr ok)

/-- Acyclicity of the graph induced by each missing coordinate. -/
def ProperAcyclic (B : Interaction) (r : State) (good : Hybrid.Face → Prop) : Prop :=
  ∀ k, WallCore.Acyclic B r (fun S => good S ∧ missing k S)

theorem endpoints (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (hU : ∀ i, 0 < U i) (good : Hybrid.Face → Prop) (W : Domain model good)
    (acyclic : ProperAcyclic B r good) (D : Patch B r U model)
    (A : Set (Box U)) (compact : IsCompact A) (invariant : model.flow 1 '' A = A)
    (inside : A ⊆ W.K)
    (path : ℝ → Box U) (complete : ∀ t u, 0 ≤ u → model.flow u (path t) = path (t+u))
    (start : path 0 ∈ A) (boundary : ∃ k, (path 0).val k = 0) :
    ∃ a b, Tendsto path atBot (𝓝ˢ (D.carrier a)) ∧ Tendsto path atTop (𝓝ˢ (D.carrier b)) := by
  obtain ⟨k,hk⟩ := boundary
  let vis := fun S => good S ∧ missing k S
  let F : Domain model vis := WallPrefix.inter W (onFacet model k)
  have seen := WallCore.visible_on_path_closure B r U model good A compact invariant
    (fun z hz => W.seen z (inside hz)) path complete start
  have stays : Set.range path ⊆ (onFacet model k).K := by
    rintro _ ⟨t,rfl⟩
    exact (CompletePathSupport.path_zero_iff B r U model path complete k t 0).mpr hk
  refine WallCore.exists_endpoints_below B r U principal vis (acyclic k) model D 7
    (fun s h _ => WallPermanence.available B r U model vis F principal (acyclic k) hU s h)
    path complete ⟨k,hk⟩ ?_ ?_
  · have bound := Finset.card_le_univ (support U (path 0))
    exact Nat.lt_succ_of_le (show (support U (path 0)).card ≤ 6 from bound)
  · exact fun z hz => ⟨seen z hz,
      (onFacet model k).seen z (closure_minimal stays (onFacet model k).closed hz)⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``zero_iff,``onFacet,``endpoints] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallFacet

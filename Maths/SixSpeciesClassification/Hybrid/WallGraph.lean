import Maths.SixSpeciesClassification.Hybrid.WallCore
import Maths.SixSpeciesClassification.Hybrid.MinorFaces

/-! The weak graph query only tests the determinant inequalities on
active faces. It permits zero invasion on either end of an edge. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallGraph
open Maths.Counterexample
noncomputable section

/-- A nonempty family with a weak successor at every vertex. No assumption
about the signs of rates on species absent from both ends is needed. -/
def WeakWitness (B : Interaction) (r : State) (good : Face → Prop) : Prop :=
  ∃ active : Face → Prop, (∃ S, active S) ∧ ∀ S, active S →
    S ≠ ∅ ∧ S ≠ Finset.univ ∧ feasible B r S ∧ good S ∧
      ∃ T, active T ∧ S ≠ T ∧
        (∀ i, i ∈ T → i ∉ S → 0 ≤ rate B r S i) ∧
        (∀ i, i ∈ S → i ∉ T → rate B r T i ≤ 0)

/-- Every strict-gain cycle on the visible faces supplies a witness.
The subface invader lemma also removes the empty face from the cycle. -/
theorem acyclic_of_no_weak (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (good : Face → Prop)
    (exclude : ¬ WeakWitness B r good) : WallCore.Acyclic B r good := by
  intro cycle
  have inv : SubfaceInvader (fun S => feasible B r S ∧ good S) (rate B r) :=
    fun S T hs ht sub => subface_invader_of_principal B r principal S T hs.1 ht.1 sub
  obtain ⟨active,live,next⟩ := marked_of_cycle _ _ inv cycle
  apply exclude
  refine ⟨active,live,?_⟩
  intro S hs
  obtain ⟨ne,proper,_,feas,T,ht,_,edge⟩ := next S hs
  obtain ⟨diff,_,_,_,_,gain,loss⟩ := edge
  exact ⟨ne,proper,feas.1,feas.2,T,ht,diff,fun i hit his => (gain i hit his).le,loss⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``WeakWitness, ``acyclic_of_no_weak] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGraph

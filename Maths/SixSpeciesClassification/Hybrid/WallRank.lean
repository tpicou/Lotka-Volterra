import Maths.SixSpeciesClassification.Hybrid.WallFacet

/-! Each proper coordinate face admits its own strictly increasing rank.
Paths in the full graph are allowed to leave the coordinate face. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallRank
open Maths.Counterexample Relation

/-- The number of predecessors, counting the vertex itself, increases
strictly along an edge. Only the induced graph omitting k is used. -/
theorem exists_rank (B : Interaction) (r : State) (good : Hybrid.Face → Prop)
    (acyclic : WallFacet.ProperAcyclic B r good) (k : Species) :
    ∃ rank : Hybrid.Face → ℕ, ∀ S T, k ∉ S → k ∉ T →
      Hybrid.Edge (fun F => feasible B r F ∧ good F) (rate B r) S T →
        rank S < rank T := by
  classical
  let R := Restricted (fun F => feasible B r F ∧ (good F ∧ WallFacet.missing k F))
    (rate B r) ∅
  let pred (S : Hybrid.Face) := Finset.univ.filter (fun T => ReflTransGen R T S)
  have mem (S T : Hybrid.Face) : T ∈ pred S ↔ ReflTransGen R T S := by simp [pred]
  refine ⟨fun S => (pred S).card, ?_⟩
  intro S T hs ht edge
  obtain ⟨ne,src,dst,rest⟩ := edge
  have step : R S T :=
    ⟨Finset.empty_subset _,Finset.empty_subset _,ne,
      ⟨src.1,src.2,hs⟩,⟨dst.1,dst.2,ht⟩,rest⟩
  apply Finset.card_lt_card
  refine ⟨fun X hx => (mem T X).mpr (((mem S X).mp hx).tail step),?_⟩
  intro back
  have path : ReflTransGen R T S := (mem S T).mp (back ((mem T T).mpr .refl))
  exact acyclic k ⟨S,TransGen.head'_iff.mpr ⟨T,step,path⟩⟩

open Lean Elab Command in
run_cmd do
  let decl := ``exists_rank
  let axs ← Lean.collectAxioms decl
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
  logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallRank

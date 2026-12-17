import Maths.SixSpeciesClassification.Hybrid.TemplatesSelected
import Maths.SixSpeciesClassification.HKS.Necessity
import Maths.SixSpeciesClassification.CatalogueHostFailure

/-! The locked classification on every six-vertex graph admitting a source cut.
The only part of the full equivalence left is the strongly connected implication. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ReducibleClassification
open Maths.Counterexample

private theorem from_failures (cycles : HKSCycleNecessity) (hosts : ObstructionHostFailure)
    (A : Interaction) (hn : ∀ i, A i i < 0)
    (hp : Maths.LotkaVolterra.QualitativelyPermanent A) : Criterion (graph A hn) :=
  ⟨cycles A hn hp, fun s hs emb => hosts A hn (cycles A hn hp) s hs emb hp⟩

/-- Necessity on arbitrary six-species hosts, with no assumption about a cut. -/
theorem necessary (A : Interaction) (hn : ∀ i, A i i < 0)
    (hp : EcologicalPermanence A) : Criterion (graph A hn) :=
  from_failures HKS.cycle_necessity obstruction_host_failure A hn ((ecological_iff_common A).mp hp)

/-- Both directions, including global existence, for any nonempty proper
set of rows receiving no off-diagonal input from its complement. -/
theorem reducible_classification (A : Interaction) (hn : ∀ i, A i i < 0)
    (S : Finset Vertex) (cut : SourceCut A S) :
    EcologicalPermanence A ↔ Criterion (graph A hn) :=
  ⟨necessary A hn, fun c => (ecological_iff_common A).mpr (Assembly.reducible A hn c S cut)⟩

/-- It suffices for the graph after deletion to admit a cut. -/
theorem edge_deletion_to_reducible {A B : Interaction}
    (ha : ∀ i, A i i < 0) (hb : ∀ i, B i i < 0)
    (sub : ∀ i j, i ≠ j → (0 < B i j → 0 < A i j) ∧ (B i j < 0 → A i j < 0))
    (hp : EcologicalPermanence A) {S : Finset Vertex} (cut : SourceCut B S) :
    EcologicalPermanence B :=
  (reducible_classification B hb S cut).mpr
    (criterion_of_embedding (H := graph A ha) ⟨Function.Embedding.refl _, sub⟩ (necessary A ha hp))

/-- In particular every allowed deletion preserves a cut of the original graph. -/
theorem edge_deletion_of_reducible {A B : Interaction}
    (ha : ∀ i, A i i < 0) (hb : ∀ i, B i i < 0)
    (sub : ∀ i j, i ≠ j → (0 < B i j → 0 < A i j) ∧ (B i j < 0 → A i j < 0))
    (hp : EcologicalPermanence A) {S : Finset Vertex} (cut : SourceCut A S) :
    EcologicalPermanence B := by
  refine edge_deletion_to_reducible ha hb sub hp (S := S) ⟨cut.1, cut.2.1, ?_⟩
  intro i hi j hj
  have sign := sub i j (by rintro rfl; exact hj hi)
  have hz := cut.2.2 i hi j hj
  rcases lt_trichotomy (B i j) 0 with neg | zero | pos
  · exact ((sign.2 neg).ne hz).elim
  · exact zero
  · exact ((sign.1 pos).ne' hz).elim

/-- Equivalence with the remaining finite strong implication, with neither a
cycle-necessity assumption nor a hypothesis about reducible graphs. -/
theorem classification_iff_strong : Classification ↔ StrongSuffices := by
  constructor
  · intro h
    exact (suffices_iff.mp (fun A hn c => (ecological_iff_common A).mp ((h A hn).mpr c))).2
  · intro strong
    exact classification_of_cycle_necessity_and_sufficiency HKS.cycle_necessity
      (suffices_iff.mpr ⟨Assembly.reducible, strong⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``necessary, ``reducible_classification, ``edge_deletion_to_reducible, ``edge_deletion_of_reducible, ``classification_iff_strong] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ReducibleClassification

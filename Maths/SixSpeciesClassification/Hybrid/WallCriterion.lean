import Maths.SixSpeciesClassification.Hybrid.WallPermanence
import Maths.SixSpeciesClassification.Hybrid.WallGraph

/-! The real-arithmetic implication behind the determinant test. The open
proof obligation concerns only one simultaneous system of formal face
coordinates and signed comparisons, including zero determinants. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallCriterion
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
noncomputable section

/-- A single realized matrix and growth vector with a hypothetical
active graph. Only marked vertices have to satisfy the comparisons. -/
def Witness (B : Interaction) (r : State) : Prop :=
  WallGraph.WeakWitness B r (MinorFaces.Allowed B r)

theorem permanent_of_no_witness {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (none : ¬ Witness B r) : Maths.LotkaVolterra.Permanent B r :=
  WallPermanence.permanent_of_domain hn ha r eq (MinorFaces.Allowed B r)
    (MinorFaces.allowed_full B r) (fun _ _ model => MinorFaces.domain model)
    (WallGraph.acyclic_of_no_weak B r (principal_of_admissible hn ha) _ none)

/-- The exclusion may use the actual magnitudes and depend on r.
The conclusion quantifies over every realization of the sign pattern. -/
theorem qualitative_of_no_witness {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn))
    (exclude : ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
      ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
        ¬ Witness B r) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  intro B signs r eq
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  exact permanent_of_no_witness hb adm r eq (exclude B signs r eq)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Witness, ``permanent_of_no_witness, ``qualitative_of_no_witness] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallCriterion

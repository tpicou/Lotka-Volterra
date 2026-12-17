import Maths.SixSpeciesClassification.Hybrid.BlockFaces
import Maths.SixSpeciesClassification.Hybrid.SingletonQuery

/-! A source passing ordered invasion and a sink passing the strict hybrid
test suffice for a triangular realization. All tests can be made on the
two uncoupled, padded matrices. -/
namespace Maths.SixSpeciesClassification.Hybrid.Block
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open _root_.Maths.SixSpeciesClassification.Hybrid.Singleton (Witness intrinsicAt intrinsic_eq)
noncomputable section

/-- Every species is reached by successive strict invasion. Equivalently
every blocked prefix is full. -/
def Ordered (B : Interaction) (r : State) : Prop :=
  ∀ P, Blocked (feasible B r) (rate B r) P → P = Finset.univ

theorem ordered_iff (B : Interaction) (r : State) :
    Ordered B r ↔ prefixAt (feasible B r) (rate B r) 6 = Finset.univ := by
  constructor
  · exact fun test => test _ (terminal_blocked _ _)
  · intro full P blocked
    have sub := prefix_subset_blocked _ _ 6 blocked
    rw [full] at sub
    exact Finset.Subset.antisymm (Finset.subset_univ _) sub

/-- If all active supports contain U, the remaining invasion rates
suffice to transport the entire obstruction. There are no collapsed
edges in this case. -/
theorem sink_witness {f f' : Face → Prop} {g g' : Face → Species → ℝ} {U P : Face}
    (resident : U ⊆ P) (blocked : Blocked f g P) (marked : Marked f g P)
    (matchRates : ∀ S, U ⊆ S → f S → f' S ∧ ∀ i ∉ U, g' S i = g S i) :
    Witness f' g' := by
  refine ⟨P,?_,?_⟩
  · intro i hi
    obtain ⟨S,inc,absent,ok,nonpos⟩ := blocked i hi
    obtain ⟨valid,same⟩ := matchRates S (resident.trans inc) ok
    refine ⟨S,inc,absent,valid,?_⟩
    rw [same i (fun h => hi (resident h))]
    exact nonpos
  obtain ⟨m,live,next⟩ := marked
  refine ⟨m,live,?_⟩
  intro S hs
  obtain ⟨ne,proper,inc,fs,T,ht,gain,diff,_,ft,_,properT,enter,leave⟩ := next S hs
  have inS := resident.trans inc
  have inT := resident.trans (next T ht).2.2.1
  obtain ⟨validS,sameS⟩ := matchRates S inS fs
  obtain ⟨validT,sameT⟩ := matchRates T inT ft
  refine ⟨ne,proper,inc,validS,T,ht,gain,diff,validS,validT,proper,properT,?_,?_⟩
  · intro i hT hS
    rw [sameS i (fun h => hS (inS h))]
    exact enter i hT hS
  · intro i hS hT
    rw [sameT i (fun h => hT (inT h))]
    exact leave i hS hT

/-- One may choose the source order after fixing the realization.
The receiving populations need not pass ordered invasion. -/
theorem witness_of_cut (B : Interaction) (r q : State)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (U : Face) (closed : ∀ i ∈ U, ∀ j ∉ U, B i j = 0)
    (source : Ordered (pad B U) (intrinsicAt (pad B U) q))
    (bad : Witness (feasible B r) (rate B r)) :
    Witness (feasible (pad B Uᶜ) (intrinsicAt (pad B Uᶜ) q))
      (rate (pad B Uᶜ) (intrinsicAt (pad B Uᶜ) q)) := by
  obtain ⟨P,blocked,marked⟩ := bad
  have full := source _ (source_blocked B r q hn ha hq eq U closed P blocked)
  have resident : U ⊆ P := by
    intro i hi
    have hit : i ∈ P ∪ Uᶜ := full.symm ▸ Finset.mem_univ i
    exact (Finset.mem_union.mp hit).resolve_right (fun h => (Finset.mem_compl.mp h) hi)
  exact sink_witness resident blocked marked (sink_freeze B r q hn ha hq eq U closed)

/-- A sign-level source test. It suffices to test intrinsic growth
vectors obtained from an arbitrary positive equilibrium. -/
def OrderedSigns (A : Interaction) : Prop :=
  ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
    ∀ q : State, (∀ i, 0 < q i) → Ordered B (intrinsicAt B q)

theorem pad_same {A B : Interaction} (D : Face) (signs : Maths.LotkaVolterra.SameSigns B A) :
    Maths.LotkaVolterra.SameSigns (pad B D) (pad A D) := by
  intro i j
  unfold pad
  split
  · exact signs i j
  · exact ⟨Iff.rfl,Iff.rfl⟩

theorem exclusion_of_cut {A : Interaction} (hn : ∀ i, A i i < 0) (ha : Admissible (graph A hn))
    (U : Face) (closed : ∀ i ∈ U, ∀ j ∉ U, A i j = 0)
    (source : OrderedSigns (pad A U)) (sink : Singleton.Exclusion (pad A Uᶜ)) :
    Singleton.Exclusion A := by
  rintro B signs r ⟨q,hq,eq⟩ bad
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  have closedB : ∀ i ∈ U, ∀ j ∉ U, B i j = 0 := by
    intro i hi j hj
    apply le_antisymm
    · exact le_of_not_gt fun h => (ne_of_gt ((signs i j).2.mp h)) (closed i hi j hj)
    · exact le_of_not_gt fun h => (ne_of_lt ((signs i j).1.mp h)) (closed i hi j hj)
  exact sink _ (pad_same Uᶜ signs) _ ⟨q,hq,intrinsic_eq (pad B Uᶜ) q⟩
    (witness_of_cut B r q hb adm hq eq U closedB (source _ (pad_same U signs) q hq) bad)

theorem qualitative_of_cut {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (U : Face) (closed : ∀ i ∈ U, ∀ j ∉ U, A i j = 0)
    (source : OrderedSigns (pad A U)) (sink : Singleton.Exclusion (pad A Uᶜ)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  qualitative_of_no_marked hn ha (exclusion_of_cut hn ha U closed source sink)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``ordered_iff, ``sink_witness, ``witness_of_cut,
      ``exclusion_of_cut, ``qualitative_of_cut] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Block

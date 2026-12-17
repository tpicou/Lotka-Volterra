import Maths.SixSpeciesClassification.Hybrid.BlockTransfer
import Maths.SixSpeciesClassification.Hybrid.StrongForm

/-! Finite targets for the reducible branch of the six-species theorem.
Only *strong* five-species restrictions require the five-species test.
No test here includes free parameters for links between components. -/
namespace Maths.SixSpeciesClassification.Hybrid.Block
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)
open _root_.Maths.SixSpeciesClassification.Hybrid.Singleton
  (intrinsicAt isolated isolated_neg isolated_embeds Exclusion)
open Coverage (ReducibleSuffices)
noncomputable section

/-- The four-species ordered-invasion obligation, including subpatterns.
The padding can include isolated vertices. -/
def FourOrdered : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Admissible (graph A hn) →
    ∀ D : Face, 2 ≤ D.card → D.card ≤ 4 → Supported A D → OrderedSigns A

/-- Strong connectivity of the restriction to D, formulated by cuts. -/
def StrongOn (A : Interaction) (D : Face) : Prop :=
  ∀ S : Face, S.Nonempty → S ⊂ D →
    (∀ i ∈ S, ∀ j ∈ D, j ∉ S → A i j = 0) → False

/-- The five-species obligation concerns only the strong five-species
patterns which pass the obstruction criterion. -/
def FiveExclusion : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Criterion (graph A hn) →
    ∀ k : Species, Supported A ({k}ᶜ) → StrongOn A ({k}ᶜ) → Exclusion A

theorem exclusion_of_ordered {A : Interaction} (order : OrderedSigns A) : Exclusion A := by
  rintro B signs r ⟨q,hq,eq⟩ ⟨P,blocked,m,⟨S,active⟩,next⟩
  have rates : r = intrinsicAt B q := by
    funext i
    have h := eq i
    unfold perCapita at h
    unfold intrinsicAt
    linarith only [h]
  subst r
  have full := order B signs q hq P blocked
  obtain ⟨_,proper,inc,_⟩ := next S active
  rw [full] at inc
  exact proper (Finset.Subset.antisymm (Finset.subset_univ _) inc)

/-- Both padded systems have at most four active coordinates. -/
theorem exclusion_of_middle (four : FourOrdered) {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (U : Face) (closed : ∀ i ∈ U, ∀ j ∉ U, A i j = 0)
    (lower : 2 ≤ U.card) (upper : U.card ≤ 4) : Exclusion A := by
  have test (D : Face) (lo : 2 ≤ D.card) (hi : D.card ≤ 4) : OrderedSigns (pad A D) :=
    four _ (pad_neg D hn) (RelayChain.Obstructions.admissible_of_embedding (pad_embeds D hn) ha)
      D lo hi (supported_pad A D)
  have size : (Uᶜ).card = 6 - U.card := by rw [Finset.card_compl,Fintype.card_fin]
  exact exclusion_of_cut hn ha U closed (test U lower upper)
    (exclusion_of_ordered (test Uᶜ (by omega) (by omega)))

theorem supported_isolated (A : Interaction) (k : Species) :
    Supported (isolated A k) ({k}ᶜ) := by
  intro i j ne nz
  have hi : i ≠ k := by
    intro eq
    exact nz (by rw [isolated,ite_eq_right ne,ite_eq_left (Or.inl eq)])
  have hj : j ≠ k := by
    intro eq
    exact nz (by rw [isolated,ite_eq_right ne,ite_eq_left (Or.inr eq)])
  simpa using And.intro hi hj

/-- In the disconnected case a cut of the five-species restriction
extends to a cut of size 2–4 by placing the isolated vertex appropriately.
This step avoids needing separate tests for reducible five-species data. -/
theorem exclusion_of_isolated_cut (four : FourOrdered)
    {A : Interaction} (hn : ∀ i, A i i < 0) (ha : Admissible (graph A hn))
    (k : Species) (padK : Supported A ({k}ᶜ)) (strong : ¬ StrongOn A ({k}ᶜ)) :
    Exclusion A := by
  classical
  let D : Face := {k}ᶜ
  have witness : ∃ S : Face, S.Nonempty ∧ S ⊂ D ∧
      ∀ i ∈ S, ∀ j ∈ D, j ∉ S → A i j = 0 := by
    by_contra none
    exact strong (fun S ne sub closed => none ⟨S,ne,sub,closed⟩)
  obtain ⟨S,ne,small,closed⟩ := witness
  have outside (i j) (diff : i ≠ j) (nz : A i j ≠ 0) : i ∈ D ∧ j ∈ D := padK i j diff nz
  have source (i) (hi : i ∈ S) (j) (hj : j ∉ S) : A i j = 0 := by
    by_contra nz
    have diff : i ≠ j := fun h => hj (h ▸ hi)
    exact nz (closed i hi j (outside i j diff nz).2 hj)
  have size : D.card = 5 := by simp [D,Finset.card_compl,Species]
  have lt := Finset.card_lt_card small
  by_cases lower : 2 ≤ S.card
  · exact exclusion_of_middle four hn ha S source lower (by omega)
  have missing : k ∉ D := by simp [D]
  have absent : k ∉ S := fun h => missing (small.1 h)
  have singleton := Finset.card_pos.mpr ne
  have count : (insert k S).card = 2 := by rw [Finset.card_insert_of_notMem absent]; omega
  refine exclusion_of_middle four hn ha (insert k S) ?_ (by omega) (by omega)
  intro i hi j hj
  rcases Finset.mem_insert.mp hi with eq | inside
  · subst i
    by_contra nz
    have diff : k ≠ j := fun h => hj (h ▸ Finset.mem_insert_self k S)
    exact missing (outside k j diff nz).1
  · exact source i inside j (fun h => hj (Finset.mem_insert_of_mem h))

theorem exclusion_of_isolated (four : FourOrdered) (five : FiveExclusion)
    {A : Interaction} (hn : ∀ i, A i i < 0) (hc : Criterion (graph A hn))
    (k : Species) (padK : Supported A ({k}ᶜ)) : Exclusion A := by
  by_cases strong : StrongOn A ({k}ᶜ)
  · exact five A hn hc k padK strong
  · exact exclusion_of_isolated_cut four hn hc.1 k padK strong

/-- All reducible cases follow from the small strict-order and
five-species strict hybrid tests on uncoupled matrices. -/
theorem reducible_of_blocks (four : FourOrdered) (five : FiveExclusion) : ReducibleSuffices := by
  apply Coverage.reducible_of_singleton_and_middle
  · intro A hn hc k sep
    have good := criterion_of_embedding (isolated_embeds k hn) hc
    exact qualitative_of_no_marked hn hc.1 (Singleton.exclusion_of_frozen k hn hc.1 sep
      (exclusion_of_isolated four five (isolated_neg k hn) good k (supported_isolated A k)))
  · intro A hn hc S cut lo hi
    exact qualitative_of_no_marked hn hc.1 (exclusion_of_middle four hn hc.1 S cut.2.2 lo hi)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``exclusion_of_ordered, ``exclusion_of_middle,
      ``exclusion_of_isolated_cut, ``exclusion_of_isolated, ``reducible_of_blocks] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Block

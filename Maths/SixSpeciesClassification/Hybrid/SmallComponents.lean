import Maths.SixSpeciesClassification.Hybrid.FourOrder

/-! Unconditional positive direction for admissible patterns with all
strong components of size at most four. The small-components hypothesis
uses the cut characterization of strong connectivity. -/
namespace Maths.SixSpeciesClassification.Hybrid.Four
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)
open Block (StrongOn exclusion_of_isolated_cut exclusion_of_middle supported_isolated)
open _root_.Maths.SixSpeciesClassification.Hybrid.Singleton
  (Separated isolated isolated_neg isolated_admissible exclusion_of_frozen Exclusion)

def SmallComponents (A : Interaction) : Prop :=
  ∀ D : Face, 5 ≤ D.card → ¬ StrongOn A D

/-- A source or sink singleton may be the only initial or terminal
component. After isolating it the other five vertices still split. -/
private theorem small_single {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (small : SmallComponents A)
    (k : Species) (sep : Separated A k) : Exclusion A := by
  apply exclusion_of_frozen k hn ha sep
  apply exclusion_of_isolated_cut four_ordered (isolated_neg k hn)
    (isolated_admissible k hn ha) k (supported_isolated A k)
  intro strong
  apply small ({k}ᶜ) (by simp [Species,Finset.card_compl])
  intro S ne sub closed
  apply strong S ne sub
  intro i hi j hj outside
  simp [isolated,closed i hi j hj outside]

/-- Absence of any strong restriction of size at least five suffices.
There is no strong-case catalogue, arithmetic solver or external
permanence hypothesis in this theorem. -/
theorem small_components_exclusion {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (small : SmallComponents A) : Exclusion A := by
  have split : ∃ S : Face, Coverage.SourceCut A S := by
    by_contra none
    apply small Finset.univ (by simp [Species])
    intro S ne sub closed
    exact none ⟨S,ne,(Finset.ssubset_iff_subset_ne.mp sub).2,
      fun i hi j hj => closed i hi j (Finset.mem_univ j) hj⟩
  obtain ⟨S,cut⟩ := split
  have pos := Finset.card_pos.mpr cut.1
  have lt : S.card < 6 := by
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S,cut.2.1⟩)
    simpa [Species] using h
  by_cases one : S.card = 1
  · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
    exact small_single hn ha small k (Or.inl (fun j hj =>
      cut.2.2 k (by simp [hk]) j (by simp [hk,hj])))
  by_cases five : S.card = 5
  · have h : (Sᶜ).card = 1 := by rw [Finset.card_compl]; simp [Species,five]
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h
    have mem (i : Species) : i ∉ S ↔ i = k := by
      rw [← Finset.mem_compl,hk,Finset.mem_singleton]
    refine small_single hn ha small k (Or.inr (fun i hi => ?_))
    exact cut.2.2 i (Classical.byContradiction fun h => hi ((mem i).mp h)) k ((mem k).mpr rfl)
  exact exclusion_of_middle four_ordered hn ha S cut.2.2 (by omega) (by omega)

theorem qualitative_of_small_components {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (small : SmallComponents A) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  qualitative_of_no_marked hn ha (small_components_exclusion hn ha small)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``small_components_exclusion, ``qualitative_of_small_components] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Four

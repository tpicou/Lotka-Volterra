import Maths.SixSpeciesClassification.Hybrid.Permanence
import Maths.SixSpeciesClassification.Hybrid.Normalize

/-! Semantic target for the strict hybrid query. Free Boolean variables
are represented by sets. Only entries indexed by a missing species
are read. The arithmetic relaxation and its refutation are independent
obligations. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open PositiveEquilibriumNormalization (interaction diagonal_minus_one interaction_signs)
open Matrix
noncomputable section

abbrev Values := Face → Species → ℝ

/-- Boolean support conditions from invasion_hybrid.blocked_prefix and
invasion_query.smt_query with strict gains. We require only one active
successor with a genuine gain. Blockers may use the empty support. -/
def Query (a : Values) : Prop :=
  ∃ (P : Face) (m : Face → Prop), (∃ S, m S) ∧
    (∀ i, i ∉ P → ∃ S, P ⊆ S ∧ i ∉ S ∧
      (∀ j ∈ S, 0 < a (S.erase j) j) ∧ a S i ≤ 0) ∧
    ∀ S, m S → S ≠ ∅ ∧ S ≠ Finset.univ ∧ P ⊆ S ∧
      (∀ j ∈ S, 0 < a (S.erase j) j) ∧
      ∃ T, m T ∧ (∃ i, i ∈ T ∧ i ∉ S) ∧
        (∀ i, i ∈ T → i ∉ S → 0 < a S i) ∧
        (∀ i, i ∈ S → i ∉ T → a T i ≤ 0)

/-- It suffices to preserve strict positivity in both directions. The
complement includes zero, as required at losses and blockers. -/
theorem query_of_marked (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (a : Values)
    (link : ∀ S i, i ∉ S → (0 < numerator B r S i ↔ 0 < a S i))
    (h : ∃ P, Blocked (feasible B r) (rate B r) P ∧ Marked (feasible B r) (rate B r) P) :
    Query a := by
  have feasibleA (S : Face) (ok : feasible B r S) (i : Species) (hi : i ∈ S) :
      0 < a (S.erase i) i :=
    (link _ _ (Finset.notMem_erase _ _)).mp ((feasible_iff_numerator B r principal S).mp ok i hi)
  have pos (S : Face) (i : Species) (hi : i ∉ S) :
      0 < rate B r S i ↔ 0 < a S i :=
    (rate_pos_iff_numerator B r principal S i hi).trans (link S i hi)
  obtain ⟨P,blocked,m,live,next⟩ := h
  refine ⟨P,m,live,?_,?_⟩
  · intro i hi
    obtain ⟨S,inc,absent,ok,le⟩ := blocked i hi
    exact ⟨S,inc,absent,feasibleA S ok,le_of_not_gt fun gt => le.not_gt ((pos S i absent).mpr gt)⟩
  · intro S marked
    obtain ⟨ne,proper,inc,ok,T,target,gain,edge⟩ := next S marked
    obtain ⟨_,_,_,_,_,enter,leave⟩ := edge
    exact ⟨ne,proper,inc,feasibleA S ok,T,target,gain,
      fun i ht hs => (pos S i hs).mp (enter i ht hs),
      fun i hs ht => le_of_not_gt fun gt => (leave i hs ht).not_gt ((pos T i ht).mpr gt)⟩

/-- Use a full six-by-six determinant with identity columns off the
support. This avoids choosing an enumeration of each minor. -/
def unitValues (C : Interaction) (S : Face) (i : Species) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    ((ProfileAUVWBasis.basis (-C) (fun k => decide (k ∈ S))).updateCol i
      (fun k => -C k j)).det

/-- At the unit equilibrium the right-hand side is the sum of the
columns of -C. Replacing a missing column by a resident column gives
a repeated column, so all those summands vanish exactly. -/
theorem unitValues_eq (C : Interaction) (S : Face) (i : Species) (hi : i ∉ S) :
    numerator C (fun k => -∑ j, C k j) S i = unitValues C S i := by
  let M := ProfileAUVWBasis.basis (-C) (fun k => decide (k ∈ S))
  have rhs : (fun k => -∑ j, C k j) = (fun k => ∑ j, -C k j) := by
    funext k
    rw [Finset.sum_neg_distrib]
  rw [rhs]
  change M.cramer (fun k => ∑ j, -C k j) i = _
  rw [← sum_cramer_apply, unitValues, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [cramer_apply]
  by_cases hj : j ∉ S
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    have mem := not_not.mp hj
    have diff : j ≠ i := by rintro rfl; exact hi mem
    have col : (fun k => -C k j) = (fun k => M k j) := by
      funext k
      simp [M,ProfileAUVWBasis.basis,mem]
    rw [col]
    exact Matrix.det_updateCol_eq_zero diff

/-- A single refutation can cover any group of signed subpatterns, if
the relaxation allows the unit data for every normalized realization in
the group. This implication does not invoke hereditary permanence. -/
theorem qualitative_of_query_refutation {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (relax : Values → Prop)
    (represent : ∀ C : Interaction, Maths.LotkaVolterra.SameSigns C A →
      (∀ i, C i i = -1) → relax (unitValues C))
    (refute : ∀ a, relax a → ¬ Query a) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  apply qualitative_of_no_marked hn ha
  rintro B signs r ⟨q,hq,eq⟩ marked
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  let C := interaction B q
  have same : Maths.LotkaVolterra.SameSigns C A := by
    intro i j
    obtain ⟨neg,pos,_⟩ := interaction_signs B q hb hq i j
    exact ⟨neg.trans (signs i j).1,pos.trans (signs i j).2⟩
  apply refute _ (represent C same (diagonal_minus_one B q hb hq))
  refine query_of_marked B r (principal_of_admissible hb adm) (unitValues C) ?_ marked
  intro S i hi
  rw [← unitValues_eq C S i hi]
  exact normalized_sign B r q hb adm hq eq S i hi

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``query_of_marked, ``unitValues_eq, ``qualitative_of_query_refutation] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid

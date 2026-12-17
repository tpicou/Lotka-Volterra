import Maths.SixSpeciesClassification.PentagonExclusion
import Maths.SixSpeciesClassification.PentagonInventory
import Maths.SixSpeciesClassification.PentagonShortBounds

/-! The two-measure exclusion on all 67 listed records of the eight
classes. The last theorem keeps the facet and return refutations explicit. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.PentagonRows
open Maths.Counterexample CondensedFacetTransport

theorem shorter_provides : ∀ k ∈ rings, Provides k := by
  apply provide_all cover
  unfold templates
  refine List.forall_mem_cons.mpr ⟨Template0.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template1.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template2.bound,?_⟩
  simp

/-- Signed record membership chooses between the pentagon estimate and
the two smaller ring certificates. -/
theorem excluded {e : Entry} (he : e ∈ entries) {d : Record} (hd : d ∈ e.records)
    {B : Interaction} {r q : State} (signs : Realizes e.key.1 e.key.2 B)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive (Equiv.refl _) B r)) : Excluded B r d := by
  by_cases hit : (e.key,PentagonTemplate.recordKey d) ∈ PentagonTemplate.recordKeys
  · exact PentagonTemplate.excluded hit signs hq eq principal agree
  have mem : d ∈ (shorter e).records := List.mem_filter.mpr ⟨hd,by simp [hit]⟩
  obtain ⟨g,ok,hg⟩ := plan_for_record grouped (List.mem_map.mpr ⟨e,he,rfl⟩) mem
  intro v zero
  exact exclude_grouping (e := shorter e) (σ := Equiv.refl _) signs hq eq principal
    agree v zero g ok (shorter_provides _ hg)

private theorem combine_copies (d : Record) (ds : List Record)
    (same : ∀ t ∈ ds, t = d) : combine (d :: ds) = d := by
  induction ds with
  | nil => cases d; simp [combine]
  | cons t rest ih =>
    have ht := same t List.mem_cons_self
    subst t
    have tail := ih fun u hu => same u (List.mem_cons_of_mem _ hu)
    rw [combine,tail]
    cases d
    simp

theorem combined_mem {e : Entry} (he : e ∈ entries) {ds : List Record}
    (nonempty : ds ≠ []) (sub : ds.Sublist e.records)
    (compatible : ∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) : combine ds ∈ e.records := by
  cases ds with
  | nil => exact (nonempty rfl).elim
  | cons d ds =>
    have hd := sub.subset List.mem_cons_self
    have same (t) (ht : t ∈ ds) : t = d := by
      have ht' := List.mem_cons_of_mem d ht
      have c := compatible t ht' d List.mem_cons_self
      have s := separated e he t (sub.subset ht') d hd c.1 c.2
      cases t
      cases d
      simpa using s
    rw [combine_copies d ds same]
    exact hd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cycles : entries.all (fun e =>
    GraphDecision.cycleAccepts (signed e.key.1 e.key.2)) = true := by
  decide +kernel

/-- Every signed row still needs its own facet and return-path proofs,
with the exact record list from the inventory. -/
theorem qualitative_of_refutations {e : Entry} (he : e ∈ entries)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid e.key.1 e.key.2 v)
    (returns : Refuted e.key.1 e.key.2 e.records)
    (A : Interaction) (signsA : Realizes e.key.1 e.key.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  refine qualitative_of_joint_exclusion e facet (List.all_eq_true.mp cycles e he) returns
    (List.all_eq_true.mp inventory.2.2.2.2 e he) ?_ A signsA
  intro B r q signs hq eq principal ds nonempty sub compatible _ agree
  exact excluded he (combined_mem he nonempty sub compatible) signs hq eq principal agree

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``inventory, ``shorter_provides, ``excluded, ``qualitative_of_refutations] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.PentagonRows

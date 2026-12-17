import Maths.SixSpeciesClassification.GroupedCriterion
import Maths.SixSpeciesClassification.JointRecords
import Maths.SixSpeciesClassification.GroupedDualApplication

/-! A sufficient condition for a single signed row. This interface includes
overlapping records. The actual sign tests select a compatible sublist,
and every test implied by its combined bits is already in the sublist.
The remaining hypothesis is an exclusion of occupation laws, which may
use different mathematical arguments on different lists. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample CondensedFacetTransport ProfileACompactFlow
open ProfileAUVWMixtures (resident)

/-- Only the two-law obstruction is required. The same sign tests and
the same union of supports apply at every choice of the second law. -/
def Excluded (B : Interaction) (r : State) (d : Record) : Prop :=
  ∀ v : LocalMixture (Equiv.refl _) B r d,
    (∀ s, 0 < v.w s → ∃ t : LocalMixture (Equiv.refl _) B r d,
      ∀ i, resident s i = true → mixtureRate (Equiv.refl _) B r t.w i = 0) → False

def ClosedSigns (e : Entry) (ds : List Record) : Prop :=
  ∀ d ∈ e.records,
    d.high &&& (combine ds).high = d.high →
    d.low &&& (combine ds).low = d.low → d ∈ ds

theorem qualitative_of_joint_exclusion (e : Entry)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid e.key.1 e.key.2 v)
    (cycles : GraphDecision.cycleAccepts (signed e.key.1 e.key.2) = true)
    (returns : Refuted e.key.1 e.key.2 e.records)
    (valid : e.valid = true)
    (exclude : ∀ (B : Interaction) (r q : State),
      Realizes e.key.1 e.key.2 B →
      (∀ i, 0 < q i) → (∀ i, perCapita B r q i = 0) →
      PrincipalGrowth.PrincipalPositive 6 (-B) →
      ∀ ds : List Record, ds ≠ [] → ds.Sublist e.records →
      (∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) → ClosedSigns e ds →
      (combine ds).agrees (positive (Equiv.refl _) B r) → Excluded B r (combine ds))
    (A : Interaction) (matchesA : Realizes e.key.1 e.key.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  apply (ecological_iff_common A).mp
  apply (ecological_iff_of_admissible (diagonal matchesA) (admissible matchesA cycles)).mpr
  intro B same r equilibrium
  have signs : Realizes e.key.1 e.key.2 B := by
    intro i j
    have h := same i j
    refine ⟨?_,fun h₁ => h.2.mpr ((matchesA i j).2.1 h₁),fun h₂ => h.1.mpr ((matchesA i j).2.2 h₂)⟩
    intro absent
    rw [(matchesA i j).1 absent] at h
    exact le_antisymm (le_of_not_gt (mt h.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt h.1.mp (lt_irrefl _)))
  have flow := GroupedRows.return_flow_of_row (e := e) (r := r) facet cycles returns
    valid signs equilibrium
  have adm : RelayChain.Obstructions.Admissible (graph B (diagonal signs)) :=
    CondensedFacetTransport.admissible signs cycles
  by_contra bad
  obtain ⟨ds,ne,sub,truth,compatible,agree,v,laws⟩ :=
    failure_joint_mixture (diagonal signs) adm equilibrium valid flow bad
  obtain ⟨q,hq,eq⟩ := equilibrium
  exact exclude B r q signs hq eq (principal_of_admissible (diagonal signs) adm)
    ds ne sub compatible (closed_under_inclusion ds truth) agree v laws

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``qualitative_of_joint_exclusion
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo s!"AUDIT {``qualitative_of_joint_exclusion}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns

import Maths.SixSpeciesClassification.PentagonTemplate
import Maths.SixSpeciesClassification.PentagonRecords
import Maths.SixSpeciesClassification.JointCriterion

/-! Exclude the two-law obstruction for every signed record in the
pentagon list. Membership tests include the scope and both sign words.
This result leaves the choice of a record by the actual flow separate. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.PentagonTemplate
open Maths.Counterexample CondensedFacetTransport
open ProfileAUVWMixtures (resident)

private theorem checked_plan (c : RecordPlan) (hc : c ∈ plans) :
    c.placement.validFor c.query 5 = true ∧ c.plan.checkWide c.record = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid c hc)

/-- All eight ring queries, for arbitrary relabellings. -/
theorem provides (k : RingKey) (hk : k ∈ queries) : Provides k := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hk)
  exact c.placement.provides_of_validFor c.query 5 (checked_plan c hc).1 bound

private theorem key_injective : Function.Injective recordKey := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simpa [recordKey] using h

/-- The weights in the second law can depend on the chosen support of
the first law. No mass is prescribed for the other candidate supports. -/
theorem excludes {k : Nat × Nat} {d : Record} (member : (k,recordKey d) ∈ recordKeys)
    {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r q : State}
    (signs : Realizes k.1 k.2 (relabel σ B))
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0) : False := by
  obtain ⟨c,hc,h⟩ := List.mem_map.mp member
  obtain ⟨rfl,same⟩ := Prod.mk.inj h
  cases key_injective same
  have query : c.query ∈ queries := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
  exact c.plan.exclude_wide (k := c.key) (checked_plan c hc).2
    (provides c.query query) signs hq eq principal agree v zero

/-- Interface for the joint criterion in catalogue coordinates. -/
theorem excluded {k : Nat × Nat} {d : Record} (member : (k,recordKey d) ∈ recordKeys)
    {B : Interaction} {r q : State} (signs : Realizes k.1 k.2 B)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive (Equiv.refl _) B r)) : Excluded B r d :=
  excludes member (σ := Equiv.refl _) signs hq eq principal agree

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``bound, ``provides, ``excludes, ``excluded] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.PentagonTemplate

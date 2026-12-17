import Maths.SixSpeciesClassification.Hybrid.Trace1347Conclusion
import Maths.SixSpeciesClassification.Hybrid.Wall1347Orbits

/-! Unconditional application of the optional 1347 proof. There is no SAT,
assignment, flow or certificate premise in the permanence implication. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1347
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open MinorDictionary1347 (key)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem resolved : Coverage.Extra.Resolves keys := resolve Trace1347.excludes

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1347) := by
  rw [includes_template.2]
  exact resolved key includes_template.1

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem forty_eight :
    keys.length = 48 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Coverage.Points.Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨distinct_orbits.1,distinct_orbits.2.1,distinct_orbits.2.2.1,distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved,``permanent_point,``end_to_end,``forty_eight] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall1347

import Maths.SixSpeciesClassification.Hybrid.Wall1191Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1749Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1620Permanent

/-! Combine the three assignments after checking signed orbit separation
on their entire union. The three individual proofs need only their own
real exclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallTrio
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := WallTrioKeys.keys

theorem resolved : Coverage.Extra.Resolves keys :=
  Coverage.Extra.join (Coverage.Extra.join Wall1191.resolved Wall1749.resolved)
    Wall1620.resolved

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem one_hundred_sixteen :
    keys.length = 116 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨WallTrioKeys.checked.1,WallTrioKeys.checked.2,WallTrioKeys.distinct_orbits.2.2.1,
    WallTrioKeys.distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``one_hundred_sixteen] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallTrio

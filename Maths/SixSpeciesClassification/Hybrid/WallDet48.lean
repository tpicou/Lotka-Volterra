import Maths.SixSpeciesClassification.Hybrid.Wall1937Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1123Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1200Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1045Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1153Permanent
import Maths.SixSpeciesClassification.Hybrid.Wall1203Permanent

/-! Combine the six assignments after checking signed orbit separation
on their entire union. The six individual proofs need only their own
real exclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallDet48
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := WallDet48Keys.keys

theorem resolved : Coverage.Extra.Resolves keys :=
  Coverage.Extra.join (Coverage.Extra.join (Coverage.Extra.join (Coverage.Extra.join (Coverage.Extra.join (Wall1937.resolved) Wall1123.resolved) Wall1200.resolved) Wall1045.resolved) Wall1153.resolved) Wall1203.resolved

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem forty_eight :
    keys.length = 48 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨WallDet48Keys.checked.1,WallDet48Keys.checked.2,WallDet48Keys.distinct_orbits.2.2.1,
    WallDet48Keys.distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``forty_eight] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.WallDet48

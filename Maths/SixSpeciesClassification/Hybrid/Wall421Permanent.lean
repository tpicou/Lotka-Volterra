import Maths.SixSpeciesClassification.Hybrid.Wall421Keys
import Maths.SixSpeciesClassification.Hybrid.Trace421Conclusion

/-! Point 421, signed subpatterns and relabelings. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall421
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := Wall421Keys.keys

theorem required : WallInput.Required
    (Wall421Keys.arcs,Wall421Keys.negatives) :=
  Trace421.excludes

theorem resolved : Coverage.Extra.Resolves keys := Wall421Keys.resolve required

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 421) :=
  resolved _ Wall421Keys.includes

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem nine :
    keys.length = 9 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨Wall421Keys.checked.1,Wall421Keys.checked.2,Wall421Keys.distinct_orbits.2.2.1,
    Wall421Keys.distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``required, ``resolved, ``permanent_point, ``end_to_end, ``nine] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall421

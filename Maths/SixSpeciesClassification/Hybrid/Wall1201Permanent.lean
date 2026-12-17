import Maths.SixSpeciesClassification.Hybrid.Wall1201Keys
import Maths.SixSpeciesClassification.Hybrid.Trace1201Conclusion

/-! Point 1201, signed subpatterns and relabelings. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall1201
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := Wall1201Keys.keys

theorem required : WallInput.Required
    (Wall1201Keys.arcs,Wall1201Keys.negatives) :=
  Trace1201.excludes

theorem resolved : Coverage.Extra.Resolves keys := Wall1201Keys.resolve required

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 1201) :=
  resolved _ Wall1201Keys.includes

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem sixteen :
    keys.length = 16 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨Wall1201Keys.checked.1,Wall1201Keys.checked.2,Wall1201Keys.distinct_orbits.2.2.1,
    Wall1201Keys.distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``required, ``resolved, ``permanent_point, ``end_to_end, ``sixteen] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall1201

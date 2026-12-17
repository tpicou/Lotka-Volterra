import Maths.SixSpeciesClassification.Hybrid.Wall2028Keys
import Maths.SixSpeciesClassification.Hybrid.Trace2028Conclusion

/-! Point 2028, signed subpatterns and relabelings. -/
namespace Maths.SixSpeciesClassification.Hybrid.Wall2028
open Maths.Counterexample
open CondensedFacetTransport (Realizes)
open Coverage.Points (Key)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def keys : List Key := Wall2028Keys.keys

theorem required : WallInput.Required
    (Coverage.Portfolio2028.arcs,Coverage.Portfolio2028.negatives) :=
  Trace2028.excludes

theorem resolved : Coverage.Extra.Resolves keys := by
  apply Wall2028Keys.resolve
  intro a n sub
  have cycles : GraphDecision.cycleAccepts (CondensedFacetTransport.signed
      Coverage.Portfolio2028.arcs Coverage.Portfolio2028.negatives) = true := by decide +kernel
  exact WallInput.of_subpattern (k := (Coverage.Portfolio2028.arcs,
    Coverage.Portfolio2028.negatives)) sub cycles required

theorem permanent_point : Coverage.Points.PermanentKey (Coverage.Points.representative 2028) :=
  resolved _ Wall2028Keys.includes

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,signs⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ signs)

theorem sixty_five :
    keys.length = 65 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨Wall2028Keys.checked.1,Wall2028Keys.checked.2,Wall2028Keys.distinct_orbits.2.2.1,
    Wall2028Keys.distinct_orbits.2.2.2,end_to_end⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``required, ``resolved, ``permanent_point, ``end_to_end, ``sixty_five] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Wall2028

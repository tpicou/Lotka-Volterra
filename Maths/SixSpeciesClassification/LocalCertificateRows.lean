import Maths.SixSpeciesClassification.TwoLossLocal
import Maths.SixSpeciesClassification.FourGainLocal
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Local exclusions for two further families of certificate rows. This
allows the finite checks to be supplied separately, for any sublist, while
retaining the exact records used to prove the local inequalities. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.LocalCertificateRows
open Maths.Counterexample CondensedFacetTransport

def entries : List Entry := FourGain.entries ++ TwoLoss.entries

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inventory :
    entries.length = 123 ∧ (entries.map Entry.key).Nodup ∧
    (entries.map (fun e => e.records.length)).sum = 561 ∧
    ∀ k ∈ entries.map Entry.key, k ∈ CertificateOrbits.keys := by
  decide +kernel

theorem all_local_exclusions : ∀ e ∈ entries, ExcludesLocal e := by
  intro e he
  rcases List.mem_append.mp he with left | right
  · exact FourGain.all_local_exclusions e left
  · exact TwoLoss.all_local_exclusions e right

/-- Each batch still requires both kinds of finite coverage. Subset
membership concerns the entire entry, including all signs and scopes. -/
theorem permanent_of_refutations_for_subset (es : List Entry)
    (sub : ∀ e ∈ es, e ∈ entries)
    (facets : CondensedCatalogue.Verified (es.map Entry.key))
    (returns : Verified es)
    (A : Interaction) (member : ∃ k ∈ es.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  refine permanent_of_local_exclusion facets returns ?_ ?_
    (fun e h => all_local_exclusions e (sub e h)) A member
  · apply List.all_eq_true.mpr
    intro e he
    rcases List.mem_append.mp (sub e he) with left | right
    · exact List.all_eq_true.mp FourGain.inventory.2.2.2 e left
    · exact List.all_eq_true.mp TwoLoss.inventory.2.2.2 e right
  · intro e he
    rcases List.mem_append.mp (sub e he) with left | right
    · exact FourGain.separated e left
    · exact TwoLoss.separated e right

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``inventory, ``all_local_exclusions, ``permanent_of_refutations_for_subset] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.LocalCertificateRows

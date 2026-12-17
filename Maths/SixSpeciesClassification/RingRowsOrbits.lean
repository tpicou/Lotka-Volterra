import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.GroupedOrbits

/-! Place the 53 signed rows beside the earlier 139 and eight, within
the 680-class cohort. -/
namespace Maths.SixSpeciesClassification.RingRows
open Maths.Counterexample CondensedFacetTransport

def keys : List (Nat × Nat) := condensedRows%
  (include_str "../../research/six-species-classification/ring-rows/keys.tsv")

def combined : List (Nat × Nat) := GroupedRows.combined ++ keys

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked : keys.length = 53 ∧ combined.length = 200 ∧ combined.Nodup ∧
    ∀ k ∈ combined, k ∈ CertificateOrbits.keys := by
  decide +kernel

theorem distinct_orbits :
    combined.length = 200 ∧ combined.Nodup ∧
    (∀ k ∈ combined, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ combined → ∀ l ∈ combined,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.2.1,checked.2.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2.2 k hk) l (checked.2.2.2 l hl)

end Maths.SixSpeciesClassification.RingRows

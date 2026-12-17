import Maths.SixSpeciesClassification.Hybrid.FrontierDecode
import Maths.SixSpeciesClassification.Hybrid.Frontier30Faces
import Maths.SixSpeciesClassification.Hybrid.WallOptional
import Maths.SixSpeciesClassification.Hybrid.FilteredDecode
import Maths.SixSpeciesClassification.Hybrid.FilteredFinish1706
import Maths.SixSpeciesClassification.Hybrid.FilteredFinish1723
import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident

-- shared31 section PortfolioFrontierResident
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.FrontierDecode
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.Frontier30Faces
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
open Maths.Counterexample

noncomputable section

theorem signAt_eq : signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- Unsaturated mean growth on every physically occupied subfamily of
the eleven specified masks, allowing arbitrary deletion of optional edges. -/
theorem not_saturated (pt : Point) {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → feasible B r S)
    (support : ∀ S, 0 < w S → S ∈ group pt) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨g,v,x,h⟩ := normalized pt diag fit principal hq eq w nn total physical support mean
  exact h.impossible

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident

-- shared31 section PortfolioFilteredResident
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.FilteredDecode
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.FilteredFinish1706
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.FilteredFinish1723
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFilteredResident
open Maths.Counterexample

noncomputable section

theorem signAt_eq : signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- Unsaturated mean growth on every physically occupied subfamily of
the seven specified masks, allowing arbitrary deletion of optional edges. -/
theorem not_saturated (pt : Point) {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → feasible B r S)
    (support : ∀ S, 0 < w S → S ∈ group pt) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨g,v,x,hg,h⟩ := normalized pt diag fit principal hq eq w nn total physical support mean
  cases pt
  · exact h.impossible1706 hg
  · exact h.impossible1723 hg

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFilteredResident

-- shared31 section Portfolio1952Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared31 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1952. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1952Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x7659a2110,0x541900100)

def rows : List OptionalPilot.Row :=
  [⟨(0x66a908420,0x602008020),0x725822110,0x501800100,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩,
      ⟨(0x76c890220,0x704000220),0x765822110,0x541800100,![3,1,0,2,4,5],![2,1,3,0,4,5]⟩,
      ⟨(0x7218a2210,0x601020200),0x7218a2110,0x501800100,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x7618a2210,0x641020200),0x7618a2110,0x541800100,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x7298a2210,0x601020200),0x7258a2110,0x501800100,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x7698a2210,0x641020200),0x7658a2110,0x541800100,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x7298a8210,0x601028200),0x725922110,0x501900100,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x7aa868408,0x682028008),0x765922110,0x541900100,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x7259a2110,0x501900100),0x7259a2110,0x501900100,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x7659a2110,0x541900100),0x7659a2110,0x541900100,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x72a8a1204,0x328001200),0x7219a2110,0x501900100,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x76a8a1204,0x368001200),0x7619a2110,0x541900100,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x66a908420,0x602008020), (0x76c890220,0x704000220), (0x7218a2210,0x601020200),
      (0x7618a2210,0x641020200), (0x7298a2210,0x601020200), (0x7698a2210,0x641020200),
      (0x7298a8210,0x601028200), (0x7aa868408,0x682028008), (0x7259a2110,0x501900100),
      (0x7659a2110,0x541900100), (0x72a8a1204,0x328001200), (0x76a8a1204,0x368001200)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1952 ∧
    keys = [representative 609, representative 611, representative 634, representative 635,
      representative 1036, representative 1037, representative 1038, representative 1039,
      representative 1951, representative 1952, representative 1953, representative 1954] ∧
    cohort = [representative 609, representative 611, representative 634, representative 635,
      representative 1036, representative 1037, representative 1038, representative 1039,
      representative 1951, representative 1952, representative 1953, representative 1954] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 12 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 12 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 0 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 12 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1952Keys

-- shared31 section Portfolio1041Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared31 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1041. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1041Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x6e9928a10,0x641008a00)

def rows : List OptionalPilot.Row :=
  [⟨(0x66a928420,0x602008020),0x6a9928810,0x601008800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x6ea928420,0x682008020),0x6e9928810,0x641008800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x6a9928a10,0x601008a00),0x6a9928a10,0x601008a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x6e9928a10,0x641008a00),0x6e9928a10,0x641008a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x66a928420,0x602008020), (0x6ea928420,0x682008020), (0x6a9928a10,0x601008a00),
      (0x6e9928a10,0x641008a00)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1041 ∧
    keys = [representative 617, representative 619, representative 1040, representative 1041] ∧
    cohort = [representative 617, representative 619, representative 1040, representative 1041] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 4 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 4 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 0 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 4 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1041Keys

-- shared31 section Portfolio1697Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared31 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1697. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1697Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x7a3c62110,0x580c02010)

def rows : List OptionalPilot.Row :=
  [⟨(0x723862408,0x600060400),0x723862110,0x500802010,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x5a38a1210,0x4800a0010),0x6a3862110,0x480802010,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x7a38a1210,0x6800a0010),0x7a3862110,0x580802010,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x723c62110,0x500c02010),0x723c62110,0x500c02010,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x4eac52120,0x22c02020),0x6a3c62110,0x480c02010,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x7a3c62110,0x580c02010),0x7a3c62110,0x580c02010,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x723862408,0x600060400), (0x7a38a1210,0x6800a0010), (0x723c62110,0x500c02010),
      (0x7a3c62110,0x580c02010)]

def extra : List Key :=
  [(0x5a38a1210,0x4800a0010), (0x4eac52120,0x22c02020)]

theorem aligned :
    host = representative 1697 ∧
    keys = [representative 1664, representative 1666, representative 1667, representative 1694,
      representative 1696, representative 1697] ∧
    cohort = [representative 1664, representative 1667, representative 1694, representative 1697] ∧
    extra = [representative 1666, representative 1696] := by decide +kernel

theorem checked : keys.length = 6 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 4 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 2 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 6 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1697Keys

-- shared31 section Portfolio1706Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared31 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1706. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1706Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x5cac11a04,0x480411000)

def rows : List OptionalPilot.Row :=
  [⟨(0xc6528620,0xc2008000),0x18ac11a04,0x80411000,![0,4,5,1,3,2],![0,3,5,4,1,2]⟩,
      ⟨(0x1cac11a04,0x80411000),0x1cac11a04,0x80411000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x58ac11a04,0x480411000),0x58ac11a04,0x480411000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5cac11a04,0x480411000),0x5cac11a04,0x480411000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0xc6528620,0xc2008000), (0x1cac11a04,0x80411000), (0x58ac11a04,0x480411000),
      (0x5cac11a04,0x480411000)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1706 ∧
    keys = [representative 940, representative 1703, representative 1705, representative 1706] ∧
    cohort = [representative 940, representative 1703, representative 1705, representative 1706] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 4 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 4 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 0 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 4 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1706Keys

-- shared31 section Portfolio1723Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared31 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1723. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1723Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x58ac11a14,0x580400004)

def rows : List OptionalPilot.Row :=
  [⟨(0xc6528620,0x2028020),0x18ac11a04,0x180400004,![0,4,5,1,3,2],![0,3,5,4,1,2]⟩,
      ⟨(0x18a870528,0xa020008),0x18ac11a14,0x180400004,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩,
      ⟨(0x58ac11a04,0x580400004),0x58ac11a04,0x580400004,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x58ac11a14,0x580400004),0x58ac11a14,0x580400004,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0xc6528620,0x2028020), (0x18a870528,0xa020008), (0x58ac11a04,0x580400004),
      (0x58ac11a14,0x580400004)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1723 ∧
    keys = [representative 939, representative 1699, representative 1704, representative 1723] ∧
    cohort = [representative 939, representative 1699, representative 1704, representative 1723] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 4 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 4 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 0 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 4 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1723Keys

-- shared31 section SectionInventory647
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1952Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1041Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1697Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1706Keys
-- shared31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1723Keys

/-! Distinctness and membership only. Each of the five separate section
theorems supplies its own dynamical conclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory647
open Maths.Counterexample CondensedFacetTransport
open Coverage
open CertificateOrbits (keyScore score_of_realizes)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def batch : List (Nat × Nat) :=
  Portfolio1952Keys.keys ++
  (Portfolio1041Keys.keys ++
  (Portfolio1697Keys.keys ++
  (Portfolio1706Keys.keys ++
  (Portfolio1723Keys.keys))))

def additions : List (Nat × Nat) :=
  Portfolio1952Keys.cohort ++
  (Portfolio1041Keys.cohort ++
  (Portfolio1697Keys.cohort ++
  (Portfolio1706Keys.cohort ++
  (Portfolio1723Keys.cohort))))

def keys : List (Nat × Nat) := SectionInventory619.keys ++ additions

theorem batch_distinct :
    batch.length = 30 ∧ batch.Nodup ∧
    (∀ k ∈ batch, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ batch → ∀ l ∈ batch,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  have nodup : batch.Nodup := by decide +kernel
  have scores : (batch.map keyScore).Nodup := by decide +kernel
  refine ⟨by decide +kernel,nodup,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl a b
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on nodup).mp scores k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem fresh :
    additions.length = 28 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory619.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory619.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  simp only [additions,List.mem_append] at hk
  rcases hk with a | a | a | a | a
  · exact Portfolio1952Keys.cohort_checked.2.2 k a
  · exact Portfolio1041Keys.cohort_checked.2.2 k a
  · exact Portfolio1697Keys.cohort_checked.2.2 k a
  · exact Portfolio1706Keys.cohort_checked.2.2 k a
  · exact Portfolio1723Keys.cohort_checked.2.2 k a

theorem checked :
    keys.length = 647 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory619.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory619.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory619.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 647 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Nat × Nat), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l := by
  refine ⟨checked.1,checked.2.1,fun k _ => CertificateOrbits.representative k,?_⟩
  intro B k hk l hl
  exact CertificateOrbits.orbit_unique B k (checked.2.2 k hk) l (checked.2.2 l hl)

open Lean Elab Command in
run_cmd do
  for decl in #[``batch_distinct, ``fresh, ``checked, ``distinct_orbits] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.SectionInventory647

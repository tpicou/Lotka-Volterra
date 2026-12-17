import Maths.SixSpeciesClassification.Hybrid.NestedDecode
import Maths.SixSpeciesClassification.Hybrid.NestedFinal
import Maths.SixSpeciesClassification.Hybrid.WallOptional
import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.Hybrid.SectionInventory600

-- shared29 section PortfolioNestedResident
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.NestedDecode
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.NestedFinal
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
open Maths.Counterexample

noncomputable section

theorem signAt_eq : signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- Unsaturated mean growth on every physically occupied subfamily of
the nine specified masks, allowing arbitrary deletion of optional edges. -/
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
  exact Nested.impossible h

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident

-- shared29 section Portfolio1725Keys
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared29 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1725. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1725Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x6e9518850,0x4c1418000)

def rows : List OptionalPilot.Row :=
  [⟨(0x6a190a810,0xa0900010),0x4a9508850,0x481408000,![2,0,1,5,3,4],![1,2,0,4,5,3]⟩,
      ⟨(0x662909c20,0x60900c00),0x4a9518850,0x481418000,![0,2,1,5,3,4],![0,2,1,4,5,3]⟩,
      ⟨(0x66a928420,0x62828000),0x6a9518810,0x481418000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x76c490220,0x544400200),0x6e9508810,0x4c1408000,![1,2,0,3,4,5],![2,0,1,3,4,5]⟩,
      ⟨(0x6ea518420,0x4c2418000),0x6e9518810,0x4c1418000,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x6ac852808,0xa4800008),0x6a9508850,0x481408000,![2,0,1,3,5,4],![1,2,0,3,5,4]⟩,
      ⟨(0x66a928460,0x62828000),0x6a9518850,0x481418000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x7aa462408,0x582400008),0x6e9508850,0x4c1408000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x6a6852808,0xa6800008),0x4e9508850,0x4c1408000,![2,0,1,3,5,4],![1,2,0,3,5,4]⟩,
      ⟨(0x663928460,0x63828000),0x4e9518850,0x4c1418000,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x6e9518850,0x4c1418000),0x6e9518850,0x4c1418000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x6a190a810,0xa0900010), (0x662909c20,0x60900c00), (0x66a928420,0x62828000),
      (0x76c490220,0x544400200), (0x6ea518420,0x4c2418000), (0x6ac852808,0xa4800008),
      (0x66a928460,0x62828000), (0x7aa462408,0x582400008), (0x6a6852808,0xa6800008),
      (0x663928460,0x63828000), (0x6e9518850,0x4c1418000)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1725 ∧
    keys = [representative 579, representative 580, representative 618, representative 708,
      representative 765, representative 1048, representative 1049, representative 1105,
      representative 1677, representative 1678, representative 1725] ∧
    cohort = [representative 579, representative 580, representative 618, representative 708,
      representative 765, representative 1048, representative 1049, representative 1105,
      representative 1677, representative 1678, representative 1725] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 11 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 11 ∧ cohort.Nodup ∧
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
    keys.length = 11 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1725Keys

-- shared29 section Portfolio1711Keys
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared29 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1711. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1711Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x563d28460,0x63920000)

def rows : List OptionalPilot.Row :=
  [⟨(0x662918460,0x62808000),0x562528460,0x62120000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x36c8b0260,0x648a0000),0x562d28460,0x62920000,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x4e6c52808,0xa6840000),0x563d08460,0x63900000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x663918460,0x63808000),0x563528460,0x63120000,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x563d28460,0x63920000),0x563d28460,0x63920000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x2e990a810,0xa1900000),0x562d08460,0x62900000,![2,0,1,4,3,5],![1,2,0,4,3,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x662918460,0x62808000), (0x36c8b0260,0x648a0000), (0x663918460,0x63808000),
      (0x563d28460,0x63920000)]

def extra : List Key :=
  [(0x4e6c52808,0xa6840000), (0x2e990a810,0xa1900000)]

theorem aligned :
    host = representative 1711 ∧
    keys = [representative 911, representative 913, representative 1707, representative 1708,
      representative 1711, representative 2099] ∧
    cohort = [representative 911, representative 913, representative 1708, representative 1711] ∧
    extra = [representative 1707, representative 2099] := by decide +kernel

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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1711Keys

-- shared29 section Portfolio626Keys
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared29 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 626. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio626Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x6eb928420,0x63828000)

def rows : List OptionalPilot.Row :=
  [⟨(0x76c890220,0x64800200),0x6ea908420,0x62808000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x6ea928420,0x62828000),0x6ea928420,0x62828000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x7ae850808,0xa6800008),0x6eb908420,0x63808000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x6eb928420,0x63828000),0x6eb928420,0x63828000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x76c890220,0x64800200), (0x6ea928420,0x62828000), (0x7ae850808,0xa6800008),
      (0x6eb928420,0x63828000)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 626 ∧
    keys = [representative 612, representative 620, representative 625, representative 626] ∧
    cohort = [representative 612, representative 620, representative 625, representative 626] ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio626Keys

-- shared29 section SectionInventory619
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.SectionInventory600
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1725Keys
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1711Keys
-- shared29 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio626Keys

/-! Distinctness and membership only. Each of the three separate section
theorems supplies its own dynamical conclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory619
open Maths.Counterexample CondensedFacetTransport
open Coverage
open CertificateOrbits (keyScore score_of_realizes)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def batch : List (Nat × Nat) :=
  Portfolio1725Keys.keys ++
  (Portfolio1711Keys.keys ++
  (Portfolio626Keys.keys))

def additions : List (Nat × Nat) :=
  Portfolio1725Keys.cohort ++
  (Portfolio1711Keys.cohort ++
  (Portfolio626Keys.cohort))

def keys : List (Nat × Nat) := SectionInventory600.keys ++ additions

theorem batch_distinct :
    batch.length = 21 ∧ batch.Nodup ∧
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
    additions.length = 19 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory600.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory600.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  simp only [additions,List.mem_append] at hk
  rcases hk with a | (a | a)
  · exact Portfolio1725Keys.cohort_checked.2.2 k a
  · exact Portfolio1711Keys.cohort_checked.2.2 k a
  · exact Portfolio626Keys.cohort_checked.2.2 k a

theorem checked :
    keys.length = 619 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory600.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory600.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory600.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 619 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.SectionInventory619

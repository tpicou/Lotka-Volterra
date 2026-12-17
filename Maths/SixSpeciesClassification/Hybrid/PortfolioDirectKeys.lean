import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident

-- shared36 section Portfolio890Keys
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared36 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 890. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio890Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x763c98420,0x440c10400)

def rows : List OptionalPilot.Row :=
  [⟨(0x2e4910810,0x80810010),0x362890420,0x40810400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x6e4910810,0x480810010),0x762890420,0x440810400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x2e6910810,0x80810010),0x363890420,0x40810400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x6e6910810,0x480810010),0x763890420,0x440810400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x2e6d10810,0x80c10010),0x363c90420,0x40c10400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x6e6d10810,0x480c10010),0x763c90420,0x440c10400,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x363898420,0x40810400),0x363898420,0x40810400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x763898420,0x440810400),0x763898420,0x440810400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x363c98420,0x40c10400),0x363c98420,0x40c10400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x763c98420,0x440c10400),0x763c98420,0x440c10400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x362898420,0x40810400),0x362898420,0x40810400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x762898420,0x440810400),0x762898420,0x440810400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x4ec908808,0xa8008008),0x362c90420,0x40c10400,![2,0,1,4,3,5],![1,2,0,4,3,5]⟩,
      ⟨(0x6ec908808,0x2a8008008),0x762c90420,0x440c10400,![2,0,1,4,3,5],![1,2,0,4,3,5]⟩,
      ⟨(0x56a898220,0x68008200),0x362c98420,0x40c10400,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x76a898220,0x268008200),0x762c98420,0x440c10400,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x363c98420,0x40c10400), (0x763c98420,0x440c10400)]

def extra : List Key :=
  [(0x2e4910810,0x80810010), (0x6e4910810,0x480810010), (0x2e6910810,0x80810010),
      (0x6e6910810,0x480810010), (0x2e6d10810,0x80c10010), (0x6e6d10810,0x480c10010),
      (0x363898420,0x40810400), (0x763898420,0x440810400), (0x362898420,0x40810400),
      (0x762898420,0x440810400), (0x4ec908808,0xa8008008), (0x6ec908808,0x2a8008008),
      (0x56a898220,0x68008200), (0x76a898220,0x268008200)]

theorem aligned :
    host = representative 890 ∧
    keys = [representative 217, representative 218, representative 237, representative 238,
      representative 425, representative 426, representative 842, representative 843,
      representative 889, representative 890, representative 979, representative 980,
      representative 1026, representative 1027, representative 1076, representative 1077] ∧
    cohort = [representative 889, representative 890] ∧
    extra = [representative 217, representative 218, representative 237, representative 238,
      representative 425, representative 426, representative 842, representative 843,
      representative 979, representative 980, representative 1026, representative 1027,
      representative 1076, representative 1077] := by decide +kernel

theorem checked : keys.length = 16 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ CertificateOrbits.keys := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 2 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 14 ∧ extra.Nodup ∧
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
    keys.length = 16 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio890Keys

-- shared36 section Portfolio1355Keys
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared36 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1355. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1355Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x5e9c72c20,0x440430c00)

def rows : List OptionalPilot.Row :=
  [⟨(0x5ecd20820,0x500400820),0x5e9c60820,0x440420800,![1,2,0,3,4,5],![2,0,1,3,4,5]⟩,
      ⟨(0x5ecd20810,0x500400810),0x5e9c60420,0x440420400,![1,2,0,3,4,5],![2,0,1,3,4,5]⟩,
      ⟨(0x5eacb0820,0x480430020),0x5e9c70820,0x440430800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x1eacb0810,0x80430010),0x1e9c70420,0x40430400,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5eacb0810,0x480430010),0x5e9c70420,0x440430400,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x1e9c70c20,0x40430c00),0x1e9c70c20,0x40430c00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5e9c70c20,0x440430c00),0x5e9c70c20,0x440430c00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5eaca1820,0x480420020),0x5e9c62820,0x440420800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5eaca1810,0x480420010),0x5e9c62420,0x440420400,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5e9c70920,0x440430800),0x5e9c62c20,0x440420c00,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x4e9c70520,0x440430400),0x569c52c20,0x440410c00,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x1eac91820,0x80410020),0x1e9c52820,0x40410800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5aac91820,0x480410020),0x569c52820,0x440410800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5eac91820,0x480410020),0x5e9c52820,0x440410800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x1eacb1820,0x80430020),0x1e9c72820,0x40430800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5aacb1820,0x480430020),0x569c72820,0x440430800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5eacb1820,0x480430020),0x5e9c72820,0x440430800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x1e9c70520,0x40430400),0x1e9c52c20,0x40410c00,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x5e9c70520,0x440430400),0x5e9c52c20,0x440410c00,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩,
      ⟨(0x1eacb1810,0x80430010),0x1e9c72420,0x40430400,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x5eacb1810,0x480430010),0x5e9c72420,0x440430400,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x1e9c72c20,0x40430c00),0x1e9c72c20,0x40430c00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x569c72c20,0x440430c00),0x569c72c20,0x440430c00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x5e9c72c20,0x440430c00),0x5e9c72c20,0x440430c00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x5e9c72c20,0x440430c00)]

def extra : List Key :=
  [(0x5ecd20820,0x500400820), (0x5ecd20810,0x500400810), (0x5eacb0820,0x480430020),
      (0x1eacb0810,0x80430010), (0x5eacb0810,0x480430010), (0x1e9c70c20,0x40430c00),
      (0x5e9c70c20,0x440430c00), (0x5eaca1820,0x480420020), (0x5eaca1810,0x480420010),
      (0x5e9c70920,0x440430800), (0x4e9c70520,0x440430400), (0x1eac91820,0x80410020),
      (0x5aac91820,0x480410020), (0x5eac91820,0x480410020), (0x1eacb1820,0x80430020),
      (0x5aacb1820,0x480430020), (0x5eacb1820,0x480430020), (0x1e9c70520,0x40430400),
      (0x5e9c70520,0x440430400), (0x1eacb1810,0x80430010), (0x5eacb1810,0x480430010),
      (0x1e9c72c20,0x40430c00), (0x569c72c20,0x440430c00)]

theorem aligned :
    host = representative 1355 ∧
    keys = [representative 290, representative 329, representative 332, representative 361,
      representative 362, representative 363, representative 364, representative 1226,
      representative 1245, representative 1248, representative 1324, representative 1331,
      representative 1332, representative 1333, representative 1334, representative 1335,
      representative 1336, representative 1348, representative 1349, representative 1350,
      representative 1352, representative 1353, representative 1354, representative 1355] ∧
    cohort = [representative 1355] ∧
    extra = [representative 290, representative 329, representative 332, representative 361,
      representative 362, representative 363, representative 364, representative 1226,
      representative 1245, representative 1248, representative 1324, representative 1331,
      representative 1332, representative 1333, representative 1334, representative 1335,
      representative 1336, representative 1348, representative 1349, representative 1350,
      representative 1352, representative 1353, representative 1354] := by decide +kernel

theorem checked : keys.length = 24 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ CertificateOrbits.keys := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 1 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 23 ∧ extra.Nodup ∧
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
    keys.length = 24 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1355Keys

-- shared36 section Portfolio740Keys
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared36 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 740. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio740Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x6ec470a08,0x688010008)

def rows : List OptionalPilot.Row :=
  [⟨(0x5a14a8210,0x500000210),0x4e4450a08,0x480010008,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x4e4470a08,0x480010008),0x4e4470a08,0x480010008,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x6c9528c10,0x680408010),0x6cc470a08,0x688010008,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x6a5858c08,0x224000808),0x4ec470a08,0x488010008,![0,2,1,3,5,4],![0,2,1,3,5,4]⟩,
      ⟨(0x2c9528c10,0x280408010),0x4cc470a08,0x488010008,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x6a5858c08,0x224000808)]

def extra : List Key :=
  [(0x5a14a8210,0x500000210), (0x4e4470a08,0x480010008), (0x6c9528c10,0x680408010),
      (0x2c9528c10,0x280408010)]

theorem aligned :
    host = representative 740 ∧
    keys = [representative 662, representative 664, representative 734, representative 1091,
      representative 2083] ∧
    cohort = [representative 1091] ∧
    extra = [representative 662, representative 664, representative 734, representative 2083] := by decide +kernel

theorem checked : keys.length = 5 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ CertificateOrbits.keys := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 1 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 4 ∧ extra.Nodup ∧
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
    keys.length = 5 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio740Keys

-- shared36 section SectionInventory678
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio890Keys
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1355Keys
-- shared36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio740Keys

/-! Distinctness and membership only. Each of the three separate section
theorems supplies its own dynamical conclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory678
open Maths.Counterexample CondensedFacetTransport
open Coverage
open CertificateOrbits (keyScore score_of_realizes)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def batch : List (Nat × Nat) :=
  Portfolio890Keys.keys ++
  (Portfolio1355Keys.keys ++
  (Portfolio740Keys.keys))

def additions : List (Nat × Nat) :=
  Portfolio890Keys.cohort ++
  (Portfolio1355Keys.cohort ++
  (Portfolio740Keys.cohort))

def keys : List (Nat × Nat) := SectionInventory674.keys ++ additions

theorem batch_distinct :
    batch.length = 45 ∧ batch.Nodup ∧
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
    additions.length = 4 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory674.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory674.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  simp only [additions,List.mem_append] at hk
  rcases hk with a | a | a
  · exact Portfolio890Keys.cohort_checked.2.2 k a
  · exact Portfolio1355Keys.cohort_checked.2.2 k a
  · exact Portfolio740Keys.cohort_checked.2.2 k a

theorem checked :
    keys.length = 678 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory674.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory674.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory674.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 678 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.SectionInventory678

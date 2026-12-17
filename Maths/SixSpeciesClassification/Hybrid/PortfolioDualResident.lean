import Maths.SixSpeciesClassification.Hybrid.DualPositive
import Maths.SixSpeciesClassification.Hybrid.WallOptional
import Maths.SixSpeciesClassification.Hybrid.Opt1702Positive
import Maths.SixSpeciesClassification.Hybrid.CAAllPositive
import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits
import Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident

-- shared35 section PortfolioDualResident
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.DualPositive
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
open Maths.Counterexample

noncomputable section

theorem signAt_eq : signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- Unsaturated mean growth on every physically occupied subfamily of
the eight specified masks, allowing arbitrary deletion of optional edges. -/
theorem not_saturated (pt : Point) {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → ∀ i ∈ S, 0 < ProfileAFormalFaces.formalFace B r S i)
    (support : ∀ S, 0 < w S → S ∈ group pt) :
    ¬ ∀ i, (∑ S, w S * ProfileAFormalFaces.formalRate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨i,hi⟩ := positive_mean pt diag fit principal hq eq w nn total physical support
  exact (mean i).not_gt hi

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident

-- shared35 section Opt1702Bridge
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.Opt1702Positive
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioOptResident
open Maths.Counterexample
noncomputable section

theorem signAt_eq : signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- The eight prescribed faces cannot carry a saturated probability law.
Only positive-weight faces need to be feasible. -/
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
  obtain ⟨i,hi⟩ := positive_mean pt diag fit principal hq eq w nn total physical support
  exact (mean i).not_gt hi

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioOptResident

-- shared35 section CA1832Bridge
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.CAAllPositive
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallOptional

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident
open Maths.Counterexample
noncomputable section

theorem signAt_eq : PortfolioNestedResident.signAt = CondensedFacetRules.pattern := rfl

theorem fits_eq : Fits = WallOptional.Fits := rfl

/-- The nine prescribed faces cannot carry a saturated probability law.
Only positive-weight faces need to be feasible. -/
theorem not_saturated {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (physical : ∀ S, 0 < w S → feasible B r S)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨i,hi⟩ := positive_mean diag fit principal hq eq w nn total physical support
  exact (mean i).not_gt hi

open Lean Elab Command in
run_cmd do
  for decl in #[``signAt_eq, ``fits_eq, ``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioCAResident

-- shared35 section Portfolio2021Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared35 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 2021. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio2021Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x765962904,0x365000100)

def rows : List OptionalPilot.Row :=
  [⟨(0x568c30402,0x500400002),0x701922904,0x301000100,![4,0,3,1,2,5],![1,3,4,2,0,5]⟩,
      ⟨(0x5e8c30402,0x580400002),0x741922904,0x341000100,![4,0,3,1,2,5],![1,3,4,2,0,5]⟩,
      ⟨(0x5a8c21c10,0x480421000),0x721922904,0x321000100,![0,3,4,1,2,5],![0,3,4,1,2,5]⟩,
      ⟨(0x5e8c21c10,0x4c0421000),0x761922904,0x361000100,![0,3,4,1,2,5],![0,3,4,1,2,5]⟩,
      ⟨(0x5a8c30450,0x500400440),0x705922904,0x305000100,![0,4,3,1,2,5],![0,3,4,2,1,5]⟩,
      ⟨(0x5e8c30450,0x540400440),0x745922904,0x345000100,![0,4,3,1,2,5],![0,3,4,2,1,5]⟩,
      ⟨(0x6a9928a08,0x2a9008000),0x725922904,0x325000100,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x6e9928a08,0x2e9008000),0x765922904,0x365000100,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x7a18a2410,0x580880010),0x761862104,0x361000100,![1,0,3,4,2,5],![1,0,4,2,3,5]⟩,
      ⟨(0x568c22402,0x500400002),0x701862904,0x301000100,![4,0,3,1,2,5],![1,3,4,2,0,5]⟩,
      ⟨(0x5e8c22402,0x580400002),0x741862904,0x341000100,![4,0,3,1,2,5],![1,3,4,2,0,5]⟩,
      ⟨(0x68c858402,0x810002),0x601962904,0x201000100,![4,0,1,5,2,3],![1,2,4,5,0,3]⟩,
      ⟨(0x64c898450,0x810440),0x605962904,0x205000100,![0,4,1,5,2,3],![0,2,4,5,1,3]⟩,
      ⟨(0x662518448,0x20008440),0x621962904,0x221000100,![0,4,1,2,5,3],![0,2,3,5,1,4]⟩,
      ⟨(0x5aa862208,0x480022008),0x661962104,0x261000100,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x4ea928202,0x480008002),0x641962904,0x241000100,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x66a928202,0x600008002),0x701962904,0x301000100,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x4e9928848,0x440008840),0x661962904,0x261000100,![0,4,1,2,3,5],![0,2,3,4,1,5]⟩,
      ⟨(0x6a9928848,0x600008840),0x721962904,0x321000100,![0,4,1,2,3,5],![0,2,3,4,1,5]⟩,
      ⟨(0x6e9928848,0x640008840),0x761962904,0x361000100,![0,4,1,2,3,5],![0,2,3,4,1,5]⟩,
      ⟨(0x34dc0a304,0xd800100),0x625962904,0x225000100,![0,1,2,5,4,3],![0,1,2,5,4,3]⟩,
      ⟨(0x4e9928248,0x440008240),0x645962904,0x245000100,![0,4,1,2,3,5],![0,2,3,4,1,5]⟩,
      ⟨(0x6a69a1104,0x2a6000004),0x665962104,0x265000100,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x665962904,0x265000100),0x665962904,0x265000100,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x725962904,0x325000100),0x725962904,0x325000100,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x765962904,0x365000100),0x765962904,0x365000100,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x5a8c21c10,0x480421000), (0x5e8c21c10,0x4c0421000), (0x6a9928a08,0x2a9008000),
      (0x6e9928a08,0x2e9008000), (0x6a9928848,0x600008840), (0x6e9928848,0x640008840),
      (0x725962904,0x325000100), (0x765962904,0x365000100)]

def extra : List Key :=
  [(0x568c30402,0x500400002), (0x5e8c30402,0x580400002), (0x5a8c30450,0x500400440),
      (0x5e8c30450,0x540400440), (0x7a18a2410,0x580880010), (0x568c22402,0x500400002),
      (0x5e8c22402,0x580400002), (0x68c858402,0x810002), (0x64c898450,0x810440),
      (0x662518448,0x20008440), (0x5aa862208,0x480022008), (0x4ea928202,0x480008002),
      (0x66a928202,0x600008002), (0x4e9928848,0x440008840), (0x34dc0a304,0xd800100),
      (0x4e9928248,0x440008240), (0x6a69a1104,0x2a6000004), (0x665962904,0x265000100)]

theorem aligned :
    host = representative 2021 ∧
    keys = [representative 267, representative 268, representative 270, representative 272,
      representative 1174, representative 1175, representative 1186, representative 1188,
      representative 1405, representative 1406, representative 1407, representative 1773,
      representative 1787, representative 1845, representative 1874, representative 1879,
      representative 1880, representative 1882, representative 1884, representative 1886,
      representative 1928, representative 2013, representative 2016, representative 2019,
      representative 2020, representative 2021] ∧
    cohort = [representative 270, representative 272, representative 1186, representative 1188,
      representative 1884, representative 1886, representative 2020, representative 2021] ∧
    extra = [representative 267, representative 268, representative 1174, representative 1175,
      representative 1405, representative 1406, representative 1407, representative 1773,
      representative 1787, representative 1845, representative 1874, representative 1879,
      representative 1880, representative 1882, representative 1928, representative 2013,
      representative 2016, representative 2019] := by decide +kernel

theorem checked : keys.length = 26 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 8 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 18 ∧ extra.Nodup ∧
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
    keys.length = 26 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio2021Keys

-- shared35 section Portfolio1441Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared35 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1441. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1441Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x6e5c70850,0x4c1c50000)

def rows : List OptionalPilot.Row :=
  [⟨(0x3a38b0410,0x282030010),0x2e5c10850,0xc1c10000,![2,0,3,1,4,5],![1,3,0,2,4,5]⟩,
      ⟨(0x7a38b0410,0x682030010),0x6e5c10850,0x4c1c10000,![2,0,3,1,4,5],![1,3,0,2,4,5]⟩,
      ⟨(0x1e9c21c10,0x141400c00),0x2e5c30850,0xc1c10000,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x5e9c21c10,0x541400c00),0x6e5c30850,0x4c1c10000,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
      ⟨(0x5a94b0802,0xa8020002),0x6a5070850,0x481050000,![3,0,2,1,5,4],![1,3,2,0,5,4]⟩,
      ⟨(0x56a470860,0x68020840),0x6a5470850,0x481450000,![0,3,2,1,5,4],![0,3,2,1,5,4]⟩,
      ⟨(0x3a3ca2410,0x182c80010),0x2e5c50850,0xc1c50000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x7a3ca2410,0x582c80010),0x6e5c50850,0x4c1c50000,![2,0,1,3,4,5],![1,2,0,3,4,5]⟩,
      ⟨(0x2e5c70850,0xc1c50000),0x2e5c70850,0xc1c50000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x4ecc51c20,0x64c40800),0x6a5c70850,0x481c50000,![0,2,1,3,5,4],![0,2,1,3,5,4]⟩,
      ⟨(0x6e5c70850,0x4c1c50000),0x6e5c70850,0x4c1c50000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x7a38b0410,0x682030010), (0x5e9c21c10,0x541400c00), (0x5a94b0802,0xa8020002),
      (0x56a470860,0x68020840), (0x7a3ca2410,0x582c80010), (0x4ecc51c20,0x64c40800),
      (0x6e5c70850,0x4c1c50000)]

def extra : List Key :=
  [(0x3a38b0410,0x282030010), (0x1e9c21c10,0x141400c00), (0x3a3ca2410,0x182c80010),
      (0x2e5c70850,0xc1c50000)]

theorem aligned :
    host = representative 1441 ∧
    keys = [representative 277, representative 278, representative 279, representative 281,
      representative 1419, representative 1420, representative 1437, representative 1438,
      representative 1439, representative 1440, representative 1441] ∧
    cohort = [representative 278, representative 281, representative 1419, representative 1420,
      representative 1438, representative 1440, representative 1441] ∧
    extra = [representative 277, representative 279, representative 1437, representative 1439] := by decide +kernel

theorem checked : keys.length = 11 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 7 ∧ cohort.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1441Keys

-- shared35 section Portfolio1909Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared35 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1909. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1909Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x7ab8e2208,0x3aa080008)

def rows : List OptionalPilot.Row :=
  [⟨(0x6cbd0a410,0x682500010),0x72b8e2208,0x32a080008,![0,1,2,5,3,4],![0,1,2,4,5,3]⟩,
      ⟨(0x3a3c62410,0x182c00010),0x5a98e2208,0x1a8080008,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x7a3c62410,0x582c00010),0x7a98e2208,0x3a8080008,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x7ab8e2208,0x3aa080008),0x7ab8e2208,0x3aa080008,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x6cb98a410,0x682180010),0x5ab8e2208,0x1aa080008,![0,1,2,5,3,4],![0,1,2,4,5,3]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x6cbd0a410,0x682500010), (0x7a3c62410,0x582c00010), (0x7ab8e2208,0x3aa080008)]

def extra : List Key :=
  [(0x3a3c62410,0x182c00010), (0x6cb98a410,0x682180010)]

theorem aligned :
    host = representative 1909 ∧
    keys = [representative 965, representative 1322, representative 1323, representative 1909,
      representative 1925] ∧
    cohort = [representative 965, representative 1323, representative 1909] ∧
    extra = [representative 1322, representative 1925] := by decide +kernel

theorem checked : keys.length = 5 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 3 ∧ cohort.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1909Keys

-- shared35 section Portfolio1702Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared35 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1702. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1702Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x7a7ca1404,0x126800004)

def rows : List OptionalPilot.Row :=
  [⟨(0x76b8b0210,0x229020200),0x7a7c21404,0x126800004,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x5ecc52120,0x544400100),0x727ca1404,0x126800004,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩,
      ⟨(0x723c62110,0x121800100),0x723ca1404,0x122800004,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x7a3ca1404,0x122800004),0x7a3ca1404,0x122800004,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x7a7ca1404,0x126800004),0x7a7ca1404,0x126800004,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x76b8b0210,0x229020200), (0x5ecc52120,0x544400100), (0x723c62110,0x121800100),
      (0x7a3ca1404,0x122800004), (0x7a7ca1404,0x126800004)]

def extra : List Key :=
  []

theorem aligned :
    host = representative 1702 ∧
    keys = [representative 677, representative 956, representative 1693, representative 1695,
      representative 1702] ∧
    cohort = [representative 677, representative 956, representative 1693, representative 1695,
      representative 1702] ∧
    extra = [] := by decide +kernel

theorem checked : keys.length = 5 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 5 ∧ cohort.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1702Keys

-- shared35 section Portfolio1832Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.WallInput
-- shared35 dependency Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1832. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1832Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x723d12164,0x23802000)

def rows : List OptionalPilot.Row :=
  [⟨(0x54a909c10,0x540100400),0x323c12160,0x23802000,![0,3,1,2,5,4],![0,2,3,1,5,4]⟩,
      ⟨(0x5a9158c20,0x29008800),0x723c12160,0x23802000,![0,3,2,1,4,5],![0,3,2,1,4,5]⟩,
      ⟨(0x5a8158c20,0x28008800),0x722c12160,0x22802000,![0,3,2,1,4,5],![0,3,2,1,4,5]⟩,
      ⟨(0x66650aa28,0x26100020),0x723912164,0x23802000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩,
      ⟨(0x68c911a30,0x4900800),0x722c12164,0x22802000,![0,3,1,4,2,5],![0,2,4,1,3,5]⟩,
      ⟨(0x56a909a10,0x540100000),0x723512160,0x23002000,![0,3,1,2,5,4],![0,2,3,1,5,4]⟩,
      ⟨(0x66650aa30,0x26100020),0x723c12164,0x23802000,![3,0,1,2,4,5],![1,2,3,0,4,5]⟩,
      ⟨(0x723d12164,0x23802000),0x723d12164,0x23802000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x1ec898244,0x1c4080000),0x323d12160,0x23802000,![0,1,5,2,3,4],![0,1,3,4,5,2]⟩,
      ⟨(0x3a4452628,0x384000008),0x323c12164,0x23802000,![3,0,1,5,2,4],![1,2,4,0,5,3]⟩,
      ⟨(0x5a990a620,0x580100000),0x723412164,0x23002000,![3,0,1,2,5,4],![1,2,3,0,5,4]⟩,
      ⟨(0x5a190a618,0x580100010),0x623912164,0x23802000,![3,0,1,2,5,4],![1,2,3,0,5,4]⟩,
      ⟨(0x2ecc2214c,0x2c8002000),0x623d12164,0x23802000,![0,1,2,5,3,4],![0,1,2,4,5,3]⟩,
      ⟨(0x3a4852630,0x384000000),0x623512164,0x23002000,![3,0,1,5,2,4],![1,2,4,0,5,3]⟩,
      ⟨(0x1ec89824c,0x1c4080000),0x323d12164,0x23802000,![0,1,5,2,3,4],![0,1,3,4,5,2]⟩,
      ⟨(0x5a990a628,0x580100000),0x723512164,0x23002000,![3,0,1,2,5,4],![1,2,3,0,5,4]⟩,
      ⟨(0x68c911620,0x4900000),0x722512160,0x22002000,![0,3,1,4,2,5],![0,2,4,1,3,5]⟩,
      ⟨(0x324891c08,0x304000000),0x622512160,0x22002000,![0,3,1,5,2,4],![0,2,4,1,5,3]⟩,
      ⟨(0x364891c08,0x344000000),0x623512160,0x23002000,![0,3,1,5,2,4],![0,2,4,1,5,3]⟩,
      ⟨(0x324852630,0x304000000),0x622512164,0x22002000,![3,0,1,5,2,4],![1,2,4,0,5,3]⟩,
      ⟨(0x64c912c18,0x4900000),0x722512164,0x22002000,![3,0,1,4,2,5],![1,2,4,0,3,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x66650aa28,0x26100020), (0x723d12164,0x23802000), (0x5a190a618,0x580100010),
      (0x2ecc2214c,0x2c8002000)]

def extra : List Key :=
  [(0x54a909c10,0x540100400), (0x5a9158c20,0x29008800), (0x5a8158c20,0x28008800),
      (0x68c911a30,0x4900800), (0x56a909a10,0x540100000), (0x66650aa30,0x26100020),
      (0x1ec898244,0x1c4080000), (0x3a4452628,0x384000008), (0x5a990a620,0x580100000),
      (0x3a4852630,0x384000000), (0x1ec89824c,0x1c4080000), (0x5a990a628,0x580100000),
      (0x68c911620,0x4900000), (0x324891c08,0x304000000), (0x364891c08,0x344000000),
      (0x324852630,0x304000000), (0x64c912c18,0x4900000)]

theorem aligned :
    host = representative 1832 ∧
    keys = [representative 941, representative 1147, representative 1421, representative 1654,
      representative 1734, representative 1820, representative 1821, representative 1832,
      representative 1846, representative 1852, representative 1920, representative 1938,
      representative 1939, representative 1958, representative 2032, representative 2033,
      representative 2150, representative 2164, representative 2165, representative 2174,
      representative 2177] ∧
    cohort = [representative 1654, representative 1832, representative 1938, representative 1939] ∧
    extra = [representative 941, representative 1147, representative 1421, representative 1734,
      representative 1820, representative 1821, representative 1846, representative 1852,
      representative 1920, representative 1958, representative 2032, representative 2033,
      representative 2150, representative 2164, representative 2165, representative 2174,
      representative 2177] := by decide +kernel

theorem checked : keys.length = 21 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 4 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 17 ∧ extra.Nodup ∧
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
    keys.length = 21 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1832Keys

-- shared35 section SectionInventory674
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio2021Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1441Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1909Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1702Keys
-- shared35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1832Keys

/-! Distinctness and membership only. Each of the five separate section
theorems supplies its own dynamical conclusion. -/
namespace Maths.SixSpeciesClassification.Hybrid.SectionInventory674
open Maths.Counterexample CondensedFacetTransport
open Coverage
open CertificateOrbits (keyScore score_of_realizes)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def batch : List (Nat × Nat) :=
  Portfolio2021Keys.keys ++
  (Portfolio1441Keys.keys ++
  (Portfolio1909Keys.keys ++
  (Portfolio1702Keys.keys ++
  (Portfolio1832Keys.keys))))

def additions : List (Nat × Nat) :=
  Portfolio2021Keys.cohort ++
  (Portfolio1441Keys.cohort ++
  (Portfolio1909Keys.cohort ++
  (Portfolio1702Keys.cohort ++
  (Portfolio1832Keys.cohort))))

def keys : List (Nat × Nat) := SectionInventory647.keys ++ additions

theorem batch_distinct :
    batch.length = 68 ∧ batch.Nodup ∧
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
    additions.length = 27 ∧ additions.Nodup ∧
    ∀ k ∈ additions, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory647.keys := by
  have apart : ∀ k ∈ additions, k ∉ SectionInventory647.keys := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k hk
  refine ⟨?_,apart k hk⟩
  simp only [additions,List.mem_append] at hk
  rcases hk with a | a | a | a | a
  · exact Portfolio2021Keys.cohort_checked.2.2 k a
  · exact Portfolio1441Keys.cohort_checked.2.2 k a
  · exact Portfolio1909Keys.cohort_checked.2.2 k a
  · exact Portfolio1702Keys.cohort_checked.2.2 k a
  · exact Portfolio1832Keys.cohort_checked.2.2 k a

theorem checked :
    keys.length = 674 ∧ keys.Nodup ∧ ∀ k ∈ keys, k ∈ CertificateOrbits.keys := by
  unfold keys
  refine ⟨?_,List.nodup_append.mpr ⟨SectionInventory647.checked.2.1,fresh.2.1,?_⟩,?_⟩
  · rw [List.length_append,SectionInventory647.checked.1,fresh.1]
  · intro a ha b hb eq
    subst a
    exact (fresh.2.2 b hb).2 ha
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact SectionInventory647.checked.2.2 k h
    · exact (fresh.2.2 k h).1

theorem distinct_orbits :
    keys.length = 674 ∧ keys.Nodup ∧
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

end Maths.SixSpeciesClassification.Hybrid.SectionInventory674

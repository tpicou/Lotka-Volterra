import Maths.SixSpeciesClassification.Hybrid.EightRows
import Maths.SixSpeciesClassification.Hybrid.Outer66
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Nine assignments from the original six-template list and two identity
subpatterns from the additional 557. The three complete wall inputs remain
explicit hypotheses until their graph and arithmetic checks are available. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.EightEleven
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key PermanentKey representative)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def templates : List Key :=
  [(0x5eec10820,0xa6c00020), (0x5eac30420,0x4c2430000), (0x766c10420,0x64800400)]

def rows : List (Key × OptionalPilot.Row) :=
  [ ((0x5eec10820,0xa6c00020),⟨(0x6ec410820,0x68010800),0x5ec410820,0xa4400020,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩),
    ((0x5eac30420,0x4c2430000),⟨(0x4ecc10820,0x444400800),0x56ac20420,0x442420000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩),
    ((0x5eec10820,0xa6c00020),⟨(0x5ecc10820,0x64c00800),0x5ecc10820,0xa4c00020,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩),
    ((0x5eac30420,0x4c2430000),⟨(0x5ecc10820,0x544400800),0x5eac20420,0x4c2420000,![0,2,1,3,4,5],![0,2,1,3,4,5]⟩),
    ((0x5eec10820,0xa6c00020),⟨(0x76e420420,0x12c000420),0x5ee410820,0xa6400020,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩),
    ((0x5eec10820,0xa6c00020),⟨(0x5eec10820,0xa6c00020),0x5eec10820,0xa6c00020,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x766c10420,0x64800400),⟨(0x766c10420,0x64800400),0x766c10420,0x64800400,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5eac30420,0x4c2430000),⟨(0x56ac30420,0x62c20000),0x56ac30420,0x442430000,![1,0,3,2,5,4],![1,0,3,2,5,4]⟩),
    ((0x5eac30420,0x4c2430000),⟨(0x5eac30420,0x4c2430000),0x5eac30420,0x4c2430000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5eec10820,0xa6c00020),⟨(0x5cec10820,0x86c00020),0x5cec10820,0x86c00020,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩),
    ((0x5eac30420,0x4c2430000),⟨(0x1eac30420,0xc2430000),0x1eac30420,0xc2430000,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩) ]

def keys : List Key := rows.map fun p => p.2.key

def outside : List Key := keys.take 9

def extra : List Key := [(0x5cec10820,0x86c00020), (0x1eac30420,0xc2430000)]

theorem templates_aligned :
    templates = [representative 43, representative 72, representative 67] ∧
    templates = [PortfolioEightResident.key .p43, PortfolioEightResident.key .p72,
      PortfolioEightResident.key .p67] := by decide +kernel

theorem aligned :
    keys = outside ++ extra ∧
    outside = [representative 20, representative 24, representative 25, representative 26,
      representative 41, representative 43, representative 67, representative 70, representative 72] ∧
    extra = [representative 39, representative 69] ∧ extra.length = 2 ∧ extra.Nodup := by
  decide +kernel

theorem outside_exact :
    outside = ((Outer66.rowsA.filter fun p => decide (p.1 ∈ templates)).map fun p => p.2.key) := by
  decide +kernel

theorem checked : keys.length = 11 ∧ keys.Nodup := by decide +kernel

theorem assignments : rows.all (WallOptional.check templates) = true := by decide +kernel

theorem cycles : ∀ k ∈ templates, GraphDecision.cycleAccepts (signed k.1 k.2) = true := by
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

theorem inputs (supplied : ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt)) :
    ∀ k ∈ templates, WallInput.Required k := by
  intro k hk
  rw [templates_aligned.2] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact supplied .p43
  · exact supplied .p72
  · exact supplied .p67

theorem resolved_of_required
    (supplied : ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt)) :
    Extra.Resolves keys :=
  Outer66.of_rows assignments cycles (inputs supplied)

theorem permanent_of_required
    (supplied : ∀ pt : PortfolioEightResident.Point, WallInput.Required (PortfolioEightResident.key pt))
    (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved_of_required supplied k hk _ h)

open Lean Elab Command in
run_cmd do
  for decl in #[``templates_aligned, ``aligned, ``outside_exact, ``checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``inputs, ``resolved_of_required, ``permanent_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.EightEleven

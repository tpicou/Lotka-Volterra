import Maths.SixSpeciesClassification.Hybrid.PortfolioDirectKeys

/-! The two remaining entries of the 680-key list. The last implication
still needs the wall requirement at 1745 and the individual applications
on the 678-key list. No such assumptions enter the set equality. -/
namespace Maths.SixSpeciesClassification.Hybrid.CohortRemainder678
open Maths.Counterexample Coverage
open CondensedFacetTransport (Realizes signed)
open Coverage.Points (Key)
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x1eacb0524,0x140400500)

def rows : List OptionalPilot.Row :=
  [⟨(0x366c18c28,0x240018400),0x1eac30524,0x140400500,![0,3,1,2,4,5],![0,2,3,1,4,5]⟩,
   ⟨host,host.1,host.2,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

theorem pair :
    keys = [(0x366c18c28,0x240018400),(0x1eacb0524,0x140400500)] ∧
    keys.length = 2 ∧ keys.Nodup ∧
    ∀ k ∈ keys, k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory678.keys := by
  decide +kernel

theorem inventory :
    (SectionInventory678.keys ++ keys).toFinset = CertificateOrbits.keys.toFinset := by
  obtain ⟨len,nd,subset⟩ := SectionInventory678.checked
  obtain ⟨_,two,distinct,apart⟩ := pair
  have no : (SectionInventory678.keys ++ keys).Nodup := by
    refine List.nodup_append.mpr ⟨nd,distinct,?_⟩
    intro x hx y hy eq
    subst x
    exact (apart y hy).2 hx
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp (List.mem_toFinset.mp hk) with a | b
    · exact subset k a
    · exact (apart k b).1
  · simpa only [List.toFinset_card_of_nodup no, List.toFinset_card_of_nodup CertificateOrbits.orbit_count.2.1,
        List.length_append, len, two, CertificateOrbits.orbit_count.1] using (show 680 ≤ 678 + 2 by decide +kernel)

theorem remainder (k : Key) :
    (k ∈ CertificateOrbits.keys ∧ k ∉ SectionInventory678.keys) ↔
    k = (0x366c18c28,0x240018400) ∨ k = (0x1eacb0524,0x140400500) := by
  have mem : k ∈ keys ↔ k = (0x366c18c28,0x240018400) ∨ k = (0x1eacb0524,0x140400500) := by
    rw [pair.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
  rw [← mem]
  refine ⟨fun h => ?_,pair.2.2.2 k⟩
  have a := List.mem_toFinset.mpr h.1
  rw [← inventory] at a
  exact (List.mem_append.mp (List.mem_toFinset.mp a)).resolve_left h.2

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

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

theorem all_of_inventory_and_host (earlier : Extra.Resolves SectionInventory678.keys)
    (wall : WallInput.Required host) : Extra.Resolves CertificateOrbits.keys := by
  intro k hk
  by_cases h : k ∈ SectionInventory678.keys
  · exact earlier k h
  have mem := List.mem_toFinset.mpr hk
  rw [← inventory] at mem
  exact resolved_of_required wall k ((List.mem_append.mp (List.mem_toFinset.mp mem)).resolve_left h)

open Lean Elab Command in
run_cmd do
  for decl in #[``pair, ``inventory, ``remainder, ``assignments, ``cycles, ``resolved_of_required, ``all_of_inventory_and_host] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.CohortRemainder678

import Maths.SixSpeciesClassification.Hybrid.OuterAssignments
import Maths.SixSpeciesClassification.Hybrid.WallInput

/-! Transport the actual real exclusion hypotheses by relabeling.
Each hypothesis applies to every compatible off-diagonal deletion. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Outer66
open Maths.Counterexample
open Points (Key PermanentKey)
open Extra (Resolves)
open CondensedFacetTransport (signed)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Fourteen optional templates. The real exclusions are explicit premises. -/
def Required : Prop := ∀ k ∈ panel, WallInput.Required k

theorem of_assignment {k : Key} {w : OptionalPilot.Row}
    (ok : WeakInventory.checked k.1 k.2 w = true)
    (cycle : GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (input : WallInput.Required k) : PermanentKey w.key := by
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,aligned⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := k) sub cycle input
  intro i j
  rw [aligned i j]
  exact signs (w.back i) (w.back j)

theorem of_rows {templates : List Key} {rows : List (Key × OptionalPilot.Row)}
    (ok : rows.all (WallOptional.check templates) = true)
    (cycle : ∀ k ∈ templates, GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (input : ∀ k ∈ templates, WallInput.Required k) :
    Resolves (rows.map fun p => p.2.key) := by
  intro key hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  obtain ⟨mem,checked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have inside : p.1 ∈ templates := List.contains_iff_mem.mp mem
  exact of_assignment (k := p.1) checked (cycle p.1 inside) (input p.1 inside)

theorem resolvesA (input : ∀ k ∈ panelA, WallInput.Required k) :
    Resolves keysA :=
  of_rows alignedA (fun k hk => cycles k (List.mem_append.mpr (Or.inl hk))) input

theorem resolvesB (input : ∀ k ∈ panelB, WallInput.Required k) :
    Resolves keysB :=
  of_rows alignedB (fun k hk => cycles k (List.mem_append.mpr (Or.inr hk))) input

theorem resolved (input : Required) : Resolves keys :=
  Extra.join
    (resolvesA (fun k hk => input k (List.mem_append.mpr (Or.inl hk))))
    (resolvesB (fun k hk => input k (List.mem_append.mpr (Or.inr hk))))

theorem partition_iff :
    Resolves Portfolio2028.remaining ↔ Resolves keys ∧ Resolves remaining := by
  obtain ⟨_,_,_,_,_,toOriginal,fromOriginal⟩ := checked_partition
  constructor
  · intro h
    exact ⟨fun k hk => h k (toOriginal k (List.mem_append.mpr (Or.inl hk))),
      fun k hk => h k (toOriginal k (List.mem_append.mpr (Or.inr hk)))⟩
  · rintro ⟨h,g⟩ k hk
    exact Extra.join h g k (fromOriginal k hk)

theorem remaining_iff (input : Required) :
    Resolves Portfolio2028.remaining ↔ Resolves remaining :=
  partition_iff.trans ⟨And.right,fun h => ⟨resolved input,h⟩⟩

theorem outside_iff_remaining (p : Portfolio2028.TemplatePermanent) (input : Required) :
    (∀ k ∈ Extra.outsideAfterForest, PermanentKey k) ↔
      Resolves Extra.determinantRows ∧ Resolves Extra.adaptiveRows ∧ Resolves remaining := by
  rw [Portfolio2028.outside_iff_remaining p, remaining_iff input]

open Lean Elab Command in
run_cmd do
  for decl in #[``Required,``of_assignment,``of_rows,``resolvesA,``resolvesB,
      ``resolved,``partition_iff,``remaining_iff,``outside_iff_remaining] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Outer66

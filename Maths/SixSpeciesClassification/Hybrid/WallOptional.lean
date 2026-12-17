import Maths.SixSpeciesClassification.Hybrid.WallCriterion
import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge

/-! Only signs on retained off-diagonal entries are fixed. This proves
the reduction to one exclusion per template without using the desired
edge-deletion corollary of the classification. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallOptional
open Maths.Counterexample
open CondensedFacetRules (pattern)
open CondensedFacetTransport (Realizes signed)
open Coverage.Points (Key PermanentKey)
open OptionalPilot (Row)
noncomputable section

/-- A template may have zero coefficients independently at its optional
entries. A strictly negative diagonal is a separate requirement. -/
def Fits (k : Key) (B : Interaction) : Prop :=
  ∀ i j, B i j = 0 ∨ ProfileACanonical.RealizesSign (pattern k.1 k.2 i j) (B i j)

/-- This real-arithmetic obligation is left for the refutation checker.
The positive principal minors are available on the admissible hosts. -/
def Excludes (k : Key) : Prop :=
  ∀ (B : Interaction) (r : State), (∀ i, B i i < 0) → Fits k B →
    PrincipalGrowth.PrincipalPositive 6 (-B) →
    (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
    ¬ WallCriterion.Witness B r

theorem of_subpattern {k : Key} {a n : Nat} (sub : Optional.Subpattern a n k.1 k.2)
    (cycles : GraphDecision.cycleAccepts (signed k.1 k.2) = true) (exclude : Excludes k)
    (B : Interaction) (signs : Realizes a n B) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  intro C same r eq
  have realC : Realizes a n C := by
    intro i j
    have h := same i j
    refine ⟨?_,fun p => h.2.mpr ((signs i j).2.1 p),fun p => h.1.mpr ((signs i j).2.2 p)⟩
    intro zero
    rw [(signs i j).1 zero] at h
    exact le_antisymm (le_of_not_gt (mt h.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt h.1.mp (lt_irrefl _)))
  have diag : ∀ i, C i i < 0 := CondensedFacetTransport.diagonal realC
  have adm : RelayChain.Obstructions.Admissible (graph C diag) :=
    CondensedFacetTransport.admissible realC (Optional.cycle_of_template sub cycles)
  have fit : Fits k C := by
    intro i j
    rcases sub i j with zero | kept
    · exact Or.inl ((realC i j).1 zero)
    · exact Or.inr (kept ▸ realC i j)
  exact WallCriterion.permanent_of_no_witness diag adm r eq
    (exclude C r diag fit (principal_of_admissible diag adm) eq)

/-- The checked directions of the permutation matter for a non-involution. -/
theorem of_assignment {k : Key} {w : Row}
    (ok : WeakInventory.checked k.1 k.2 w = true)
    (cycles : GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (exclude : Excludes k) : PermanentKey w.key := by
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,aligned⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply of_subpattern sub cycles exclude
  intro i j
  rw [aligned i j]
  exact signs (w.back i) (w.back j)

def check (panel : List Key) (p : Key × Row) : Bool :=
  panel.contains p.1 && WeakInventory.checked p.1.1 p.1.2 p.2

theorem of_rows {panel : List Key} {rows : List (Key × Row)}
    (rowOK : rows.all (check panel) = true)
    (cycles : ∀ k ∈ panel, GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (exclude : ∀ k ∈ panel, Excludes k) :
    Coverage.Extra.Resolves (rows.map (fun p => p.2.key)) := by
  intro key hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  obtain ⟨mem,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rowOK p hp)
  have inside : p.1 ∈ panel := List.contains_iff_mem.mp mem
  exact of_assignment ok (cycles p.1 inside) (exclude p.1 inside)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Excludes, ``of_subpattern, ``of_assignment, ``of_rows] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallOptional

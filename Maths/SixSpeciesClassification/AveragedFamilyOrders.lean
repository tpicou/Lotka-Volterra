import Maths.SixSpeciesClassification.FamilyFaceOrders

/-! Pairwise comparisons of all formal populations and per-capita rates.
Subtracting two growth rows cancels their common intrinsic term. -/
namespace Maths.SixSpeciesClassification.AveragedFamilyOrders
open BulkAveraged4e (Parameters Positive matrix intrinsic)
open Averaged4eRealization (variant)
open Averaged4eGeometry Averaged4eInterpretation ProfileAUVWMixtures ProfileAUVWClauses
open ProfileAUVWInterpretation (Witness)
noncomputable section

def enabled (o : Fin 8) (i : Fin 6) : Bool :=
  if i = 0 then o.val.testBit 0 else if i = 1 then o.val.testBit 1
  else if i = 5 then o.val.testBit 2 else false

theorem row_binding : ∀ o i j, variant (if enabled o i then 7 else 0) i j = variant o i j := by decide

export FamilyFaceOrders (Endpt presentAt amount physicalPop pop_eq growth_eq valueAt row_zero gtCode)

abbrev truth (o : Fin 8) (p : Parameters) := FamilyFaceOrders.truth (enabled o) p
abbrev truth_old (o : Fin 8) (p : Parameters) := FamilyFaceOrders.truth_old (enabled o) p
abbrev truth_bottom (o : Fin 8) (p : Parameters) := FamilyFaceOrders.truth_bottom (enabled o) p
abbrev truth_switch (o : Fin 8) (p : Parameters) := FamilyFaceOrders.truth_switch (enabled o) p
abbrev truth_gt (o : Fin 8) (p : Parameters) := FamilyFaceOrders.truth_gt (enabled o) p

def termCode (i : Fin 6) (s t : Mask) (on rev : Bool) (k : Fin 7) : Nat :=
  FamilyFaceOrders.termCode (variant (if on then 7 else 0)) i s t rev k

abbrev Signed (o : Fin 8) (p : Parameters) :=
  ∀ i j, ProfileACanonical.RealizesSign (variant o i j) (matrix p i j)

theorem term_spec (o : Fin 8) (p : Parameters) (hp : Positive p) (signs : Signed o p)
    (w : Witness) (i : Fin 6) (s t : Mask) (rev : Bool) (k : Fin 7) :
    truth o p w (termCode i s t (enabled o i) rev k) ↔
      if rev then valueAt p s t i k < 0 else 0 < valueAt p s t i k := by
  have same (j : Fin 6) := row_binding o i j
  have eq : termCode i s t (enabled o i) rev k = FamilyFaceOrders.termCode (variant o) i s t rev k := by
    simp only [termCode,FamilyFaceOrders.termCode,same]
  rw [eq]
  exact FamilyFaceOrders.term_spec _ ((by decide : ∀ o i j, variant o i j = 0 ∨
    variant o i j = 1 ∨ variant o i j = 2) o) _ p hp signs w i s t rev k

end

end Maths.SixSpeciesClassification.AveragedFamilyOrders

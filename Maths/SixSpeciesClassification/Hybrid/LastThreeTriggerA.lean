import Maths.SixSpeciesClassification.Hybrid.LastThreeLoss
import Maths.SixSpeciesClassification.Hybrid.LastThreeSigns

/-! The actual masks, signs and witnesses used in the first guarded test. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
open Maths.Counterexample
open WallDriven (Label f)
open ProfileAUVWMixtures (Mask resident)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}

def insideA (S : Mask) : Bool :=
  (resident S 1 && !resident S 4 && !resident S 5) ||
  (resident S 4 && !resident S 0 && !resident S 5)

def comparisons : List Mask := [2,6,10,14]

def witnesses : List Mask := List.finRange 32 |>.map fun i => ⟨i.val,by omega⟩

def lossesA := candidates insideA [0,4,5]

theorem counts_a : comparisons.length = 4 ∧ witnesses.length = 32 ∧ lossesA.length = 60 := by
  decide +kernel

theorem inside_a_iff (hp : Placed p) (S : Mask) :
    insideA S = true ↔ WithinA p (face p S) := by
  simp [insideA,WithinA,mem_face hp,and_assoc]

theorem rate_nonneg (hp : Placed p) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (h : Binds B r w v) (S : Mask) (i : Species)
    (ok : resident S i = false → ¬ v (sign p S i false)) :
    0 ≤ f p B r (face p S) i := by
  by_cases a : p i ∈ face p S
  · exact (WallDriven.resident principal _ i a).ge
  exact le_of_not_gt fun neg => ok ((miss hp S i).mp a) ((h.neg _ _ a).mpr neg)

theorem trigger_a (hp : Placed p) (row : Rows p B) (diag : ∀ i, B i i < 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (h : Binds B r w v) {W U S : Mask}
    (hw : W = 17 ∨ W = 25) (hu : U ∈ comparisons) (hs : S ∈ witnesses)
    (ok : Guard p v W) (phys : v (physical p U)) (fall : ¬ v (sign p U 4 true))
    (low : ¬ v (sign p 0 5 true)) (hit : v (chosen p S)) (rise : v (sign p S 5 true))
    (weak : ∀ i ∈ ([0,4] : List Species), resident S i = false → ¬ v (sign p S i false)) :
    ∃ z ∈ lossesA, Loss p v z := by
  have comp : ∀ u ∈ comparisons,
      resident u 1 = true ∧ resident u 4 = false ∧ resident u 5 = false := by decide +kernel
  have no5 : ∀ s ∈ witnesses, resident s 5 = false := by decide +kernel
  have u4 := (miss hp U 4).mpr (comp U hu).2.1
  obtain ⟨T,mass,out,bad⟩ := dual_loss row diag principal law ((guard_iff hp h hw).mp ok)
    ((intrinsic_iff hp row h).mp low) (face p U) ((h.physical _).mp phys)
    ((mem_face hp U 1).mpr (comp U hu).1) u4 ((miss hp U 5).mpr (comp U hu).2.2)
    (le_of_not_gt fun pos => fall ((h.pos _ _ u4).mpr pos)) (face p S) ((h.chosen _).mp hit)
    (rate_nonneg hp principal h S 0 (weak 0 (by decide)))
    (rate_nonneg hp principal h S 4 (weak 4 (by decide)))
    ((h.pos _ _ ((miss hp S 5).mpr (no5 S hs))).mp rise)
  obtain ⟨t,rfl⟩ := onto hp T
  have no : insideA t = false := Bool.eq_false_iff.mpr fun ht => out ((inside_a_iff hp t).mp ht)
  rcases bad with h0 | h4 | h5
  · exact loss_of_negative hp h no (axes := [0,4,5]) (i := 0) (by decide) mass h0
  · exact loss_of_negative hp h no (axes := [0,4,5]) (i := 4) (by decide) mass h4
  · exact loss_of_negative hp h no (axes := [0,4,5]) (i := 5) (by decide) mass h5

open Lean Elab Command in
run_cmd do
  for decl in #[``counts_a,``inside_a_iff,``rate_nonneg,``trigger_a] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks

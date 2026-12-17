import Maths.SixSpeciesClassification.Hybrid.LastThreeRefute682
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! The ten input blocks preceding the guarded rules at point 682.
The equality with the numbered A+B suffix and the variable bound below
are checked on the input of the kernel proof of the empty clause. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace682
open TraceBlocks (Clauses All join)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def early : Clauses := raw.take 14621
def weak : Clauses := early.take 4829
def cramer : Clauses := (early.drop 4829).take 337
def walls : Clauses := (early.drop 5166).take 236
def columns : Clauses := (early.drop 5402).take 703
def incidence : Clauses := (early.drop 6105).take 4712
def gains : Clauses := (early.drop 10817).take 895
def ordered : Clauses := (early.drop 11712).take 634
def connected : Clauses := (early.drop 12346).take 1750
def saturation : Clauses := (early.drop 14096).take 395
def dynamic : Clauses := early.drop 14491

theorem sizes : raw.length = 14800 ∧ early.length = 14621 ∧
    weak.length = 4829 ∧ cramer.length = 337 ∧
    walls.length = 236 ∧ columns.length = 703 ∧
    incidence.length = 4712 ∧ gains.length = 895 ∧
    ordered.length = 634 ∧ connected.length = 1750 ∧
    saturation.length = 395 ∧ dynamic.length = 130 := by
  have total : raw.length = 14800 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,dynamic,early,total]

theorem suffix_eq : raw = early ++ Numeric.retained682 := by
  have tail_eq : raw.drop 14621 = Numeric.retained682 := by decide +kernel
  rw [← tail_eq]
  exact (List.take_append_drop 14621 raw).symm

theorem bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < 574456 :=
  Core.bounded_of_all (by decide +kernel)

theorem assemble {v : Nat → Prop}
    (h0 : All v weak)
    (h1 : All v cramer)
    (h2 : All v walls)
    (h3 : All v columns)
    (h4 : All v incidence)
    (h5 : All v gains)
    (h6 : All v ordered)
    (h7 : All v connected)
    (h8 : All v saturation)
    (h9 : All v dynamic) : All v early := by
  refine join 4829 h0 ?_
  refine join 337 h1 ?_
  rw [List.drop_drop]
  refine join 236 h2 ?_
  rw [List.drop_drop]
  refine join 703 h3 ?_
  rw [List.drop_drop]
  refine join 4712 h4 ?_
  rw [List.drop_drop]
  refine join 895 h5 ?_
  rw [List.drop_drop]
  refine join 634 h6 ?_
  rw [List.drop_drop]
  refine join 1750 h7 ?_
  rw [List.drop_drop]
  refine join 395 h8 ?_
  rw [List.drop_drop]
  exact h9

theorem required (models : Core.Models (0x6a3918810,0x480900010) early) :
    WallInput.Required (0x6a3918810,0x480900010) :=
  Core.excludes Numeric.three_retained.2.2 impossible suffix_eq bounded models

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``suffix_eq,``bounded,``assemble,``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace682

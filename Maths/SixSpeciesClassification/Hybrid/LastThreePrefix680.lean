import Maths.SixSpeciesClassification.Hybrid.LastThreeRefute680
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! The ten input blocks preceding the guarded rules at point 680.
The equality with the numbered A+B suffix and the variable bound below
are checked on the input of the kernel proof of the empty clause. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace680
open TraceBlocks (Clauses All join)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def early : Clauses := raw.take 12658
def weak : Clauses := early.take 5292
def cramer : Clauses := (early.drop 5292).take 328
def walls : Clauses := (early.drop 5620).take 404
def columns : Clauses := (early.drop 6024).take 457
def incidence : Clauses := (early.drop 6481).take 3472
def gains : Clauses := (early.drop 9953).take 903
def ordered : Clauses := (early.drop 10856).take 443
def connected : Clauses := (early.drop 11299).take 664
def saturation : Clauses := (early.drop 11963).take 323
def dynamic : Clauses := early.drop 12286

theorem sizes : raw.length = 12766 ∧ early.length = 12658 ∧
    weak.length = 5292 ∧ cramer.length = 328 ∧
    walls.length = 404 ∧ columns.length = 457 ∧
    incidence.length = 3472 ∧ gains.length = 903 ∧
    ordered.length = 443 ∧ connected.length = 664 ∧
    saturation.length = 323 ∧ dynamic.length = 372 := by
  have total : raw.length = 12766 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,dynamic,early,total]

theorem suffix_eq : raw = early ++ Numeric.retained680 := by
  have tail_eq : raw.drop 12658 = Numeric.retained680 := by decide +kernel
  rw [← tail_eq]
  exact (List.take_append_drop 12658 raw).symm

theorem bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < 575801 :=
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
  refine join 5292 h0 ?_
  refine join 328 h1 ?_
  rw [List.drop_drop]
  refine join 404 h2 ?_
  rw [List.drop_drop]
  refine join 457 h3 ?_
  rw [List.drop_drop]
  refine join 3472 h4 ?_
  rw [List.drop_drop]
  refine join 903 h5 ?_
  rw [List.drop_drop]
  refine join 443 h6 ?_
  rw [List.drop_drop]
  refine join 664 h7 ?_
  rw [List.drop_drop]
  refine join 323 h8 ?_
  rw [List.drop_drop]
  exact h9

theorem required (models : Core.Models (0x4e91a8810,0x21100800) early) :
    WallInput.Required (0x4e91a8810,0x21100800) :=
  Core.excludes Numeric.three_retained.2.1 impossible suffix_eq bounded models

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``suffix_eq,``bounded,``assemble,``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace680

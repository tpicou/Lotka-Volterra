import Maths.SixSpeciesClassification.Hybrid.LastThreeRefute212
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! The ten input blocks preceding the guarded rules at point 212.
The equality with the numbered A+B suffix and the variable bound below
are checked on the input of the kernel proof of the empty clause. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace212
open TraceBlocks (Clauses All join)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def early : Clauses := raw.take 9908
def weak : Clauses := early.take 2990
def cramer : Clauses := (early.drop 2990).take 247
def walls : Clauses := (early.drop 3237).take 53
def columns : Clauses := (early.drop 3290).take 528
def incidence : Clauses := (early.drop 3818).take 3257
def gains : Clauses := (early.drop 7075).take 675
def ordered : Clauses := (early.drop 7750).take 659
def connected : Clauses := (early.drop 8409).take 799
def saturation : Clauses := (early.drop 9208).take 387
def dynamic : Clauses := early.drop 9595

theorem sizes : raw.length = 10060 ∧ early.length = 9908 ∧
    weak.length = 2990 ∧ cramer.length = 247 ∧
    walls.length = 53 ∧ columns.length = 528 ∧
    incidence.length = 3257 ∧ gains.length = 675 ∧
    ordered.length = 659 ∧ connected.length = 799 ∧
    saturation.length = 387 ∧ dynamic.length = 313 := by
  have total : raw.length = 10060 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,dynamic,early,total]

theorem suffix_eq : raw = early ++ Numeric.retained212 := by
  have tail_eq : raw.drop 9908 = Numeric.retained212 := by decide +kernel
  rw [← tail_eq]
  exact (List.take_append_drop 9908 raw).symm

theorem bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < 560496 :=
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
  refine join 2990 h0 ?_
  refine join 247 h1 ?_
  rw [List.drop_drop]
  refine join 53 h2 ?_
  rw [List.drop_drop]
  refine join 528 h3 ?_
  rw [List.drop_drop]
  refine join 3257 h4 ?_
  rw [List.drop_drop]
  refine join 675 h5 ?_
  rw [List.drop_drop]
  refine join 659 h6 ?_
  rw [List.drop_drop]
  refine join 799 h7 ?_
  rw [List.drop_drop]
  refine join 387 h8 ?_
  rw [List.drop_drop]
  exact h9

theorem required (models : Core.Models (0x5aac21810,0x480421000) early) :
    WallInput.Required (0x5aac21810,0x480421000) :=
  Core.excludes Numeric.three_retained.1 impossible suffix_eq bounded models

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``suffix_eq,``bounded,``assemble,``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace212

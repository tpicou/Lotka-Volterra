import Maths.SixSpeciesClassification.Hybrid.EightRefute72
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightTrace72
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 5470
def cramer : Clauses := (raw.drop 5470).take 369
def walls : Clauses := (raw.drop 5839).take 605
def columns : Clauses := (raw.drop 6444).take 1077
def incidence : Clauses := (raw.drop 7521).take 6292
def gains : Clauses := (raw.drop 13813).take 1183
def ordered : Clauses := (raw.drop 14996).take 451
def connected : Clauses := (raw.drop 15447).take 1299
def saturation : Clauses := (raw.drop 16746).take 151
def portfolios : Clauses := raw.drop 16897
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 16901 ∧
    weak.length = 5470 ∧
    cramer.length = 369 ∧
    walls.length = 605 ∧
    columns.length = 1077 ∧
    incidence.length = 6292 ∧
    gains.length = 1183 ∧
    ordered.length = 451 ∧
    connected.length = 1299 ∧
    saturation.length = 151 ∧
    portfolios.length = 4 := by
  have total : raw.length = 16901 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,portfolios,total]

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
    (h9 : All v portfolios) : All v raw := by
  refine join 5470 h0 ?_
  refine join 369 h1 ?_
  rw [List.drop_drop]
  refine join 605 h2 ?_
  rw [List.drop_drop]
  refine join 1077 h3 ?_
  rw [List.drop_drop]
  refine join 6292 h4 ?_
  rw [List.drop_drop]
  refine join 1183 h5 ?_
  rw [List.drop_drop]
  refine join 451 h6 ?_
  rw [List.drop_drop]
  refine join 1299 h7 ?_
  rw [List.drop_drop]
  refine join 151 h8 ?_
  rw [List.drop_drop]
  exact h9

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``assemble] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.EightTrace72

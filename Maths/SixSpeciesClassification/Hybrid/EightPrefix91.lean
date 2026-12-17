import Maths.SixSpeciesClassification.Hybrid.EightRefute91
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightTrace91
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 5707
def cramer : Clauses := (raw.drop 5707).take 388
def walls : Clauses := (raw.drop 6095).take 444
def columns : Clauses := (raw.drop 6539).take 1023
def incidence : Clauses := (raw.drop 7562).take 5574
def gains : Clauses := (raw.drop 13136).take 1310
def ordered : Clauses := (raw.drop 14446).take 272
def connected : Clauses := (raw.drop 14718).take 1285
def saturation : Clauses := (raw.drop 16003).take 147
def portfolios : Clauses := raw.drop 16150
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 16151 ∧
    weak.length = 5707 ∧
    cramer.length = 388 ∧
    walls.length = 444 ∧
    columns.length = 1023 ∧
    incidence.length = 5574 ∧
    gains.length = 1310 ∧
    ordered.length = 272 ∧
    connected.length = 1285 ∧
    saturation.length = 147 ∧
    portfolios.length = 1 := by
  have total : raw.length = 16151 := by decide +kernel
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
  refine join 5707 h0 ?_
  refine join 388 h1 ?_
  rw [List.drop_drop]
  refine join 444 h2 ?_
  rw [List.drop_drop]
  refine join 1023 h3 ?_
  rw [List.drop_drop]
  refine join 5574 h4 ?_
  rw [List.drop_drop]
  refine join 1310 h5 ?_
  rw [List.drop_drop]
  refine join 272 h6 ?_
  rw [List.drop_drop]
  refine join 1285 h7 ?_
  rw [List.drop_drop]
  refine join 147 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.EightTrace91

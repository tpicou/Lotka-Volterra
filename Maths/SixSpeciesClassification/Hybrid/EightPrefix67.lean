import Maths.SixSpeciesClassification.Hybrid.EightRefute67
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightTrace67
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 5508
def cramer : Clauses := (raw.drop 5508).take 325
def walls : Clauses := (raw.drop 5833).take 306
def columns : Clauses := (raw.drop 6139).take 685
def incidence : Clauses := (raw.drop 6824).take 4567
def gains : Clauses := (raw.drop 11391).take 1259
def ordered : Clauses := (raw.drop 12650).take 587
def connected : Clauses := (raw.drop 13237).take 1512
def saturation : Clauses := (raw.drop 14749).take 151
def portfolios : Clauses := raw.drop 14900
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 14904 ∧
    weak.length = 5508 ∧
    cramer.length = 325 ∧
    walls.length = 306 ∧
    columns.length = 685 ∧
    incidence.length = 4567 ∧
    gains.length = 1259 ∧
    ordered.length = 587 ∧
    connected.length = 1512 ∧
    saturation.length = 151 ∧
    portfolios.length = 4 := by
  have total : raw.length = 14904 := by decide +kernel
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
  refine join 5508 h0 ?_
  refine join 325 h1 ?_
  rw [List.drop_drop]
  refine join 306 h2 ?_
  rw [List.drop_drop]
  refine join 685 h3 ?_
  rw [List.drop_drop]
  refine join 4567 h4 ?_
  rw [List.drop_drop]
  refine join 1259 h5 ?_
  rw [List.drop_drop]
  refine join 587 h6 ?_
  rw [List.drop_drop]
  refine join 1512 h7 ?_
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
end Maths.SixSpeciesClassification.Hybrid.EightTrace67

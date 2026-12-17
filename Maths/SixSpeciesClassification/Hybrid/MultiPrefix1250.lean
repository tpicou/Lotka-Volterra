import Maths.SixSpeciesClassification.Hybrid.MultiRefute1250
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1250
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 6247
def cramer : Clauses := (raw.drop 6247).take 422
def walls : Clauses := (raw.drop 6669).take 405
def columns : Clauses := (raw.drop 7074).take 1204
def incidence : Clauses := (raw.drop 8278).take 8317
def gains : Clauses := (raw.drop 16595).take 1389
def ordered : Clauses := (raw.drop 17984).take 647
def connected : Clauses := (raw.drop 18631).take 1370
def saturation : Clauses := (raw.drop 20001).take 206
def portfolios : Clauses := raw.drop 20207
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 20208 ∧
    weak.length = 6247 ∧
    cramer.length = 422 ∧
    walls.length = 405 ∧
    columns.length = 1204 ∧
    incidence.length = 8317 ∧
    gains.length = 1389 ∧
    ordered.length = 647 ∧
    connected.length = 1370 ∧
    saturation.length = 206 ∧
    portfolios.length = 1 := by
  have total : raw.length = 20208 := by decide +kernel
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
  refine join 6247 h0 ?_
  refine join 422 h1 ?_
  rw [List.drop_drop]
  refine join 405 h2 ?_
  rw [List.drop_drop]
  refine join 1204 h3 ?_
  rw [List.drop_drop]
  refine join 8317 h4 ?_
  rw [List.drop_drop]
  refine join 1389 h5 ?_
  rw [List.drop_drop]
  refine join 647 h6 ?_
  rw [List.drop_drop]
  refine join 1370 h7 ?_
  rw [List.drop_drop]
  refine join 206 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1250

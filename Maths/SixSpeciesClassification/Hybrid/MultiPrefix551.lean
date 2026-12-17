import Maths.SixSpeciesClassification.Hybrid.MultiRefute551
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace551
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4560
def cramer : Clauses := (raw.drop 4560).take 262
def walls : Clauses := (raw.drop 4822).take 172
def columns : Clauses := (raw.drop 4994).take 225
def incidence : Clauses := (raw.drop 5219).take 2509
def gains : Clauses := (raw.drop 7728).take 856
def ordered : Clauses := (raw.drop 8584).take 213
def connected : Clauses := (raw.drop 8797).take 1364
def saturation : Clauses := (raw.drop 10161).take 144
def portfolios : Clauses := raw.drop 10305
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 10306 ∧
    weak.length = 4560 ∧
    cramer.length = 262 ∧
    walls.length = 172 ∧
    columns.length = 225 ∧
    incidence.length = 2509 ∧
    gains.length = 856 ∧
    ordered.length = 213 ∧
    connected.length = 1364 ∧
    saturation.length = 144 ∧
    portfolios.length = 1 := by
  have total : raw.length = 10306 := by decide +kernel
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
  refine join 4560 h0 ?_
  refine join 262 h1 ?_
  rw [List.drop_drop]
  refine join 172 h2 ?_
  rw [List.drop_drop]
  refine join 225 h3 ?_
  rw [List.drop_drop]
  refine join 2509 h4 ?_
  rw [List.drop_drop]
  refine join 856 h5 ?_
  rw [List.drop_drop]
  refine join 213 h6 ?_
  rw [List.drop_drop]
  refine join 1364 h7 ?_
  rw [List.drop_drop]
  refine join 144 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace551

import Maths.SixSpeciesClassification.Hybrid.MultiRefute1340
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1340
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4270
def cramer : Clauses := (raw.drop 4270).take 216
def walls : Clauses := (raw.drop 4486).take 135
def columns : Clauses := (raw.drop 4621).take 138
def incidence : Clauses := (raw.drop 4759).take 1910
def gains : Clauses := (raw.drop 6669).take 905
def ordered : Clauses := (raw.drop 7574).take 114
def connected : Clauses := (raw.drop 7688).take 1354
def saturation : Clauses := (raw.drop 9042).take 141
def portfolios : Clauses := raw.drop 9183
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9184 ∧
    weak.length = 4270 ∧
    cramer.length = 216 ∧
    walls.length = 135 ∧
    columns.length = 138 ∧
    incidence.length = 1910 ∧
    gains.length = 905 ∧
    ordered.length = 114 ∧
    connected.length = 1354 ∧
    saturation.length = 141 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9184 := by decide +kernel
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
  refine join 4270 h0 ?_
  refine join 216 h1 ?_
  rw [List.drop_drop]
  refine join 135 h2 ?_
  rw [List.drop_drop]
  refine join 138 h3 ?_
  rw [List.drop_drop]
  refine join 1910 h4 ?_
  rw [List.drop_drop]
  refine join 905 h5 ?_
  rw [List.drop_drop]
  refine join 114 h6 ?_
  rw [List.drop_drop]
  refine join 1354 h7 ?_
  rw [List.drop_drop]
  refine join 141 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1340

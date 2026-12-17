import Maths.SixSpeciesClassification.Hybrid.MultiRefute1726
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1726
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 3726
def cramer : Clauses := (raw.drop 3726).take 168
def walls : Clauses := (raw.drop 3894).take 73
def columns : Clauses := (raw.drop 3967).take 171
def incidence : Clauses := (raw.drop 4138).take 1479
def gains : Clauses := (raw.drop 5617).take 645
def ordered : Clauses := (raw.drop 6262).take 294
def connected : Clauses := (raw.drop 6556).take 1558
def saturation : Clauses := (raw.drop 8114).take 105
def portfolios : Clauses := raw.drop 8219
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 8220 ∧
    weak.length = 3726 ∧
    cramer.length = 168 ∧
    walls.length = 73 ∧
    columns.length = 171 ∧
    incidence.length = 1479 ∧
    gains.length = 645 ∧
    ordered.length = 294 ∧
    connected.length = 1558 ∧
    saturation.length = 105 ∧
    portfolios.length = 1 := by
  have total : raw.length = 8220 := by decide +kernel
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
  refine join 3726 h0 ?_
  refine join 168 h1 ?_
  rw [List.drop_drop]
  refine join 73 h2 ?_
  rw [List.drop_drop]
  refine join 171 h3 ?_
  rw [List.drop_drop]
  refine join 1479 h4 ?_
  rw [List.drop_drop]
  refine join 645 h5 ?_
  rw [List.drop_drop]
  refine join 294 h6 ?_
  rw [List.drop_drop]
  refine join 1558 h7 ?_
  rw [List.drop_drop]
  refine join 105 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1726

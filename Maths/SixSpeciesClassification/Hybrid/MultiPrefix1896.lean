import Maths.SixSpeciesClassification.Hybrid.MultiRefute1896
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1896
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4836
def cramer : Clauses := (raw.drop 4836).take 300
def walls : Clauses := (raw.drop 5136).take 189
def columns : Clauses := (raw.drop 5325).take 617
def incidence : Clauses := (raw.drop 5942).take 4523
def gains : Clauses := (raw.drop 10465).take 1065
def ordered : Clauses := (raw.drop 11530).take 618
def connected : Clauses := (raw.drop 12148).take 1962
def saturation : Clauses := (raw.drop 14110).take 242
def portfolios : Clauses := raw.drop 14352
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 14353 ∧
    weak.length = 4836 ∧
    cramer.length = 300 ∧
    walls.length = 189 ∧
    columns.length = 617 ∧
    incidence.length = 4523 ∧
    gains.length = 1065 ∧
    ordered.length = 618 ∧
    connected.length = 1962 ∧
    saturation.length = 242 ∧
    portfolios.length = 1 := by
  have total : raw.length = 14353 := by decide +kernel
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
  refine join 4836 h0 ?_
  refine join 300 h1 ?_
  rw [List.drop_drop]
  refine join 189 h2 ?_
  rw [List.drop_drop]
  refine join 617 h3 ?_
  rw [List.drop_drop]
  refine join 4523 h4 ?_
  rw [List.drop_drop]
  refine join 1065 h5 ?_
  rw [List.drop_drop]
  refine join 618 h6 ?_
  rw [List.drop_drop]
  refine join 1962 h7 ?_
  rw [List.drop_drop]
  refine join 242 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1896

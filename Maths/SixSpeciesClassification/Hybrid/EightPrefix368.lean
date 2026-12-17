import Maths.SixSpeciesClassification.Hybrid.EightRefute368
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.EightTrace368
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 6279
def cramer : Clauses := (raw.drop 6279).take 437
def walls : Clauses := (raw.drop 6716).take 466
def columns : Clauses := (raw.drop 7182).take 784
def incidence : Clauses := (raw.drop 7966).take 6291
def gains : Clauses := (raw.drop 14257).take 1784
def ordered : Clauses := (raw.drop 16041).take 376
def connected : Clauses := (raw.drop 16417).take 1583
def saturation : Clauses := (raw.drop 18000).take 273
def portfolios : Clauses := raw.drop 18273
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 18274 ∧
    weak.length = 6279 ∧
    cramer.length = 437 ∧
    walls.length = 466 ∧
    columns.length = 784 ∧
    incidence.length = 6291 ∧
    gains.length = 1784 ∧
    ordered.length = 376 ∧
    connected.length = 1583 ∧
    saturation.length = 273 ∧
    portfolios.length = 1 := by
  have total : raw.length = 18274 := by decide +kernel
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
  refine join 6279 h0 ?_
  refine join 437 h1 ?_
  rw [List.drop_drop]
  refine join 466 h2 ?_
  rw [List.drop_drop]
  refine join 784 h3 ?_
  rw [List.drop_drop]
  refine join 6291 h4 ?_
  rw [List.drop_drop]
  refine join 1784 h5 ?_
  rw [List.drop_drop]
  refine join 376 h6 ?_
  rw [List.drop_drop]
  refine join 1583 h7 ?_
  rw [List.drop_drop]
  refine join 273 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.EightTrace368

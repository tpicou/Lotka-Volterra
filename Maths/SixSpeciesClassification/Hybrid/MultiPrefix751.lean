import Maths.SixSpeciesClassification.Hybrid.MultiRefute751
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace751
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4623
def cramer : Clauses := (raw.drop 4623).take 248
def walls : Clauses := (raw.drop 4871).take 118
def columns : Clauses := (raw.drop 4989).take 242
def incidence : Clauses := (raw.drop 5231).take 1974
def gains : Clauses := (raw.drop 7205).take 531
def ordered : Clauses := (raw.drop 7736).take 193
def connected : Clauses := (raw.drop 7929).take 1703
def saturation : Clauses := (raw.drop 9632).take 161
def portfolios : Clauses := raw.drop 9793
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9794 ∧
    weak.length = 4623 ∧
    cramer.length = 248 ∧
    walls.length = 118 ∧
    columns.length = 242 ∧
    incidence.length = 1974 ∧
    gains.length = 531 ∧
    ordered.length = 193 ∧
    connected.length = 1703 ∧
    saturation.length = 161 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9794 := by decide +kernel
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
  refine join 4623 h0 ?_
  refine join 248 h1 ?_
  rw [List.drop_drop]
  refine join 118 h2 ?_
  rw [List.drop_drop]
  refine join 242 h3 ?_
  rw [List.drop_drop]
  refine join 1974 h4 ?_
  rw [List.drop_drop]
  refine join 531 h5 ?_
  rw [List.drop_drop]
  refine join 193 h6 ?_
  rw [List.drop_drop]
  refine join 1703 h7 ?_
  rw [List.drop_drop]
  refine join 161 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace751

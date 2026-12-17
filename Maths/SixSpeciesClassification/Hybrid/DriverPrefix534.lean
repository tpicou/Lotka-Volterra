import Maths.SixSpeciesClassification.Hybrid.DriverRefute534
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! The first ten blocks of the point 534 driver and line core.
The kernel checks both the precise suffix and the absence of fresh
driver or line variables in every earlier input. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace534
open TraceBlocks (Clauses All join)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def early : Clauses := raw.take 18337
def weak : Clauses := early.take 5853
def cramer : Clauses := (early.drop 5853).take 403
def walls : Clauses := (early.drop 6256).take 520
def columns : Clauses := (early.drop 6776).take 865
def incidence : Clauses := (early.drop 7641).take 7238
def gains : Clauses := (early.drop 14879).take 1307
def ordered : Clauses := (early.drop 16186).take 707
def connected : Clauses := (early.drop 16893).take 666
def saturation : Clauses := (early.drop 17559).take 437
def dynamic : Clauses := early.drop 17996

def late : Clauses :=
  [ [(947,false),(303,true),(304,false),(789,false),(126,true),(4,true),(560257,true)],
    [(560258,false),(897,true)],
    [(560259,false),(897,true)],
    [(560260,false),(897,true)],
    [(560261,false),(899,true)],
    [(560262,false),(899,true)],
    [(560263,false),(898,true)],
    [(560264,false),(898,true)],
    [(560265,false),(898,true)],
    [(560266,false),(900,true)],
    [(560267,false),(900,true)],
    [(560268,false),(482,true)],
    [(560269,false),(486,true)],
    [(560270,false),(913,true)],
    [(560271,false),(498,true)],
    [(560272,false),(915,true)],
    [(560273,false),(488,true)],
    [(560274,false),(492,true)],
    [(560275,false),(914,true)],
    [(560276,false),(504,true)],
    [(560277,false),(916,true)],
    [(560278,false),(931,true)],
    [(560279,false),(935,true)],
    [(560280,false),(932,true)],
    [(560281,false),(936,true)],
    [(560282,false),(688,true)],
    [(560283,false),(951,true)],
    [(560284,false),(694,true)],
    [(560285,false),(718,true)],
    [(560286,false),(905,true)],
    [(560287,false),(905,true)],
    [(560288,false),(907,true)],
    [(560289,false),(909,true)],
    [(560290,false),(909,true)],
    [(560291,false),(911,true)],
    [(560292,false),(906,true)],
    [(560293,false),(906,true)],
    [(560294,false),(908,true)],
    [(560295,false),(910,true)],
    [(560296,false),(910,true)],
    [(560297,false),(912,true)],
    [(560298,false),(921,true)],
    [(560299,false),(921,true)],
    [(560300,false),(923,true)],
    [(560301,false),(925,true)],
    [(560302,false),(925,true)],
    [(560303,false),(927,true)],
    [(560304,false),(536,true)],
    [(560305,false),(922,true)],
    [(560306,false),(552,true)],
    [(560307,false),(560,true)],
    [(560308,false),(926,true)],
    [(560309,false),(576,true)],
    [(560310,false),(937,true)],
    [(560311,false),(941,true)],
    [(560312,false),(938,true)],
    [(560313,false),(942,true)],
    [(560314,false),(722,true)],
    [(560315,false),(957,true)],
    [(560316,false),(954,true)],
    [(560317,false),(752,true)],
    [(560257,false),(560258,true),(560259,true),(560260,true),(560261,true),(560262,true),(560263,true),(560264,true),(560265,true),(560266,true),(560267,true),(560268,true),(560269,true),(560270,true),(560271,true),(560272,true),(560273,true),(560274,true),(560275,true),(560276,true),(560277,true),(560278,true),(560279,true),(560280,true),(560281,true),(560282,true),(560283,true),(560284,true),(560285,true),(560286,true),(560287,true),(560288,true),(560289,true),(560290,true),(560291,true),(560292,true),(560293,true),(560294,true),(560295,true),(560296,true),(560297,true),(560298,true),(560299,true),(560300,true),(560301,true),(560302,true),(560303,true),(560304,true),(560305,true),(560306,true),(560307,true),(560308,true),(560309,true),(560310,true),(560311,true),(560312,true),(560313,true),(560314,true),(560315,true),(560316,true),(560317,true)],
    [(290,false),(292,false),(560318,true)],
    [(680,false),(682,true),(560319,true)],
    [(700,false),(698,true),(560320,true)],
    [(949,false),(560321,true)],
    [(560322,false),(897,true)],
    [(560323,false),(897,true)],
    [(560324,false),(898,true)],
    [(560325,false),(898,true)],
    [(560326,false),(899,true)],
    [(560327,false),(900,true)],
    [(560328,false),(901,true)],
    [(560329,false),(901,true)],
    [(560330,false),(902,true)],
    [(560331,false),(902,true)],
    [(560332,false),(903,true)],
    [(560333,false),(904,true)],
    [(560334,false),(905,true)],
    [(560335,false),(906,true)],
    [(560336,false),(909,true)],
    [(560337,false),(910,true)],
    [(560338,false),(482,true)],
    [(560339,false),(913,true)],
    [(560340,false),(488,true)],
    [(560341,false),(914,true)],
    [(560342,false),(915,true)],
    [(560343,false),(916,true)],
    [(560344,false),(917,true)],
    [(560345,false),(917,true)],
    [(560346,false),(512,true)],
    [(560347,false),(918,true)],
    [(560348,false),(919,true)],
    [(560349,false),(920,true)],
    [(560350,false),(921,true)],
    [(560351,false),(536,true)],
    [(560352,false),(925,true)],
    [(560353,false),(560,true)],
    [(560354,false),(931,true)],
    [(560355,false),(932,true)],
    [(560356,false),(935,true)],
    [(560357,false),(936,true)],
    [(560358,false),(937,true)],
    [(560359,false),(938,true)],
    [(560360,false),(941,true)],
    [(560361,false),(942,true)],
    [(560362,false),(688,true)],
    [(560363,false),(694,true)],
    [(560364,false),(712,true)],
    [(560365,false),(718,true)],
    [(560366,false),(722,true)],
    [(560367,false),(954,true)],
    [(560368,false),(957,true)],
    [(560368,false),(746,true)],
    [(560369,false),(752,true)],
    [(560318,false),(560319,false),(560320,false),(560321,false),(560322,true),(560323,true),(560324,true),(560325,true),(560326,true),(560327,true),(560328,true),(560329,true),(560330,true),(560331,true),(560332,true),(560333,true),(560334,true),(560335,true),(560336,true),(560337,true),(560338,true),(560339,true),(560340,true),(560341,true),(560342,true),(560343,true),(560344,true),(560345,true),(560346,true),(560347,true),(560348,true),(560349,true),(560350,true),(560351,true),(560352,true),(560353,true),(560354,true),(560355,true),(560356,true),(560357,true),(560358,true),(560359,true),(560360,true),(560361,true),(560362,true),(560363,true),(560364,true),(560365,true),(560366,true),(560367,true),(560368,true),(560369,true)] ]
def driven : Clauses := late.take 62
def line : Clauses := late.drop 62

theorem sizes : raw.length = 18453 ∧ early.length = 18337 ∧
    weak.length = 5853 ∧ cramer.length = 403 ∧
    walls.length = 520 ∧ columns.length = 865 ∧
    incidence.length = 7238 ∧ gains.length = 1307 ∧
    ordered.length = 707 ∧ connected.length = 666 ∧
    saturation.length = 437 ∧ dynamic.length = 341 := by
  have total : raw.length = 18453 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,dynamic,early,total]

theorem suffix_eq : raw = early ++ late := by
  have tail_eq : raw.drop 18337 = late := by decide +kernel
  rw [← tail_eq]
  exact (List.take_append_drop 18337 raw).symm

theorem bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < 560257 :=
  Core.bounded_of_all (by decide +kernel)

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
    (h9 : All v dynamic) : All v early := by
  refine join 5853 h0 ?_
  refine join 403 h1 ?_
  rw [List.drop_drop]
  refine join 520 h2 ?_
  rw [List.drop_drop]
  refine join 865 h3 ?_
  rw [List.drop_drop]
  refine join 7238 h4 ?_
  rw [List.drop_drop]
  refine join 1307 h5 ?_
  rw [List.drop_drop]
  refine join 707 h6 ?_
  rw [List.drop_drop]
  refine join 666 h7 ?_
  rw [List.drop_drop]
  refine join 437 h8 ?_
  rw [List.drop_drop]
  exact h9

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``suffix_eq,``bounded,``assemble] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace534

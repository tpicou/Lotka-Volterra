import Maths.SixSpeciesClassification.Hybrid.DriverRefute532
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! The first ten blocks of the point 532 driver and line core.
The kernel checks both the precise suffix and the absence of fresh
driver or line variables in every earlier input. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace532
open TraceBlocks (Clauses All join)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def early : Clauses := raw.take 16528
def weak : Clauses := early.take 4874
def cramer : Clauses := (early.drop 4874).take 423
def walls : Clauses := (early.drop 5297).take 305
def columns : Clauses := (early.drop 5602).take 945
def incidence : Clauses := (early.drop 6547).take 6825
def gains : Clauses := (early.drop 13372).take 1112
def ordered : Clauses := (early.drop 14484).take 810
def connected : Clauses := (early.drop 15294).take 734
def saturation : Clauses := (early.drop 16028).take 350
def dynamic : Clauses := early.drop 16378

def late : Clauses :=
  [ [(947,false),(303,true),(304,false),(789,false),(126,true),(4,true),(561113,true)],
    [(561114,false),(897,true)],
    [(561115,false),(897,true)],
    [(561116,false),(897,true)],
    [(561117,false),(899,true)],
    [(561118,false),(899,true)],
    [(561119,false),(898,true)],
    [(561119,false),(392,true)],
    [(561120,false),(898,true)],
    [(561121,false),(898,true)],
    [(561122,false),(900,true)],
    [(561123,false),(900,true)],
    [(561124,false),(482,true)],
    [(561125,false),(486,true)],
    [(561126,false),(913,true)],
    [(561127,false),(498,true)],
    [(561128,false),(915,true)],
    [(561129,false),(488,true)],
    [(561130,false),(492,true)],
    [(561131,false),(914,true)],
    [(561132,false),(504,true)],
    [(561133,false),(916,true)],
    [(561134,false),(931,true)],
    [(561135,false),(935,true)],
    [(561136,false),(932,true)],
    [(561137,false),(936,true)],
    [(561138,false),(688,true)],
    [(561139,false),(951,true)],
    [(561140,false),(694,true)],
    [(561141,false),(718,true)],
    [(561142,false),(905,true)],
    [(561142,false),(434,true)],
    [(561143,false),(905,true)],
    [(561144,false),(907,true)],
    [(561145,false),(909,true)],
    [(561145,false),(458,true)],
    [(561146,false),(909,true)],
    [(561147,false),(911,true)],
    [(561148,false),(906,true)],
    [(561148,false),(440,true)],
    [(561149,false),(906,true)],
    [(561150,false),(908,true)],
    [(561151,false),(910,true)],
    [(561151,false),(464,true)],
    [(561152,false),(910,true)],
    [(561153,false),(912,true)],
    [(561154,false),(921,true)],
    [(561155,false),(921,true)],
    [(561156,false),(923,true)],
    [(561157,false),(925,true)],
    [(561158,false),(925,true)],
    [(561159,false),(927,true)],
    [(561160,false),(536,true)],
    [(561161,false),(922,true)],
    [(561162,false),(552,true)],
    [(561163,false),(560,true)],
    [(561164,false),(926,true)],
    [(561165,false),(576,true)],
    [(561166,false),(626,true)],
    [(561167,false),(650,true)],
    [(561168,false),(632,true)],
    [(561169,false),(656,true)],
    [(561170,false),(722,true)],
    [(561171,false),(957,true)],
    [(561171,false),(746,true)],
    [(561172,false),(954,true)],
    [(561172,false),(728,true)],
    [(561173,false),(752,true)],
    [(561113,false),(561114,true),(561115,true),(561116,true),(561117,true),(561118,true),(561119,true),(561120,true),(561121,true),(561122,true),(561123,true),(561124,true),(561125,true),(561126,true),(561127,true),(561128,true),(561129,true),(561130,true),(561131,true),(561132,true),(561133,true),(561134,true),(561135,true),(561136,true),(561137,true),(561138,true),(561139,true),(561140,true),(561141,true),(561142,true),(561143,true),(561144,true),(561145,true),(561146,true),(561147,true),(561148,true),(561149,true),(561150,true),(561151,true),(561152,true),(561153,true),(561154,true),(561155,true),(561156,true),(561157,true),(561158,true),(561159,true),(561160,true),(561161,true),(561162,true),(561163,true),(561164,true),(561165,true),(561166,true),(561167,true),(561168,true),(561169,true),(561170,true),(561171,true),(561172,true),(561173,true)],
    [(580,false),(578,true),(561176,true)],
    [(604,false),(602,true),(561176,true)],
    [(290,false),(292,false),(561174,true)],
    [(680,false),(682,true),(561175,true)],
    [(946,false),(561177,true)],
    [(949,false),(561177,true)],
    [(561178,false),(897,true)],
    [(561179,false),(897,true)],
    [(561180,false),(898,true)],
    [(561180,false),(392,true)],
    [(561181,false),(898,true)],
    [(561182,false),(899,true)],
    [(561183,false),(900,true)],
    [(561184,false),(901,true)],
    [(561184,false),(410,true)],
    [(561185,false),(901,true)],
    [(561186,false),(902,true)],
    [(561186,false),(416,true)],
    [(561187,false),(902,true)],
    [(561188,false),(903,true)],
    [(561189,false),(904,true)],
    [(561190,false),(905,true)],
    [(561190,false),(434,true)],
    [(561191,false),(906,true)],
    [(561191,false),(440,true)],
    [(561192,false),(909,true)],
    [(561192,false),(458,true)],
    [(561193,false),(910,true)],
    [(561193,false),(464,true)],
    [(561194,false),(913,true)],
    [(561194,false),(482,true)],
    [(561195,false),(913,true)],
    [(561196,false),(488,true)],
    [(561197,false),(914,true)],
    [(561198,false),(915,true)],
    [(561199,false),(916,true)],
    [(561200,false),(917,true)],
    [(561200,false),(506,true)],
    [(561201,false),(917,true)],
    [(561202,false),(512,true)],
    [(561203,false),(918,true)],
    [(561204,false),(919,true)],
    [(561205,false),(920,true)],
    [(561206,false),(921,true)],
    [(561207,false),(536,true)],
    [(561208,false),(925,true)],
    [(561209,false),(560,true)],
    [(561210,false),(931,true)],
    [(561211,false),(932,true)],
    [(561212,false),(935,true)],
    [(561213,false),(936,true)],
    [(561214,false),(937,true)],
    [(561214,false),(626,true)],
    [(561215,false),(938,true)],
    [(561215,false),(632,true)],
    [(561216,false),(941,true)],
    [(561216,false),(650,true)],
    [(561217,false),(942,true)],
    [(561217,false),(656,true)],
    [(561218,false),(688,true)],
    [(561219,false),(694,true)],
    [(561220,false),(951,true)],
    [(561221,false),(718,true)],
    [(561222,false),(722,true)],
    [(561223,false),(954,true)],
    [(561224,false),(957,true)],
    [(561224,false),(746,true)],
    [(561225,false),(752,true)],
    [(561174,false),(561175,false),(561176,false),(561177,false),(561178,true),(561179,true),(561180,true),(561181,true),(561182,true),(561183,true),(561184,true),(561185,true),(561186,true),(561187,true),(561188,true),(561189,true),(561190,true),(561191,true),(561192,true),(561193,true),(561194,true),(561195,true),(561196,true),(561197,true),(561198,true),(561199,true),(561200,true),(561201,true),(561202,true),(561203,true),(561204,true),(561205,true),(561206,true),(561207,true),(561208,true),(561209,true),(561210,true),(561211,true),(561212,true),(561213,true),(561214,true),(561215,true),(561216,true),(561217,true),(561218,true),(561219,true),(561220,true),(561221,true),(561222,true),(561223,true),(561224,true),(561225,true)] ]
def driven : Clauses := late.take 69
def line : Clauses := late.drop 69

theorem sizes : raw.length = 16666 ∧ early.length = 16528 ∧
    weak.length = 4874 ∧ cramer.length = 423 ∧
    walls.length = 305 ∧ columns.length = 945 ∧
    incidence.length = 6825 ∧ gains.length = 1112 ∧
    ordered.length = 810 ∧ connected.length = 734 ∧
    saturation.length = 350 ∧ dynamic.length = 150 := by
  have total : raw.length = 16666 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,dynamic,early,total]

theorem suffix_eq : raw = early ++ late := by
  have tail_eq : raw.drop 16528 = late := by decide +kernel
  rw [← tail_eq]
  exact (List.take_append_drop 16528 raw).symm

theorem bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < 561113 :=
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
  refine join 4874 h0 ?_
  refine join 423 h1 ?_
  rw [List.drop_drop]
  refine join 305 h2 ?_
  rw [List.drop_drop]
  refine join 945 h3 ?_
  rw [List.drop_drop]
  refine join 6825 h4 ?_
  rw [List.drop_drop]
  refine join 1112 h5 ?_
  rw [List.drop_drop]
  refine join 810 h6 ?_
  rw [List.drop_drop]
  refine join 734 h7 ?_
  rw [List.drop_drop]
  refine join 350 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace532

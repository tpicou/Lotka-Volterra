import Maths.SixSpeciesClassification.Hybrid.DriverRefute208
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! The first ten blocks of the point 208 driver and line core.
The kernel checks both the precise suffix and the absence of fresh
driver or line variables in every earlier input. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace208
open TraceBlocks (Clauses All join)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def early : Clauses := raw.take 14300
def weak : Clauses := early.take 5030
def cramer : Clauses := (early.drop 5030).take 358
def walls : Clauses := (early.drop 5388).take 358
def columns : Clauses := (early.drop 5746).take 714
def incidence : Clauses := (early.drop 6460).take 5138
def gains : Clauses := (early.drop 11598).take 974
def ordered : Clauses := (early.drop 12572).take 508
def connected : Clauses := (early.drop 13080).take 666
def saturation : Clauses := (early.drop 13746).take 336
def dynamic : Clauses := early.drop 14082

def late : Clauses :=
  [ [(949,false),(313,true),(316,false),(786,false),(108,true),(4,true),(543019,true)],
    [(543020,false),(897,true)],
    [(543021,false),(897,true)],
    [(543022,false),(897,true)],
    [(543023,false),(901,true)],
    [(543024,false),(901,true)],
    [(543025,false),(899,true)],
    [(543026,false),(899,true)],
    [(543027,false),(899,true)],
    [(543028,false),(903,true)],
    [(543029,false),(903,true)],
    [(543030,false),(483,true)],
    [(543031,false),(486,true)],
    [(543032,false),(913,true)],
    [(543033,false),(510,true)],
    [(543034,false),(917,true)],
    [(543035,false),(495,true)],
    [(543036,false),(498,true)],
    [(543037,false),(915,true)],
    [(543038,false),(522,true)],
    [(543039,false),(919,true)],
    [(543040,false),(933,true)],
    [(543041,false),(934,true)],
    [(543042,false),(935,true)],
    [(543043,false),(936,true)],
    [(543044,false),(700,true)],
    [(543045,false),(950,true)],
    [(543046,false),(712,true)],
    [(543047,false),(718,true)],
    [(543048,false),(905,true)],
    [(543049,false),(905,true)],
    [(543050,false),(909,true)],
    [(543051,false),(906,true)],
    [(543052,false),(906,true)],
    [(543053,false),(910,true)],
    [(543054,false),(907,true)],
    [(543055,false),(907,true)],
    [(543056,false),(911,true)],
    [(543057,false),(908,true)],
    [(543058,false),(908,true)],
    [(543059,false),(912,true)],
    [(543060,false),(921,true)],
    [(543061,false),(921,true)],
    [(543062,false),(925,true)],
    [(543063,false),(922,true)],
    [(543064,false),(922,true)],
    [(543065,false),(926,true)],
    [(543066,false),(543,true)],
    [(543067,false),(546,true)],
    [(543068,false),(570,true)],
    [(543069,false),(549,true)],
    [(543070,false),(924,true)],
    [(543071,false),(576,true)],
    [(543072,false),(937,true)],
    [(543073,false),(938,true)],
    [(543074,false),(939,true)],
    [(543075,false),(940,true)],
    [(543076,false),(723,true)],
    [(543077,false),(954,true)],
    [(543078,false),(955,true)],
    [(543079,false),(741,true)],
    [(543019,false),(543020,true),(543021,true),(543022,true),(543023,true),(543024,true),(543025,true),(543026,true),(543027,true),(543028,true),(543029,true),(543030,true),(543031,true),(543032,true),(543033,true),(543034,true),(543035,true),(543036,true),(543037,true),(543038,true),(543039,true),(543040,true),(543041,true),(543042,true),(543043,true),(543044,true),(543045,true),(543046,true),(543047,true),(543048,true),(543049,true),(543050,true),(543051,true),(543052,true),(543053,true),(543054,true),(543055,true),(543056,true),(543057,true),(543058,true),(543059,true),(543060,true),(543061,true),(543062,true),(543063,true),(543064,true),(543065,true),(543066,true),(543067,true),(543068,true),(543069,true),(543070,true),(543071,true),(543072,true),(543073,true),(543074,true),(543075,true),(543076,true),(543077,true),(543078,true),(543079,true)],
    [(586,false),(585,true),(543082,true)],
    [(291,false),(292,false),(543080,true)],
    [(682,false),(681,true),(543082,true)],
    [(946,false),(543083,true)],
    [(687,false),(688,true),(543081,true)],
    [(543084,false),(897,true)],
    [(543085,false),(897,true)],
    [(543086,false),(898,true)],
    [(543087,false),(898,true)],
    [(543088,false),(899,true)],
    [(543089,false),(899,true)],
    [(543090,false),(900,true)],
    [(543091,false),(900,true)],
    [(543092,false),(901,true)],
    [(543093,false),(902,true)],
    [(543094,false),(903,true)],
    [(543095,false),(904,true)],
    [(543096,false),(905,true)],
    [(543097,false),(906,true)],
    [(543098,false),(907,true)],
    [(543099,false),(908,true)],
    [(543100,false),(483,true)],
    [(543101,false),(913,true)],
    [(543102,false),(489,true)],
    [(543103,false),(914,true)],
    [(543104,false),(495,true)],
    [(543105,false),(915,true)],
    [(543106,false),(501,true)],
    [(543107,false),(916,true)],
    [(543108,false),(917,true)],
    [(543109,false),(918,true)],
    [(543110,false),(919,true)],
    [(543111,false),(920,true)],
    [(543112,false),(921,true)],
    [(543113,false),(922,true)],
    [(543114,false),(543,true)],
    [(543115,false),(549,true)],
    [(543116,false),(933,true)],
    [(543117,false),(934,true)],
    [(543118,false),(935,true)],
    [(543119,false),(936,true)],
    [(543120,false),(937,true)],
    [(543121,false),(938,true)],
    [(543122,false),(939,true)],
    [(543123,false),(940,true)],
    [(543124,false),(700,true)],
    [(543125,false),(950,true)],
    [(543126,false),(712,true)],
    [(543127,false),(718,true)],
    [(543128,false),(723,true)],
    [(543129,false),(729,true)],
    [(543130,false),(955,true)],
    [(543130,false),(735,true)],
    [(543131,false),(741,true)],
    [(543080,false),(543081,false),(543082,false),(543083,false),(543084,true),(543085,true),(543086,true),(543087,true),(543088,true),(543089,true),(543090,true),(543091,true),(543092,true),(543093,true),(543094,true),(543095,true),(543096,true),(543097,true),(543098,true),(543099,true),(543100,true),(543101,true),(543102,true),(543103,true),(543104,true),(543105,true),(543106,true),(543107,true),(543108,true),(543109,true),(543110,true),(543111,true),(543112,true),(543113,true),(543114,true),(543115,true),(543116,true),(543117,true),(543118,true),(543119,true),(543120,true),(543121,true),(543122,true),(543123,true),(543124,true),(543125,true),(543126,true),(543127,true),(543128,true),(543129,true),(543130,true),(543131,true)] ]
def driven : Clauses := late.take 62
def line : Clauses := late.drop 62

theorem sizes : raw.length = 14417 ∧ early.length = 14300 ∧
    weak.length = 5030 ∧ cramer.length = 358 ∧
    walls.length = 358 ∧ columns.length = 714 ∧
    incidence.length = 5138 ∧ gains.length = 974 ∧
    ordered.length = 508 ∧ connected.length = 666 ∧
    saturation.length = 336 ∧ dynamic.length = 218 := by
  have total : raw.length = 14417 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,connected,saturation,dynamic,early,total]

theorem suffix_eq : raw = early ++ late := by
  have tail_eq : raw.drop 14300 = late := by decide +kernel
  rw [← tail_eq]
  exact (List.take_append_drop 14300 raw).symm

theorem bounded : ∀ c ∈ early, ∀ l ∈ c, l.1 < 543019 :=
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
  refine join 5030 h0 ?_
  refine join 358 h1 ?_
  rw [List.drop_drop]
  refine join 358 h2 ?_
  rw [List.drop_drop]
  refine join 714 h3 ?_
  rw [List.drop_drop]
  refine join 5138 h4 ?_
  rw [List.drop_drop]
  refine join 974 h5 ?_
  rw [List.drop_drop]
  refine join 508 h6 ?_
  rw [List.drop_drop]
  refine join 666 h7 ?_
  rw [List.drop_drop]
  refine join 336 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Trace208

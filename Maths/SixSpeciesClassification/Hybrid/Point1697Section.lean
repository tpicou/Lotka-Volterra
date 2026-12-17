import Maths.SixSpeciesClassification.Hybrid.FrontierRefute1697
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
import Maths.SixSpeciesClassification.Hybrid.LastThreeConnective
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

-- cert31 section MultiRefute1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1697 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open TraceBlocks

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def raw : Clauses := decode input

theorem impossible (v : Nat → Prop) : ¬ All v raw :=
  fun sat => refutation (AveragedFamilyClauses.valuation v) (TraceBlocks.satisfy sat)

open Lean Elab Command in
run_cmd do
  for decl in #[``impossible] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section MultiPrefix1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4111
def cramer : Clauses := (raw.drop 4111).take 194
def walls : Clauses := (raw.drop 4305).take 124
def columns : Clauses := (raw.drop 4429).take 197
def incidence : Clauses := (raw.drop 4626).take 1589
def gains : Clauses := (raw.drop 6215).take 709
def ordered : Clauses := (raw.drop 6924).take 186
def connected : Clauses := (raw.drop 7110).take 1794
def saturation : Clauses := (raw.drop 8904).take 109
def portfolios : Clauses := raw.drop 9013
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9014 ∧
    weak.length = 4111 ∧
    cramer.length = 194 ∧
    walls.length = 124 ∧
    columns.length = 197 ∧
    incidence.length = 1589 ∧
    gains.length = 709 ∧
    ordered.length = 186 ∧
    connected.length = 1794 ∧
    saturation.length = 109 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9014 := by decide +kernel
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
  refine join 4111 h0 ?_
  refine join 194 h1 ?_
  rw [List.drop_drop]
  refine join 124 h2 ?_
  rw [List.drop_drop]
  refine join 197 h3 ?_
  rw [List.drop_drop]
  refine join 1589 h4 ?_
  rw [List.drop_drop]
  refine join 709 h5 ?_
  rw [List.drop_drop]
  refine join 186 h6 ?_
  rw [List.drop_drop]
  refine join 1794 h7 ?_
  rw [List.drop_drop]
  refine join 109 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section MultiGraph1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1697.origins"
  let ty := mkConst ``Nat
  let listTy := mkApp (mkConst ``List [.zero]) ty
  let cons := fun (t x xs : Expr) => mkApp3 (mkConst ``List.cons [.zero]) t x xs
  let nil := fun (t : Expr) => mkApp (mkConst ``List.nil [.zero]) t
  let mut pages := nil listTy
  let mut row := nil ty
  let mut count := 0
  for line in (data.splitOn "\n").reverse do
    let token := line.trimAscii.toString
    if token.isEmpty then continue
    let some n := token.toNat? | throwError "Invalid weak rule number"
    row := cons ty (mkNatLit n) row
    count := count + 1
    if count % 64 == 0 then
      pages := cons listTy row pages
      row := nil ty
  if count % 64 != 0 then pages := cons listTy row pages
  let ns ← getCurrNamespace
  liftTermElabM do
    addDecl <| Declaration.defnDecl {
      name := ns ++ `witnesses, levelParams := [], type := listTy,
      value := mkApp2 (mkConst ``List.flatten [.zero]) ty pages,
      hints := ReducibilityHints.regular 1, safety := DefinitionSafety.safe }

theorem graph_checked : Trace414.matchesRows witnesses weak = true := by decide +kernel

theorem gains_checked : gains.all GainTest.check = true := by decide +kernel

theorem graph_sound {v : Nat → Prop} (g : Trace414.GraphRules v) : All v weak :=
  Trace414.graph_block g witnesses weak graph_checked

theorem gains_sound {v : Nat → Prop} (s : PortfolioPredecessor.Strict v) : All v gains :=
  GainTest.all_sound s gains_checked

open Lean Elab Command in
run_cmd do
  for decl in #[``graph_checked,``gains_checked,``graph_sound,``gains_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section MultiPortfolio1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1697 excludes subsets of the given
11-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1697
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open ProfileAFormalFaces (formalFace_unique_of_principal)
open ProfileAUVWClauses (Atom faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
open LastThree.Masks

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def outside (proper : Nat) : List Literal :=
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioFrontierResident.group .p1697))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioFrontierResident.key .p1697) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioFrontierResident.not_saturated .p1697 diag fit pp eq w e.law.nn mass
      (fun S hit => e.strong.physical S (e.occupied S hit)) ?_ e.law.mean
    intro S hit
    by_contra out
    obtain ⟨s,eqS⟩ := ProfileAStateSupport.maskFace_surjective S
    rw [← eqS] at hit out
    have good := Trace414.WeakReal.listed B r a e.strong.toWitness.family s (e.occupied _ hit)
    apply no
    exact ⟨((Atom.chosen s).code,true),List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨good,decide_eq_true out⟩,rfl⟩),
      (p.binds.chosen s).mpr hit⟩
  obtain ⟨l,hl,hv⟩ := h
  intro c hc
  unfold covers at ok
  exact ⟨l,of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok c hc) l hl),hv⟩

/-- Keep the exact proper flag, the two trees and the weighted law together.
There are no dynamic rows or new variables after saturation. -/
theorem required (d : Core.Layout)
    {raw weak gains initial finalRows arithmetic connected portfolios : Clauses}
    {table : MinorLinks.Dictionary} {hints : List Nat}
    (graph : ∀ {v}, Trace414.GraphRules v → All v weak)
    (strict : ∀ {v}, PortfolioPredecessor.Strict v → All v gains)
    (short : ((weak ++ gains).all fun c => c.all fun l => decide (l.1 < 60501)) = true)
    (prefix_ok : Core.sub (Core.ordered d) initial = true)
    (sat_ok : Core.sub (Core.saturation d) finalRows = true)
    (space : ((arithmetic ++ connected).all fun c => c.all fun l => Core.freeSlot d l.1) = true)
    (small : (arithmetic.all fun c => c.all fun l => decide (l.1 < d.first)) = true)
    (tree : Core.Tree.check d hints connected = true)
    (portfolio : covers d.proper portfolios = true)
    (assemble : ∀ {v}, All v (weak ++ gains) → All v initial → All v finalRows →
      All v (arithmetic ++ connected) → All v portfolios → All v raw)
    (arith : Core.Arithmetic (PortfolioFrontierResident.key .p1697) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioFrontierResident.key .p1697) := by
  intro B r diag fit pp eq
  have full : feasible B r Finset.univ := by
    obtain ⟨q,hq,zero⟩ := eq
    have unique := formalFace_unique_of_principal B r pp Finset.univ q
      (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => zero i)
    intro i _
    rw [← unique]
    exact hq i
  have no (bad : Core.Failed B r) : False := by
    obtain ⟨a,w,e⟩ := Core.witness bad
    obtain ⟨v,keep,_,ar⟩ := arith B r a w diag fit pp eq e
    obtain ⟨u,ag,conn⟩ := Core.Tree.extension e.strong ((Core.primaries pp).of_agree keep) tree
    have cut : ∀ n < d.first, u n ↔ v n := fun n hn => ag n (.inl (by omega))
    have primary : ∀ n < 60501, u n ↔ Core.primary B r a w n :=
      fun n hn => (cut n (lt_trans hn (lt_of_le_of_lt d.large d.separate))).trans (keep n hn)
    obtain ⟨z,ok,p,aux⟩ := Core.extend_aux d ((Core.primaries pp).of_agree primary)
    have rest := Core.all_append (Core.preserve cut (Core.bounded_of_all small) ar) conn
    apply impossible z
    refine assemble ?_ (Core.sub_sound prefix_ok (Core.ordered_sound d e p aux))
      (Core.sub_sound sat_ok (Core.saturation_sound d e p aux pp))
      (Core.free_sound d space ok rest) (portfolios_sound diag fit pp eq e p aux portfolio)
    exact Core.preserve (fun n hn => (ok n (Core.below_free d hn)).trans (primary n hn))
      (Core.bounded_of_all short) (Core.all_append (graph (Core.primary_graph e pp full))
        (strict (Core.primary_strict e pp)))
  exact ⟨Classical.byContradiction fun cyc => no (.inl cyc),fun comp => no (.inr comp)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``portfolios_sound,``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1697

-- cert31 section MultiTrace1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1697

/-! One group of 11 faces at point 1697. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62533,523438,571321,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 2862,5382,20502,21782,2902,5422,20542,23062,21822,24342,2942,5462,20582,23102,25622,21862,24382,26902,2982,5502,20622,23142,
    25662,28182,22142,24662,27182,29702,3282,5802,20922,23442,25962,28482,41082,43602,46122,3402,5922,21042,23562,26082,28602,41202,
    43722,46242,22382,24902,27422,29942,48842,56402,3502,6022,21142,23662,26182,41302,43822,46342,61462,22422,24942,27462,29982,48882,
    56442,62742,3542,6062,21182,23702,26222,41342,43862,46382,61502,64022,3582,6102,21222,23742,26262,28782,41382,43902,46422,61542,
    64062,3642,6162,21282,23802,26322,28842,41442,43962,46482,61602,64122,3682,6202,21322,23842,26362,28882,41482,44002,46522,61642,
    64162,343,1603,2863,4123,5383,6643,7903,9163,10423,11683,12943,14203,15463,16723,17983,19243,20503,23023,24283,341804,341805,
    341806,262424,262425,262426,183044,183045,183046,103664,25543,26803,344324,344325,344326,264944,264945,264946,185564,185565,185566,106184,106186,26804,
    26806,26807,28063,29323,346844,346845,346846,267464,267465,267466,188084,188085,188086,108704,30583,31843,33103,34363,35623,36883,38143,39403,
    40663,41923,43183,44443,45703,46963,48223,49483,50743,52003,53263,54523,55783,57043,58303,59563,60823,62083,63343,64603,65863,67123,
    68383,69643,70903,72163,73423,74683,75943,77203,78463,349,383,1643,2903,4163,5423,6683,7943,9203,10463,11723,12983,14243,
    15503,16763,18023,19283,20543,21803,23063,25583,26843,344364,344365,344366,264984,264985,264986,185604,185605,185606,106224,28103,29363,346884,
    346885,346886,267504,267505,267506,188124,188125,188126,108744,108745,108746,29364,29365,29368,30623,31883,33143,34403,35663,36923,38183,39443,
    40703,41963,43223,44483,45743,47003,48263,49523,50783,52043,53303,54563,55823,57083,58343,59603,60863,62123,63383,64643,65903,67163,
    68423,69683,70943,72203,73463,74723,75983,77243,78503,389,423,1683,2943,4203,5463,6723,7983,9243,10503,11763,13023,14283,
    15543,16803,18063,19323,20583,21843,23103,24363,25623,28143,29403,346924,346925,346926,267544,267545,267546,188164,188165,188166,108784,30663,
    31923,33183,34443,35703,36963,38223,39483,40743,42003,43263,44523,45783,47043,48303,365824,365825,365826,286444,286445,286446,207064,207065,
    207066,127684,127685,48304,48305,48308,49563,50823,52083,53343,54603,55863,57123,58383,59643,60903,62163,63423,64683,65943,67203,384724,
    384725,384726,305344,305345,305346,225964,225965,225966,146584,146585,146586,67204,67205,67208,68463,69723,70983,72243,73503,74763,76023,77283,
    78543,429,463,1723,2983,4243,5503,6763,8023,9283,10543,11803,13063,14323,15583,16843,18103,19363,20623,21883,23143,24403,
    25663,26923,28183,30703,31963,33223,34483,35743,37003,38263,39523,40783,42043,43303,44563,45823,47083,365864,365865,365866,286484,286485,
    286486,207104,207105,207106,127724,127725,127726,48344,48345,48347,48348,49603,50863,52123,53383,54643,55903,57163,58423,59683,60943,62203,
    63463,64723,65983,67243,68503,69763,71023,72283,73543,74803,76063,77323,78583,469,763,2023,3283,4543,5803,7063,8323,9583,
    10843,12103,13363,14623,15883,17143,18403,19663,20923,22183,23443,24703,25963,27223,28483,29743,31003,32263,33523,34783,36043,37303,
    38563,39823,41083,42343,43603,44863,46123,47383,49903,51163,52423,53683,54943,56203,373724,373725,373726,294344,294345,294346,214964,214965,
    214966,135584,135585,135586,56204,56205,56206,56207,56208,57463,58723,59983,61243,62503,63763,65023,66283,67543,68803,70063,71323,72583,
    73843,75103,76363,77623,78883,769,883,2143,3403,4663,5923,7183,8443,9703,10963,12223,13483,14743,16003,17263,18523,19783,
    21043,22303,23563,24823,26083,27343,28603,29863,31123,32383,33643,34903,36163,37423,38683,39943,41203,42463,43723,44983,46243,47503,
    48763,50023,51283,52543,53803,55063,57583,58843,60103,61363,62623,63883,65143,66403,67663,68923,70183,71443,388964,388965,388966,309584,
    309585,309586,230204,230205,230206,150824,150825,150826,71444,71445,71446,71447,71448,72703,73963,75223,76483,77743,79003,889,983,2243,
    3503,4763,6023,7283,8543,9803,11063,12323,13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,28703,29963,
    31223,32483,33743,35003,36263,37523,38783,40043,41303,42563,43823,45083,46343,47603,366384,366385,366386,287004,287005,287006,207624,207625,
    207626,128244,128245,128246,48864,50123,51383,52643,53903,55163,56423,57683,58943,60203,61463,63983,65243,382764,382765,382766,303384,303385,
    303386,224004,224005,224006,144624,66503,67763,385284,385285,385286,305904,305905,305906,226524,226525,226526,147144,69023,70283,71543,72803,74063,
    75323,76583,77843,79103,989,1023,2283,3543,4803,6063,7323,8583,9843,11103,12363,13623,14883,16143,17403,18663,19923,21183,
    22443,23703,24963,26223,27483,28743,30003,31263,32523,33783,35043,36303,37563,38823,40083,41343,42603,43863,45123,46383,47643,366424,
    366425,366426,287044,287045,287046,207664,207665,207666,128284,128285,128286,48904,48905,48908,50163,51423,52683,53943,55203,56463,57723,58983,
    60243,61503,62763,64023,66543,67803,69063,70323,71583,72843,74103,75363,76623,77883,79143,1029,1063,2323,3583,4843,6103,7363,
    8623,9883,11143,12403,13663,14923,16183,17443,18703,19963,21223,22483,23743,25003,26263,27523,28783,30043,31303,32563,33823,35083,
    36343,37603,38863,40123,41383,42643,43903,45163,46423,47683,366464,366465,366466,287084,287085,287086,207704,207705,207706,128324,128325,128326,
    48944,48945,48947,48948,50203,51463,52723,53983,55243,56503,57763,59023,60283,61543,62803,64063,65323,66583,69103,70363,71623,72883,
    74143,75403,76663,77923,79183,1069,1123,2383,3643,4903,6163,7423,8683,9943,11203,12463,13723,14983,16243,17503,18763,20023,
    21283,22543,340064,340065,340066,260684,260685,260686,181304,181305,181306,101924,101925,101926,22544,22546,22547,22548,23803,25063,342584,342585,
    342586,263204,263205,263206,183824,183825,183826,104444,26323,27583,28843,30103,31363,32623,33883,35143,36403,37663,38923,40183,41443,42703,
    43963,45223,46483,47743,49003,50263,51523,52783,54043,55303,56563,57823,59083,60343,61603,62863,380384,380385,380386,301004,301005,301006,
    221624,221625,221626,142244,142245,142246,62864,62866,62867,64123,65383,382904,382905,382906,303524,303525,303526,224144,224145,224146,144764,144765,
    144766,65384,66643,67903,69163,70423,72943,74203,391724,391725,391726,312344,312345,312346,232964,232965,232966,153584,153585,153586,74204,74206,
    74207,75463,76723,77983,79243,1129,1163,2423,3683,4943,6203,7463,8723,9983,11243,12503,13763,15023,16283,17543,18803,20063,
    21323,22583,23843,25103,342624,342625,342626,263244,263245,263246,183864,183865,183866,104484,26363,27623,28883,30143,31403,32663,33923,35183,
    36443,37703,38963,40223,41483,42743,44003,45263,46523,47783,49043,50303,51563,52823,54083,55343,56603,57863,59123,60383,61643,62903,
    64163,65423,382944,382945,382946,303564,303565,303566,224184,224185,224186,144804,66683,67943,69203,70463,71723,72983,75503,76763,78023,79283,
    1169,53,1313,3833,5093,6353,7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,
    27773,29033,30293,31553,32813,34073,35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,
    55493,56753,58013,59273,60533,61793,63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,93,1353,
    2613,3873,6393,7653,8913,10173,11433,12693,13953,15213,16473,17733,18993,20253,21513,22773,24033,25293,26553,27813,29073,30333,
    31593,32853,34113,35373,36633,37893,39153,40413,41673,42933,44193,45453,46713,47973,49233,50493,51753,53013,54273,55533,56793,58053,
    59313,60573,61833,63093,64353,65613,66873,68133,69393,70653,71913,73173,74433,75693,76953,78213,99,333,1593,2853,4113,5373,
    6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,26793,28053,29313,30573,31833,33093,34353,
    35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,54513,55773,57033,58293,59553,60813,62073,
    63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,373,1633,2893,4153,5413,6673,7933,9193,
    10453,11713,12973,14233,15493,16753,18013,19273,20533,21793,24313,25573,26833,28093,29353,30613,31873,33133,34393,35653,36913,38173,
    39433,40693,41953,43213,44473,45733,46993,48253,49513,50773,52033,53293,54553,55813,57073,58333,59593,60853,62113,63373,64633,65893,
    67153,68413,69673,70933,72193,73453,74713,75973,77233,78493,379,413,1673,2933,4193,5453,6713,7973,9233,10493,11753,13013,
    14273,15533,16793,18053,19313,20573,21833,23093,24353,26873,28133,29393,30653,31913,33173,34433,35693,36953,38213,39473,40733,41993,
    43253,44513,45773,47033,48293,49553,50813,52073,53333,54593,55853,57113,58373,59633,60893,62153,63413,64673,65933,67193,68453,69713,
    70973,72233,73493,74753,76013,77273,78533,419,453,1713,2973,4233,5493,6753,8013,9273,10533,11793,13053,14313,15573,16833,
    18093,19353,20613,21873,23133,24393,25653,26913,29433,30693,31953,33213,34473,35733,36993,38253,39513,40773,42033,43293,44553,45813,
    47073,48333,49593,50853,52113,53373,54633,55893,57153,58413,59673,60933,62193,63453,64713,65973,67233,68493,69753,71013,72273,73533,
    74793,76053,77313,78573,459,653,1913,3173,4433,5693,6953,8213,9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,
    22073,23333,24593,25853,27113,28373,29633,30893,32153,33413,34673,35933,37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,
    51053,52313,53573,54833,56093,57353,58613,59873,61133,62393,63653,64913,66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,
    78773,659,693,1953,3213,4473,5733,6993,8253,9513,10773,12033,13293,14553,15813,17073,18333,19593,20853,22113,23373,24633,
    25893,27153,28413,29673,30933,32193,33453,34713,35973,37233,38493,39753,41013,42273,44793,46053,47313,48573,49833,51093,52353,53613,
    54873,56133,57393,58653,59913,61173,62433,63693,64953,66213,67473,68733,69993,71253,72513,73773,75033,76293,77553,78813,699,733,
    1993,3253,4513,5773,7033,8293,9553,10813,12073,13333,14593,15853,17113,18373,19633,20893,22153,23413,24673,25933,27193,28453,
    29713,30973,32233,33493,34753,36013,37273,38533,39793,41053,42313,43573,44833,47353,48613,49873,51133,52393,53653,54913,56173,57433,
    58693,59953,61213,62473,63733,64993,66253,67513,68773,70033,71293,72553,73813,75073,76333,77593,78853,739,973,2233,3493,4753,
    6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,23653,24913,26173,27433,28693,29953,31213,32473,
    33733,34993,36253,37513,38773,40033,41293,42553,43813,45073,46333,47593,48853,50113,51373,52633,53893,55153,56413,57673,58933,60193,
    62713,63973,65233,66493,67753,69013,70273,71533,72793,74053,75313,76573,77833,79093,979,1013,2273,3533,4793,6053,7313,8573,
    9833,11093,12353,13613,14873,16133,17393,18653,19913,21173,22433,23693,24953,26213,27473,28733,29993,31253,32513,33773,35033,36293,
    37553,38813,40073,41333,42593,43853,45113,46373,47633,48893,50153,51413,52673,53933,55193,56453,57713,58973,60233,61493,62753,65273,
    66533,67793,69053,70313,71573,72833,74093,75353,76613,77873,79133,1019 ]

theorem blocks_checked :
    Core.sub (Core.ordered layout) ordered = true ∧
    Core.sub (Core.saturation layout) saturation = true := by decide +kernel

theorem short : ((weak ++ gains).all fun c => c.all fun l => decide (l.1 < 60501)) = true := by
  decide +kernel

theorem free : ((arithmetic ++ connected).all fun c => c.all fun l => Core.freeSlot layout l.1) = true := by
  decide +kernel

theorem small : (arithmetic.all fun c => c.all fun l => decide (l.1 < layout.first)) = true := by
  decide +kernel

theorem tree_checked : Core.Tree.check layout treeHints connected = true := by decide +kernel

theorem portfolio_checked : MultiPortfolio1697.covers layout.proper portfolios = true := by
  decide +kernel

theorem join_rest {v : Nat → Prop} (graph : All v (weak ++ gains))
    (ord : All v ordered) (sat : All v saturation)
    (h : All v (arithmetic ++ connected)) (ps : All v portfolios) : All v raw := by
  obtain ⟨w,g⟩ := Core.split_all graph
  obtain ⟨ar,conn⟩ := Core.split_all h
  unfold arithmetic at ar
  obtain ⟨cr,ar⟩ := Core.split_all ar
  obtain ⟨wa,ar⟩ := Core.split_all ar
  obtain ⟨col,inc⟩ := Core.split_all ar
  exact assemble w cr wa col inc g ord conn sat ps

theorem required_of_arithmetic {t : MinorLinks.Dictionary}
    (arith : Core.Arithmetic (0x7a3c62110,0x580c02010) t arithmetic) :
    WallInput.Required (0x7a3c62110,0x580c02010) :=
  MultiPortfolio1697.required layout graph_sound gains_sound short
    blocks_checked.1 blocks_checked.2 free small tree_checked portfolio_checked
    join_rest arith impossible

open Lean Elab Command in
run_cmd do
  for decl in #[``blocks_checked,``short,``free,``small,``tree_checked,``portfolio_checked,``join_rest,``required_of_arithmetic] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section MultiCramer1697
-- Generated by generate.py from the portfolio core at 1697 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1697
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x7a3c62110,0x580c02010)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x92231b487c6291b38a480cd19143f9479d4090d468472daf8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92a32d48fc7492339c488ce391c40b481d5291547a47adc1929a9848f3df922b0748844e91bb764814bd906cc346c60a92920348eb4a922272487bb991b2e1480c28914350479c978ff49d464de492896e48e2b59219dd48732491aa4c4803938bffef425936913abb479402905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x92ad1449065b923d834896ca91cdf2482739915e6147b7a8929bea48f53191bcc848160f914d3747a67e90dda64736ed92c62a491f7192bd954916dc924e0448a74b92b500490e4792456f489eb691d5de482f258c2b814284c892ac6b4905b2923cda48962191cd494826908c22ec427c33915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd473644906d6c46c6b39292ac48ebf3
        else
          if p < 3 then
            0x92b7a44910eb92481348a15a91d8824831c992c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e292a52848fe6f91c606481f4d91567547afbc90e6e447402b92c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce
          else
            0x8c2b8e4284d592ac784905bf923ce748962e91cd5648269d8c22f9427c40915dc547b70c92a3e348fd2a923452488d998c89f542e33c91c4c1481e0891553047ae7790e59f473ee6929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a473651906d7946c6c09292b948ec00922328487c6f8c78cb42d21291b397480cde914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef
      else
        if p < 6 then
          if p < 5 then
            0x91d73d48308492adca490711923e3948978091cea84827ef92a53548fe7c9235a4488eeb91c613481f5a91568247afc990e6f147403892c6e049202792be4b491792924eba48a8018ca45d42fda492b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b5929bf748f53e922c664885ad91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a7588ca3b442fcfb92b50d490e5492457c489ec391d5eb482f32
          else
            0x915e7b47b7c2929c0448f54b922c734885ba914d5147a6988ba2f441fc3b90ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa592c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d692c83249217992bf9d4918e492500c48a9538ca5af42fef692b70849104f92477748a0be91d7e648312d92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a015
        else
          if p < 7 then
            0x8c949242edd991cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a0228c9c7e42f5c591d74a4830918c2ced42863492add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe899235b1488ef891568f47afd68bac3242057990e6fe47404592c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f798c9bd542f51c91d6a1482fe88c2c4442858b92ad2e490675923d9d4896e48c934042ec8791ce0c482753
          else
            0x924f7d48a8c492b679490fc09246e848a02f91d75748309e8c2cfa42864192ade449072b923e5348979a91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be49110592482d48a17491d89c4831e38c2e3f42878692c83f49218692bfaa4918f192501948a96092b71549105c92478448a0cb8c9d2742f66e91d7f348313a8c2d964286dd92ae804907c7923eef489836
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x8ca72843006f92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d4831548c2db04286f792ae9a4907e1923f0948985091cf784828bf915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf8ca71b43006292c8f549223c92c0604919a79250cf48aa168ca67242ffb992b7cb49111292483a48a18191d8a94831f092c7a34920ea92bf0e491855
          else
            0x929b4f48f496922bbe48850591bc2d4815748667733cc0ba906d7a46c6c19292ba48ec01922329487c7091b398480cdf914407479d4e9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa308ca68c42ffd392b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc
        else
          if p < 11 then
            0x924f6448a8ab8ca50742fe4e92a53648fe7d9235a5488eec91c614481f5b92c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc92a48d48fdd49234fc488e4391c56b481eb29155da47af21929bf848f53f922c674885ae91bcd648161d906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec491d5ec482f338681323cda7992a3e448fd2b923453488d9a91c4c2481e098c1a654273ac91553147ae78
          else
            0x924ec848a80f92b5c4490f0b924633489f7a91d6a2482fe992ad2f490676923d9e4896e591ce0d482754915e7c47b7c392a49a48fde1923509488e5091c578481ebf9155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92c78a4920d192bef549183c
      else
        if p < 14 then
          if p < 13 then
            0x8683e33cdd2a92c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b8c2d974286de92ae814907c8923ef048983791cf5f4828a68c2502427e49915fce47b91592c7974920de92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a02391d74b4830928682913cdbd892add849071f923e4748978e91ceb64827fd8679fc3cd34392a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0
          else
            0x92b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3915fdb47b92292c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a03091d75848309f92ade549072c923e5448979b91cec348280a92a55048fe9791c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a17591d89d4831e4
        else
          if p < 15 then
            0x91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b59250dd48aa248ca68042ffc792c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c092ca4849238f92c99f4922e692c10a491a5192517948aac092c8f649223d92c0614919a89250d048aa1792b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e
          else
            0x91d6a3482fea92ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde292350a488e518c8aad42e3f491c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc91bce448162b914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa3192b7e649112d92485548a19c
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92b71749105e92478648a0cd91d7f548313c8c2d984286df92ae824907c9923ef148983891cf604828a78c2503427e4a915fcf47b91692c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a02491d74c4830938682923cdbd992add9490720923e4848978f91ceb74827fe8679fd3cd34492a54448fe8b9235b3488efa91c622481f6991569147afd890e70047404792c6ef49203692be5a4917a1924ec948a8108ca46c42fdb392b5c5490f0c924634489f7b
          else
            0x915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b92a55148fe989235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a17691d89e4831e58683e43cdd2b92c84149218892bfac4918f392501b48a9628ca5be42ff05
        else
          if p < 19 then
            0x92c06f4919b69250de48aa258ca68142ffc892c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c192ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18391d8ab4831f292c84e49219592bfb949190092502848a96f8ca5cb42ff1292b72449106b92479348a0da91d80248314992ae8f4907d6923efe48984591cf6d4828b4
          else
            0x8c2cfd42864492ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f0891569f47afe68bac4242058990e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c92ca5649239d92c9ad4922f492c118491a5f92518748aace8ca72a43007192c90449224b
      else
        if p < 22 then
          if p < 21 then
            0x92ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a18491d8ac4831f392c84f49219692bfba49190192502948a97092b72549106c92479448a0db8c9d3742f67e91d80348314a8c2da64286ed92ae904907d7923eff4898468c94a242ede991cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a0328c9c8e42f5d591d75a4830a1
          else
            0x92c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d8c2e694287b092ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a19191d8b94832008683ff3cdd4692c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e88c9d4442f68b91d8104831578c2db34286fa92ae9d4907e4923f0c48985391cf7b4828c2915fea47b931
        else
          if p < 23 then
            0x92c11a491a6192518948aad08ca72c43007392c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d8114831588c2db44286fb92ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c912492259
          else
            0x9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea92ca654923ac92c9bc49230392c127491a6e92519648aadd8ca73943008092c91349225a92c07e4919c59250ed48aa348ca69042ffd792b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f6
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x411c56301d3f74199b42d2058c092d85ef3f369e298b2a0b3bd8f57fd55130843b8a4ae929fabc8c9a698c2ad886807b42e2868c19ae3cc89842036480556342d9f1426a60411bad7f6dac42d15c3cb76e41f23a8044398a4a4086559241e9a53c3f483694eb410a838506df35b5c979b2258a41ab7eecf16dedda8427bd34d6a778d30392ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c
          else
            0x7fd55e30844840a43d84a0992fa5268ca64b42f6fd42876c3cdd0f8ca5a28c9d0d4286c386831f42edbf8c24e73cd3d1420e9d80609c8ca4f98c9c648c2cd342ed16427d853cd3284274f042055f80575e8b3c873641148ca4508c9bbb8681cd42ec6d8c23953cd27f420d4b805f4a8c126b8ba2da418c907fde8f42fcee3cda6b42ebc486788f420ca23c624536b7e842e32f8c1a5742040d86006936af538b3b353bea1f7fe67b30956542da9a426b098ba231804d77418be73be18a36372d
        else
          if p < 27 then
            0x42edcc8c24f43cd3de420eaa8060a942fe4d42f5b84286273cdbca42ed23427d9242e48e8c1bb63ccaa08bac2536b0b28b3c9436412142f50f8c2c373cdb2142ec7a3cd28c420d58805f578c8209426bbf86681b41fc2e804e2d418c9d42f46686813186789c420caf3c625236b7f54273ab8670078baad33c59bd8056198b3b423bea2c7fe6883095728c81608c11cf3cc0b941fb853c512836a6cb418bf436373a8ac31c3b720679c4057419a8426281865edd8b99a93c48938044ef3bd902
          else
            0x35bf1579bb713af9e1354f8442f73e8c2e663cdd5042ffc642f7314287a042ff1d42f6883cdc9a8c94ac427e62867abe420ed18060d042f7243cdd368ca5208c9c8b86829d42ed3d8c24653cd34f8bb4d48683e28ca5bc8683398c25013cd3eb420eb7860b1336b9fd42fe5a3cdbd742ed30427d9f8679fb8bb4c780600d42e49b8601d58b3ca13beb8b7a3d8a8ca46a8681e78c23af3cd2998609c136b8ab8c82163c51de418caa8589068ca70142f70a4287793cdd1c42f6618c2d893cdc73
      else
        if p < 30 then
          if p < 29 then
            0x8c1bc442057a36b0c08b3ca28592457fe7e842fdb28c9bd68c2c453cdb2f42ec88427cf78679533c630936b8ac8c8aac4274623c5a748056d041954085919c3640867a3ce242db5e426bcd85f898804e3b3be24e3637f18ac3d32a73a68c9d1b8c2d8a86832d8c8b488c1bb742fda58c9bc98c2c388681db8c8a9f8670b18bab7d36b00a42db51426bc03cc1638ac3c68c9b208c2b8f3cc94f8baad486007780561a42daa8426b178ac31d7f6e638c78cc8c093b3cb82585ef4d8044f085102b
          else
            0x4204d286012e36b01885919d3640877a3ce38c82188c12873cc1713c51e036a7833be24f3637f2411d1b851977301e0442ffd48c9df88c2e6786840a8ca5d78c9d428c2db142edf4427e633cd4068ca71c42ffba8c9dde8c2e4d8683f08ca5ca8c9d3586834742ede78c250f3cd3f9420ec58060c442fe6842f5d34286423cdbe58c93f78c2466867a094275184205878b3caf36413c8c9dd18c2e4042ff043cdc8142edda867aa5420eb83c645b36b9fe42f5c64286358c93ea8c24598c8b55
        else
          if p < 31 then
            0x8c9df98c2e6886840b42ff1f42f68a4286f93cdc9c42edf5427e6443006442ffbb8c9ddf8c2e4e8683f142f67d8c2da53cdc8f42ede83cd3fa420ec68060c58ca5228c9c8d8c2cfc86829f8c93f88c2467867a0a42e4aa8c1bd23ccabc8bac4136b0ce8b3cb08c9dd28c2e4142f67086833b867aa6420eb93c645c36b9ff8c9c808c2cef8c93eb8c245a42e49d42750c8671688bac348601d780577a8b3ca37fe7e942f51e42858d8681e942ec89427cf88679543c630a36b8ad8c1b1c3cca06
          else
            0x8ca6918c9dfc8c2e6b43008d8c9dfb86840d42ffca42f7354287a43cdd478ca5da8c9d4586835742edf78c251f3cd4098bb58e3cdd5342f7344287a342ff203cdc9d42edf6427e65867ac18bb58d8060d38c9de08c2e4f3cdd398ca5cc8683498c25113cd3fb860b2336ba0d8ca5238682a08c93f98c24683cd3523c63c136b96442e4ab8601e58b3cb13beb9b43007e

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62532 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62532 < id) : table id = none := by
  rw [table,ite_eq_right (by omega)]

theorem free (s : Fin 64) : table (833 + s.val) = none := by
  exact outside _ (by omega)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``outside, ``free] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1697

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1697 (table)
open MinorIncidence (atomTruth speciesAt faceAt negativeAt)
open MinorSigns (Columns strict basisColumns value)
open ProfileARowCertificates (maskFace)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open Trace414 (Opposed position)
abbrev Low := Trace414.Low

def opposite (a b : Nat) : Bool :=
  match table a, table b with
  | some d, some e => Opposed d e
  | _, _ => false

def sameSlot (a b : Nat) : Bool :=
  decide (1 ≤ a ∧ a ≤ 768) && match table b with
  | some d => MinorLinks.fits (Trace414.numerator a) (negativeAt a) (position (Trace414.numerator a)) d
  | none => false

def cramerCheck : List Literal → Bool
  | [(a,false),(b,false)] => opposite a b
  | [(a,false),(b,true)] => sameSlot a b
  | [(a,true),(b,false)] => sameSlot a b
  | _ => false

variable {v : Nat → Prop} {B : Interaction} {r : State}

theorem different (h : MinorLinks.Binds table v B r) {a b : Nat}
    (ok : opposite a b = true) : v a → ¬ v b := by
  intro va vb
  unfold opposite at ok
  split at ok
  · rename_i d e hd he
    simp only [Opposed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : d.columns = e.columns := funext ok.1
    have x := (h a d hd).mp va
    have y := (h b e he).mp vb
    rw [eq] at x
    have ne := ok.2
    cases ha : d.negative <;> cases hb : e.negative <;>
      simp [ha,hb,strict] at ne x y
    · exact x.not_gt y
    · exact y.not_gt x
  · contradiction

theorem agree (h : MinorLinks.Binds table v B r) (low : Low v B r) {a b : Nat}
    (ok : sameSlot a b = true) : v a ↔ v b := by
  simp only [sameSlot,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lo,hi⟩,ok⟩ := ok
  split at ok
  · rename_i d hd
    exact (low a lo hi).trans ((h b d hd).trans
      (MinorLinks.fits_strict B r _ _ _ d ok)).symm
  · contradiction

theorem cramer_checked : cramer.length = 194 ∧ cramer.all cramerCheck = true :=
  by decide +kernel

theorem cramer_sound (h : MinorLinks.Binds table v B r) (low : Low v B r) :
    All v cramer := by
  intro c hc
  have ok := List.all_eq_true.mp cramer_checked.2 c hc
  unfold cramerCheck at ok
  split at ok
  · rename_i a b
    by_cases x : v a
    · exact ⟨(b,false),by simp, different h ok x⟩
    · exact ⟨(a,false),by simp,x⟩
  · rename_i a b
    by_cases x : v a
    · exact ⟨(b,true),by simp,(agree h low ok).mp x⟩
    · exact ⟨(a,false),by simp,x⟩
  · rename_i a b
    by_cases x : v b
    · exact ⟨(a,true),by simp,(agree h low ok).mpr x⟩
    · exact ⟨(b,false),by simp,x⟩
  · contradiction

open Lean Elab Command in
run_cmd do
  for decl in #[``different,``agree,``cramer_checked,``cramer_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section WallGroup1697
-- Generated by generate.py from 1697 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1697

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1697
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1697 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4306 through 4336.
def bundle0 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60517,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60517,false)]⟩,
   ⟨2,[(835,false),(60517,false)]⟩,
   ⟨3,[(836,false),(60517,false)]⟩,
   ⟨4,[(837,false),(60517,false)]⟩,
   ⟨5,[(838,false),(60517,false)]⟩,
   ⟨6,[(839,false),(60517,false)]⟩,
   ⟨7,[(840,false),(60517,false)]⟩,
   ⟨16,[(849,false),(60517,false)]⟩,
   ⟨17,[(850,false),(60517,false)]⟩,
   ⟨18,[(851,false),(60517,false)]⟩,
   ⟨19,[(852,false),(60517,false)]⟩,
   ⟨20,[(853,false),(60517,false)]⟩,
   ⟨21,[(854,false),(60517,false)]⟩,
   ⟨22,[(855,false),(60517,false)]⟩,
   ⟨23,[(856,false),(60517,false)]⟩,
   ⟨32,[(865,false),(60517,false)]⟩,
   ⟨33,[(866,false),(60517,false)]⟩,
   ⟨34,[(867,false),(60517,false)]⟩,
   ⟨35,[(868,false),(60517,false)]⟩,
   ⟨36,[(869,false),(60517,false)]⟩,
   ⟨37,[(870,false),(60517,false)]⟩,
   ⟨38,[(871,false),(60517,false)]⟩,
   ⟨39,[(872,false),(60517,false)]⟩,
   ⟨48,[(881,false),(60517,false)]⟩,
   ⟨49,[(882,false),(60517,false)]⟩,
   ⟨50,[(883,false),(60517,false)]⟩,
   ⟨51,[(884,false),(60517,false)]⟩,
   ⟨52,[(885,false),(60517,false)]⟩,
   ⟨53,[(886,false),(60517,false)]⟩,
   ⟨54,[(887,false),(60517,false)]⟩,
   ⟨55,[(888,false),(60517,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4337 through 4345.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,9],true,5), ⟨60522,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨9,[(842,false),(60522,false)]⟩,
   ⟨10,[(843,false),(60522,false)]⟩,
   ⟨11,[(844,false),(60522,false)]⟩,
   ⟨12,[(845,false),(60522,false)]⟩,
   ⟨13,[(846,false),(60522,false)]⟩,
   ⟨14,[(847,false),(60522,false)]⟩,
   ⟨15,[(848,false),(60522,false)]⟩,
   ⟨28,[(861,false),(60522,false)]⟩,
   ⟨29,[(862,false),(60522,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4346 through 4346.
def bundle2 : Bundle :=
  ⟨(![0,1,2,5,10],true,3), ⟨60532,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨38,[(871,false),(60532,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4347 through 4348.
def bundle3 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60556,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩]⟩

def rows3 : List Row :=
  [⟨51,[(884,false),(60556,false),(62089,true)]⟩,
   ⟨56,[(889,false),(60556,false),(62089,true)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4349 through 4349.
def bundle4 : Bundle :=
  ⟨(![0,1,3,5,11],false,2), ⟨60577,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨17,[(850,false),(60577,false),(62062,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4350 through 4356.
def bundle5 : Bundle :=
  ⟨(![0,1,3,10,11],true,2), ⟨60612,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,4,5,3]⟩,⟨62107,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨48,[(881,false),(60612,false)]⟩,
   ⟨49,[(882,false),(60612,false)]⟩,
   ⟨50,[(883,false),(60612,false)]⟩,
   ⟨51,[(884,false),(60612,false)]⟩,
   ⟨56,[(889,false),(60612,false)]⟩,
   ⟨57,[(890,false),(60612,false)]⟩,
   ⟨58,[(891,false),(60612,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4357 through 4358.
def bundle6 : Bundle :=
  ⟨(![0,3,4,5,8],true,1), ⟨60878,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62160,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60876,![0,1,2,3,4,5]⟩]⟩

def rows6 : List Row :=
  [⟨21,[(854,false),(60878,false),(60876,true)]⟩,
   ⟨44,[(877,false),(60878,false),(60876,true)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4359 through 4360.
def bundle7 : Bundle :=
  ⟨(![0,3,4,5,11],true,1), ⟨60882,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62089,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨60875,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨21,[(854,false),(60882,false),(62089,false),(60875,true)]⟩,
   ⟨44,[(877,false),(60882,false),(62089,false),(60875,true)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4361 through 4361.
def bundle8 : Bundle :=
  ⟨(![0,3,6,8,10],true,1), ⟨60960,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62113,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62188,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60958,![0,1,2,3,4,5]⟩]⟩

def rows8 : List Row :=
  [⟨60,[(893,false),(60960,false),(62113,false),(60958,true)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4362 through 4362.
def bundle9 : Bundle :=
  ⟨(![0,3,8,10,11],true,1), ⟨60992,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60897,![0,1,3,4,5,2]⟩,⟨60931,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60898,![0,1,3,4,5,2]⟩,⟨60932,![0,1,3,4,5,2]⟩],
   ![⟨60957,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60986,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨60,[(893,false),(60992,false),(60897,true),(60931,true),(60957,true),(60986,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4363 through 4391.
def bundle10 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61120,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨2,[(835,false),(61120,false)]⟩,
   ⟨4,[(837,false),(61120,false)]⟩,
   ⟨6,[(839,false),(61120,false)]⟩,
   ⟨8,[(841,false),(61120,false)]⟩,
   ⟨10,[(843,false),(61120,false)]⟩,
   ⟨12,[(845,false),(61120,false)]⟩,
   ⟨14,[(847,false),(61120,false)]⟩,
   ⟨16,[(849,false),(61120,false)]⟩,
   ⟨18,[(851,false),(61120,false)]⟩,
   ⟨20,[(853,false),(61120,false)]⟩,
   ⟨22,[(855,false),(61120,false)]⟩,
   ⟨24,[(857,false),(61120,false)]⟩,
   ⟨26,[(859,false),(61120,false)]⟩,
   ⟨28,[(861,false),(61120,false)]⟩,
   ⟨30,[(863,false),(61120,false)]⟩,
   ⟨32,[(865,false),(61120,false)]⟩,
   ⟨34,[(867,false),(61120,false)]⟩,
   ⟨36,[(869,false),(61120,false)]⟩,
   ⟨38,[(871,false),(61120,false)]⟩,
   ⟨40,[(873,false),(61120,false)]⟩,
   ⟨42,[(875,false),(61120,false)]⟩,
   ⟨44,[(877,false),(61120,false)]⟩,
   ⟨46,[(879,false),(61120,false)]⟩,
   ⟨48,[(881,false),(61120,false)]⟩,
   ⟨50,[(883,false),(61120,false)]⟩,
   ⟨54,[(887,false),(61120,false)]⟩,
   ⟨56,[(889,false),(61120,false)]⟩,
   ⟨58,[(891,false),(61120,false)]⟩,
   ⟨60,[(893,false),(61120,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4392 through 4401.
def bundle11 : Bundle :=
  ⟨(![1,3,4,8,11],true,0), ⟨61266,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨2,[(835,false),(61266,false)]⟩,
   ⟨6,[(839,false),(61266,false)]⟩,
   ⟨16,[(849,false),(61266,false)]⟩,
   ⟨18,[(851,false),(61266,false)]⟩,
   ⟨44,[(877,false),(61266,false)]⟩,
   ⟨46,[(879,false),(61266,false)]⟩,
   ⟨48,[(881,false),(61266,false)]⟩,
   ⟨50,[(883,false),(61266,false)]⟩,
   ⟨52,[(885,false),(61266,false)]⟩,
   ⟨54,[(887,false),(61266,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4402 through 4417.
def bundle12 : Bundle :=
  ⟨(![1,5,6,8,10],false,3), ⟨61431,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨22,[(855,false),(61431,false)]⟩,
   ⟨23,[(856,false),(61431,false)]⟩,
   ⟨32,[(865,false),(61431,false)]⟩,
   ⟨33,[(866,false),(61431,false)]⟩,
   ⟨34,[(867,false),(61431,false)]⟩,
   ⟨35,[(868,false),(61431,false)]⟩,
   ⟨36,[(869,false),(61431,false)]⟩,
   ⟨37,[(870,false),(61431,false)]⟩,
   ⟨38,[(871,false),(61431,false)]⟩,
   ⟨39,[(872,false),(61431,false)]⟩,
   ⟨48,[(881,false),(61431,false)]⟩,
   ⟨49,[(882,false),(61431,false)]⟩,
   ⟨50,[(883,false),(61431,false)]⟩,
   ⟨51,[(884,false),(61431,false)]⟩,
   ⟨52,[(885,false),(61431,false)]⟩,
   ⟨53,[(886,false),(61431,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4418 through 4418.
def bundle13 : Bundle :=
  ⟨(![2,5,6,7,10],true,3), ⟨61696,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨19,[(852,false),(61696,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4419 through 4429.
def bundle14 : Bundle :=
  ⟨(![3,4,7,8,11],true,0), ⟨61826,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨20,[(853,false),(61826,false)]⟩,
   ⟨36,[(869,false),(61826,false)]⟩,
   ⟨40,[(873,false),(61826,false)]⟩,
   ⟨42,[(875,false),(61826,false)]⟩,
   ⟨44,[(877,false),(61826,false)]⟩,
   ⟨46,[(879,false),(61826,false)]⟩,
   ⟨48,[(881,false),(61826,false)]⟩,
   ⟨50,[(883,false),(61826,false)]⟩,
   ⟨52,[(885,false),(61826,false)]⟩,
   ⟨54,[(887,false),(61826,false)]⟩,
   ⟨56,[(889,false),(61826,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1697

-- cert31 section WallGroups1697
-- Generated by generate.py from 1697 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1697

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1697
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1697 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := ((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
    (decoded1 diag fit bound active))
    (decoded2 diag fit bound active))
    (decoded3 diag fit bound active))
    (decoded4 diag fit bound active))
    (decoded5 diag fit bound active))
    (decoded6 diag fit bound active))
    (decoded7 diag fit bound active))
    (decoded8 diag fit bound active))
    (decoded9 diag fit bound active))
    (decoded10 diag fit bound active))
    (decoded11 diag fit bound active))
    (decoded12 diag fit bound active))
    (decoded13 diag fit bound active))
    (decoded14 diag fit bound active))

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1697.free] at h
  exact active s h

theorem rows_length : rows.length = 124 := by decide +kernel

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``rows_sound, ``rows_direct, ``rows_length] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1697

-- cert31 section MinorProducts1697
-- Generated by generate.py from 1697 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,114 product atoms used by the optional
point-1697 core. A second packed table selects 1,123 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1697
open Maths.Counterexample
open MinorDictionary1697 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 98053 then
    if x < 91407 then
      if x < 69888 then
        if x < 67327 then
          0xf26bedcc106f90000edcb106f6f26aedcc106f40000000010605f289f2d0106020000f30f1056df26a00001056a0000ed7b10569f26ded7c10566f26ced7c1055ef288ec870fcdd0000ec880fcdaf26beca20f839f26beca10f8370000eca10f8360000eca20f82cf269eca10f82bf26eec940f8200000ec930f81ff289ec610f81c0000ec620f81bf26bec9c0f7990000ec9b0f7960000ec6e0f5edf26eec6d0f5eaf277ec640f5e9f277ec630f5e70000ec630f5e6f26bec760f5e50000ec750f5e2f26aec650f4c40000ec660f4c3
        else
          0xecd9110fff288ed7a110fd0000ee4b11081f26aee4c1107ef269ee0710d79f2d0ecbe10d740000ecbd10d73f288ed5a10d71f26bee0310d35f26aee0310d300000ee0410d2ff26dede110d2c0000ede210d2b0000ede110d21f26cede110d20f26cede210d1ef269edfd10c7d0000edfe10c7a0000ecb610c79f2d0ecb510c760000000010b5df26af32c10b5a0000edd110969f26eedd110968f26eedd2109660000ed3c10965f289ed3c10964f289ed3b109620000eca210961f2d2eca11095e0000ed2810700f288ed27106ff
      else
        if x < 72181 then
          0xf26dee6d119f20000ee98119d0f26bee97119cf0000ed1e119ccf2d1ed1d119cbf26bee93119730000ee9411971f26aee931196e0000ee681196df26dee671196af26cee671195ef26aee92119440000ee9111943f26dee66119400000ee651193ff26bee901191d0000ee8f1191af2d1ed18119190000ed1711916f26a0000118b80000f34d118b7f26dee60118b40000ee5f118b3f26cee60118a8f26a0000116b40000f349116b30000ee521144df26dee511144af26aee51111080000ee5211107f269ee5111105f2d0ecda11100
        else
          0xf352ee991650d0000f21616018f26bf215160170000efeb16014f2d1efec16013f352ee6d16011f269f215160030000efeb16001f2d0efec15ffef26bf20e15f690000f20d15f66f2d1efe515f650000efe615f62f352ee6615f5ff26cf0fc146dc0000f0fb146dbf26cf0f4145f80000f0f3145f7f26b0000138cd0000f3e7138caf352ed4b138c9f352ed4c138c70000ed4c138c60000f3e6137dcf2690000137db0000ef5712779f26cef58127760000ef0911ff5f26cef0a11ff20000ee9a119f9f26aee99119f60000ee6e119f5
    else
      if x < 96260 then
        if x < 93139 then
          0x1ef26e16bc8019e000016bc70006f26e16bb00186000016baf0249f26916a7500c9000016a720197f26b169fd00170000169fa0191f26b169f900110000169f6018bf26b169f5000b0000169f20185f26b169f100050000169ee0195f269169bd00150000169ba018ff269169b9000ff269169b8018f0000169b7000f0000169b60189f269169b500090000169b20183f269169b100030000169aef269f24d168050000f24e168020000f02316801f2d0f024167fef288f131167fd0000f132167fa0000f00f16510f2d1f0101650f
        else
          0x24f00001780300cdf272177f4024d0000177f300c1f272177f002410000177ef01860000176b10006f26e176ae012a00001767802aaf27617677015100001767402d1f27117673012400001767002a4f2761766f02a100001765102a1f2711764f0121f2711764e01e40000175710064f2761756e01ed000017555006df2711755201e10000175510061f2711754e0240f26e16cad00c0000016caa02cef26d16ca9014e000016ca602f5f26c16ca50175000016ca2007ef26e16c4801fe000016c47002af26e16bd401aa000016bd3
      else
        if x < 96511 then
          0x7e0000178fe0078f277178fc01f80000178fb01ecf277178f5006cf277178f401ec0000178f3006c0000178f201e6f277178f10066f277178f000660000178ee01aaf277178c9002a0000178c60024f277178c401a40000178c3019ef277178c1001ef277178c0019e0000178bf001e0000178be0192f277178b90012f277178b800120000178b6012ff2751786402af00001786302a9f27517861012900001785e02b9f2721785d013900001785a02a3f275178590123f2751785802a3000017857012300001785600cff27517804
        else
          0xfb000017f020275f27b17f0100f5000017efe00d1f27b17ed80251000017ed700c5f27b17ed00245000017ecf00fff27917ec8027f000017ec70249f27917eb500c9000017eb20243f27917eb100c3000017eae0186000017db10006f27717dae00d0000017b780250f26a17b770244000017b7100c4f26a17b6e0047000017b4c01c7f27a17b4b003b000017b4401bbf27a17b430228f2771791d00a800001791a0090f2771790c021000001790b0204f27717905008400001790201fef27717901007ef2771790001fe0000178ff
  else
    if x < 107636 then
      if x < 104825 then
        if x < 99626 then
          0x2cef27e18529014e00001852602f5f27d1852501750000185220119f27f1852002c8f27e1851d014800001851a00ddf2771841c025d00001841b00dcf26e18418025c00001841700d1f27718408025100001840700d0f26e18404025000001840300c5f277183f402450000183f300c4f26e183f002440000183ef021000001828d0090f27f1828a006600001827001e6f27f1826f00c000001822c0240f27e1822b017500001822802f5f27c182270287f27b17f0d0107000017f0a0281f27b17f090101000017f06027bf27b17f05
        else
          0x12300001997602ad000019975012df2841997202a10000199710121f2841996e00f50000199300275f27b1992f026900001992100e9f27b1991e024ff2871991d00cf00001991a02510000198fd00d1f27b198fa0072f27f1987a02e5f286197ad01650000197aa02f5f283197a901750000197a6015ff285195a402df0000195a302d1000019591015100001959002d1f2821958f0151f2821958e02a4f27619551012400001954e0213f285194990093000019496021d000019495009df28219492029ff27f1852d011f00001852a
      else
        if x < 105069 then
          0x84f28919a6c0204000019a6b0084000019a6a01fef28919a69007ef28919a6801fe000019a67007e000019a6601daf28919a45005a000019a42028a000019a41010af28819a3e01d4f28919a3d0054000019a3a01cef28919a39004e000019a3601a4f28919a0d0024000019a0a019ef28919a09001e000019a060006f289199f001860000199ef00380000199c401b8f288199c300080000199b40188f288199b302dd000019995015df2841999202d1000019991015100001999002d1f2841998f0151f2841998e02a3f28719979
        else
          0x248f28d1a47300c200001a4700242f28d1a46f006900001a19401e9f26b1a19300ddf28f19eb8025d000019eb700e8000019e840268f28e19e83010af28a19e80028a000019e7f01cdf28f19e0d004d000019e0a01fc000019e09007cf28e19e0601a3f28f19dbd0023000019dba019df28f19db9001d000019db6019c000019d79001cf28e19d76001af28a19d48019a000019d470003000019d300183f26919d2f022ef28919a9900aef28919a98022e000019a9700ae000019a960216f28919a810096000019a7e0204f28919a6d
    else
      if x < 122653 then
        if x < 118625 then
          0x15300001cf5e0139f2a11cf5002b900001cf4f0079f2a11ce1001f900001ce0f019df28f1cd61001d00001cd5e0185f28f1cd35000500001cd320183f2741cd31000300001cd2e0251f28d1c87d00d100001c87a018600001c6b50006f2971c6b20185f28d1c6b1000500001c6ae028df29b1b179010d00001b17602bcf29a1b175013c00001b17202d300001b1710153f2991b16e0245f29b1b0d500c500001b0d202a300001b0d10123f26e1b0ce00e200001a49c0262f2901a49b00dc00001a498025cf2901a49700c800001a474
        else
          0x12af2891df1a02a900001df190129f2771df16009cf2af1dd04021c00001dd030090f2ae1dc0c021000001dc0b02b900001d9e10139f2a41d9de02a200001d9d50122f2a91d9d202a100001d9d10121f2a41d9ce025d00001d95100ddf2911d94e01fe00001d8b1007ef29b1d8ae02ba00001d1d5013af2a71d1d2013900001d1d002b9f2a21d1cf0123f2751d1b002a300001d1af025a00001d15500daf2a71d152025900001d15100d9f2a21d14e02bcf2aa1cf91013c00001cf8e02a4f2aa1cf65012400001cf6202d3f2741cf61
      else
        if x < 127146 then
          0x24400001f07100c4f2901f06e011300001ed1c0293f2b61ed1b010d00001ed18028df2b61ed1700cb00001ecbc024bf2b61ecbb0129f2791ecb802a900001ecb700c500001ecb40245f2b61ecb30123f2791ecb002a300001ecaf029000001ecad0110f2b11ecaa028a00001eca9010af2b11eca60249f2791ec7500c900001ec720084f2ae1ebf4020400001ebf3002300001ebf001a3f2b61ebef0290f2b01e90d011000001e90a01d3f2b51e89d005300001e89a013c00001df8c02bcf2af1df8b0153f2ae1df8602aa00001df1d
        else
          0x2d1000023d910151000023d9002d1f2cb23d8f0151f2cb23d8e00ae000023c90022ef2c223c8f02b9000023af10139f2ca23aee02a3000023ad10123f28723ace0119000023ac00299f2b623abf010af2ce23abc028a000023abb010d000023ab0028df2b623aaf025d000023a6100ddf2b623a5e01fe0000239c1007ef2c1239be02f0f2cd238ad01700000238aa02f5f2c9238a901750000238a602bcf2aa235e1013c0000235de005000002064c01d0f2bd2064b00fb00001f104027bf2b71f1030290f2b31f0ad011000001f0aa

private def productPage1 (x : Nat) : Nat :=
  if x < 257708 then
    if x < 195711 then
      if x < 175722 then
        if x < 153785 then
          0xcf0000258b6025af2e0258b500daf2e0258b400da0000258b20240f2e6256ad00c00000256aa02cef2e4256a9014e0000256a602e5f2e2256a501650000256a202f5f2dd256a1017500002569e01aa000024e55002af2e024e520256f2da24a8d00d6000024a8a0192f2d82424500120000242420242f2d32424100c200002423e0041000023fb401c1f2d523fb30070f2d423fb001f0000023faf002a000023e5401aaf2d223e5300cf000023e50024ff2d023e4f016a000023da402eaf2cf23da30169000023da002e9f2cb23d9f
        else
          0x268f2da29f9500e8000029f92024ff30129f9100cf000029f8e02a4ed5c285710124ed5b2856e024ff2f22710500cf00002710200c1f2ea270f002410000270ef0186000026fb10006f2e026fae00f50000259b80275f2e6259b701240000259b402a4f2e5259b30152f26e259b002d20000259af026900002599d00e9f2e62599a02aff2e325999012f000025996013af2e02599400cb000025960024bf2e62595f0128f26e2595c02a800002595b012100002595802a1f2de2595702690000258bd00e9f2d2258ba024ff2e3258b9
      else
        if x < 193446 then
          0x14e00002c1ac02cef30f2c1ab016500002c1a802e5f30e2c1a70170f30b2c1a2017500002c1a002f5f3092c19f02a400002c0f50124f2e62c0f202a200002c0f10122f27f2c0ee0275f30f2bdd500f500002bdd202d200002bdd10152f27e2bdce00e9f2fa2bcd8026900002bcd700e800002bcd40268f2e52bcd300cf00002bcd0024ff30d2bccf00daf30a2bcca00c000002baac0240f30f2baab016500002baa802e5f30c2baa7017500002baa402f5f3072baa3020a00002ae71008af30a2ae6e02c8f2df2ae6d014800002ae6a
        else
          0xdc00002fc7c025cf3202fc7b010a00002fc78028af28a2fc7701ae00002fb8d002ef3202fb8a01a800002fb890028f3202fb8600f3edcc2fa52010af2892fa50028a00002fa4f008a00002f4d4020af31d2f4d300e9f31c2f4d0026900002f4cf005400002f48401d4f31d2f483011000002f4800290f2882f47f004e00002f47c01cef31d2f47b010a00002f478028af2882f47701c800002f4750048f31d2f472002400002f45401a4f31d2f45300e000002f4500260f2882f44f016500002f3ac02e5f31b2f3ab0175edae2f3a6
    else
      if x < 219957 then
        if x < 206514 then
          0x2d20000326b10152f297326ae00e9f31d325c002690000325bf00cff32c325ba00c00000323ac0240f32f323ab014e0000323a802cef32d323a701750000323a402f5f327323a3002af32c31dd401aa000031dd30263ede130bd500e3ede230bd200dceddd30ba0024ff2d830b7900cf000030b7600ee00003042c026ef3233042b00e80000304280268f3233042700300000302dc01b0f31d302db002a0000302d801aaf31d302d700e9f3212fcc8026900002fcc700e200002fc840262f3202fc83011000002fc800290f28a2fc7f
        else
          0x123f2f235b3202a2000035b310122f2a735b2e00da000035ad0025af2a735acf00cf000035ac4024ff2f235ac3014e00003592c02cef3393592b017500003592802f5f33335927026900003583500e9f3213583201fa000035791007af2a63578e02040000346ad0084f329346aa0080f2a1346a8019df31e329d9001d0000329d60299f32f3271d011900003271a02c8f32e32719014800003271602df000032715015ff32c327120275f32f326bd00f50000326ba02a4f32e326b901240000326b602d30000326b50153f2e0326b2
      else
        if x < 233353 then
          0xda000038f8600e9f34238ae80269000038ae7028a000038aa9010af2b138aa6013cee3a36e9802bcee3936e97012f000036e5c02aff2f536e5b02c8ee32365250148ee313652201010000361b00281f323361af00ffed4b361aa026900003618100e9f3233617e024fee2a3617d00cfee2a3617c00cfee293617a00d10000361500251f3233614f00cfed4c3614c024fed4b3614b02c0000035b590140f2a735b5602b9f33435b550139000035b5202b5000035b4d0135f2f235b4a02adf33435b49012d000035b4602a3000035b35
        else
          0x2f5f34e3eeab02ea00003eea1016af2cc3ee9e022a00003ed6100aaf2cc3ed5e014e00003c2ac02cef34d3c2ab016500003c2a802e5f34c3c2a7017500003c2a402f5f3473c2a300e9f33c3bddc026900003bddb00e800003bdd80268f32e3bdd700cf00003bdd4024ff34b3bdd300c000003bbac0240f34d3bbab017500003bba802f5f3453bba700e8edde397980268eddd3979700dceddd3978e001eee4c39662001cedde39660019ceddd3965f0268f32338f9900e8000038f96025cf32338f8d00dc000038f8a025af2b338f89
  else
    if x < 283924 then
      if x < 266720 then
        if x < 263503 then
          0xfb00003f97c027bf3523f97b012a00003f97802aaf3513f977025d00003f96100ddf3523f95e024500003f95100c5f3523f94e019100003f8d90011f3523f8d602d2f2cf3f6110152f2cf3f61002d200003f60f015200003f60e017500003f3ac02f5f3503f3ab02ba00003f371013af2ce3f36e02af00003f365012ff31a3f362026900003f2f500e9f3423f2f2025d00003f2e500ddf3423f2e2025a00003f2e100daf2ce3f2de02f5f34f3f12d017500003f12a0148ee2a3f0f402c8ee293f0f300e8ee293f072017500003eeac
        else
          0x1e9f360411df0069f360411de006d0000411d401edf271411d300610000411d001e1f271411cf0191f35541141001100004113e018d00004113d000df2714113a018bf35541139000b0000411360185f35541135000500004113201810000411310001f2714112e007e00004096001fef35e4095f01f800004095d0078f35e4095a007200004095801f2f35e40957006c00004095401ecf35e40953006600004095001e6f35e4094f0240f35c405ad00c00000405aa02cef35b405a9014e0000405a60084f35c40550020400004054f
      else
        if x < 279020 then
          0x2aaf371441eb026300004412900e3f36544126026200004412500e2f35c441220240f37143f2d00c0000043f2a006cf36542e9c01ec000042e9b000b000042e98018bf36c42e97012ff364423f802af0000423f702a9f364423f501290000423f200d1f35a42378025100004237701f80000422fd0078f35e422fa00720000422f801f2f35e422f700660000422f001e6f35e422ef01290000414e002a9f361414df012af362412f802aa0000412f702a90000412e101290000412e002a9f360412df0129f360412de00690000411e0
        else
          0x2dd0000455130151f2844551002d100004550f02b5f3754550d0135f3754550c02b500004550b02a9f3754550101290000454fe012df284454f402ad0000454f30121f284454f002a10000454ef01070000454c40287f36c454c300fb0000454b8027bf36c454b7021c000045439009cf3724543601f80000454050078f3724540201ec0000453f9006cf372453f602e5f3744532d016500004532a0151f2824511002d100004510f02b6f362450e501360000450e20219f37345021009900004501e00fbf372441ee012a0000441ec
    else
      if x < 331019 then
        if x < 310927 then
          0x7800004a35c01f8f3994a35b006c00004a35401ecf3994a353022ef3954951900ae000049516007ef395494e801fe0000494e700e0000046c4c0260f37e46c4b004d000046c0c01cdf38346c0b007cf38246c0801fc000046c070023000046bbc01a3f38346bbb001d000046bb8019df38346bb70022f38246b7c01a2000046b7b001cf38246b78019c000046b7702e5ef2545ead0165ef2645eaa0096ef264577402d10000457710151f2854576e00a90000456200229f2854561f0159f3754552002d900004551f015df28445514
        else
          0xd5f36a50d040255000050d0300c8000050d000248f3af50cff02ba00004e3e9013af3a24e3e602a9f3644e3d5012900004e3d20123f3644e3d002a300004e3cf0204f3994e2bd008400004e2ba01fef3994e2b9007e00004e2b6014200004ca9802c2f3a04ca97014000004ca6c02c0f39e4ca6b012800004ca5c02a8f39e4ca5b00e300004c9d80263f3854c9d7008400004c9380204f3954c93702b9f2a24c251013900004c24e02a9f3614c239012900004c236013900004bfd002b9f2a14bfcf007900004be9001f9f2a14be8f
      else
        if x < 354903 then
          0x29ff3b456a4d011f000056a4a0290000056a490110f3c356a460293f3b456a390113000056a36025df3b4569e500dd0000569e202590000569e100d9f2ca569de017000005682c02f0f3c25682b02e90000565a10169f2c85659e014200005656802c2f39f5656701d3f3b3563d900530000563d6013c000054fd402bcf39954fd30139000054fd002b9f2c154fcf0142f38d52c3402c2000052c330139000052c3002b9f3b452c2f02aa00005229d012af38a5229a02a1f3b252299012100005229600e0000050d0c0260f3af50d0b
        else
          0x130f0a65ff8802b0f0a55ff870124f0a65ff8002a4f0a55ff7f0124f0a55ff7e02a9f3f25ff75012900005ff72007200005fe7801f2f3e85fe770129f3ec5da6002a900005da5f00c000005b82c0240f3e65b82b014e00005b82802cef3e45b827016500005b82402e5f3e25b823019df3db59ae1001d000059ade013cf027574920169f2ce5749002e900005748f02a4f3a257435012400005743202a1f2ce57431012100005742e02d1000056d110151f2cb56d0e0142000056cf802c2f3a056cf70129f37556a5802a9000056a57

private def productPage2 (x : Nat) : Nat :=
  if x < 429835 then
    0x14e00006712c02cef4116712b016500006712802e5f410671270170f40d6712202aa000067081012af3e66707e02a800006707d0128f3726707a00c0000066a2c0240f41166a2b0165000066a2802e5f40e66a27020a000065e89008af40d65e86014e0000658cc02cef3de658cb01400000658c802c0f409658c70145f406658c402c50000658c30255f401630bd00d50000630ba02a800006099d0128f3646099a0121f3f06099800e9f3de6090002690000608ff00da0000608fc025af3f2608fb00e5f2f5608f802650000608f7
  else
    if x < 478238 then
      0x1e8f39e74c1d0068000074c1a02cef433741ad014e0000741aa0080f39b740180200000074017007af39b7401401fa000074013007900007401001f9f3337400f00780000720dc01f8f432720db0079000070fe801f9f32970fe700c000007092c0240f42e7092b014e00007092802cef42c7092702e5f41569c2d0165000069c2a0151edad69c1002d1edae69c0f0151edae69c0e014e0000699ac02cef415699ab0170f414699a602aa000069921012af3f06991e02a800006991d0128f3756991a0135f41468f0c02b5000068f0b
    else
      0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff0170f0277fcac02f0f0287fcab02f5eeab7fa2d0175eeac7fa2a0169eeab7fa280175eea47f7aa02c000007f4f90140f3c37f4f602b500007f4ed0135f4147f4ea026f00007f47d00eff4407f47a0240f4447cc2d00c000007cc2a00d100007a14c0251f4407a14b012ff4017a14802af00007a147014e000078dbc02cef41e78dbb0135000078db802b5f43d78db70145f43778db402c5000078db301ec000074c21006cf42e74c1e

private def productPage (x : Nat) : Nat :=
  if x < 146847 then
    productPage0 x
  else
    if x < 395511 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1a61192bb8d2fcc95bc697864ad834b9325621a599910b8d2c0c883c694e6387834a431c3a1a5098e190d278c70c069366385c349831c261a4a98e120d248c7068691862a023489314fd1a4198a758d200c538c68f4629bc34743120f1a38989030d1acc412068d06207c34653103c1a31188190d170c4070689a5ed2e344a2f68f1a1f174560d0ecba29c68705d14634322e8851a17974408d0a4ba180684c5d0bc34232e8541a10174290d068b9b30682e5cd86340e2e1c81a05970df0d020b86ec680a5c36e34022e1b319fe170d80cfe4b869c67da5bc9833ea2de4a
        else
          0x1ac89a6eb0d62cd35c46b1069ada358534d651ac11a6b08d5f0d316c6aec698a8357334c4a1ab81a6240d5b4d30f86ace69838356134bcc1aaf1a5e50d56cd2f006ab06977c355234b571aa79a5a78d530d2d2c6a9269686354334a281aa01a5130d4f4d28706a74694343534349fa1a971a20e0d4acd10686a4a679d0352233cde1a8e1998c8d464ccc586a26666223510333001a869997f0d41cccbe46a026630834fe3317a1a7c194368d3d4ca17069e4650b434ec328551a73193d08d380c9e4069ba64f1c34da327841a6b993c10d338c9d90699664ec434c83275a
      else
        if x < 3 then
          0x1b3021e948d9750f4946cb487a44365443d201b28a1e8b0d92d0f4506c9087a143633438101b1821c038d8b50e0106c5486ff43624437f81b10a1bfb8d8790dfbc6c3085e62361542f2d1b09217948d831081246c128408a36064203d1b01a101c8d801080d46bf48401635f7420041afa20ffd0d7b9078ec6bd683c6635e841e2f1af2a0f138d7890787c6bb87a92a35d93d4921ae99e8f48d740f47986b8e754ce35c43aa5f1ae09d52d8d6f8ea95c6b76754a635b53a7951ad91d3c88d6b0dd9b06b526ecc635a335fe01ad01afeb8d668d37b06b2e69bc4359434de0
        else
          0x1ba6a33e88dd2919f346e828c826373e4640b1b9c231b40dcd518d986e648c6b8372f4635a1b93231a80dc8d18d386e348c5e63717462ef1b8a231758dc391814c6e168c096370545fff1b8122ffb8dbfd17fd86de68bfe636f045feb1b75223040db9d117f86dc888bf836e1445f21b6f222f80db6d117986daa889b236d2444d51b66221be8db2510df06d8c886f236c0443581b5ea21aa8dad110c446d628861a369c43f601b4ca1fab0da4d0f7e06d2087bdc368a43dec1b43a1ef10da050f7806cfc87bac367843dd41b3aa1ee50d9bd0f4e06cd887a5c366343d2c
    else
      if x < 6 then
        if x < 5 then
          0x1c4a238e50e2211ad60710a8d69c387f46b241c3e235908e1d91ac4070e68d60c386a46b041c33a35808e1911abf470c28d5f4385846af61c2aa357a8e1491abc470928d5c0384646add1c21a356c8e1011ab58706e8d5a6383446ad21c18a35650e0ad1a97070508d4a4382246a4d1c0fa35248e0411a914701a8d486380a46a421c03a35208e0111a8f470028d47437f846a2b1bfaa35150dfc91a8886f248d25a378f469291bc4a34920de191a4686f068d23037804690e1bba234860ddc51a4246edc8d20a376b469021bb2a34068dd891a0246eb88cfba3759467d9
        else
          0x1cbda47a70e5d52315472e4918a2396f48c491cb6246228e5992306472c69182a396048c0d1caea46048e55d22f7472a8917b2395148bd11ca7245e68e52121e9c728a90f3c393f487501c9e243a68e4d921a10726690d043930486781c96a433b0e4611f4a0722a8fa3c390f47d1c1c8623e890e4191f44072068fa0c38fd47d041c7d23e7d0e3d11f22471e28f90a38eb47c711c7423e368e3891f16471be8f8aa38d947c201c6b23e0b0e3411f050719a8f81438bb479131c5c23c858e2c91c9a0715e8e4cc38a9472531c53239258e2811c790713a8e3c43897471cc
      else
        if x < 7 then
          0x1d38a66a50e9953347074c499a343a594ccbf1d2b2665b8e935332cc7494999603a474ccae1d22266558e8f9331b07476998c43a354cc5f1d192662b8e8813314c743a998963a174cb901d0a265c70e83932d8c7416996b63a084cb581d02a65a70e7fd32bdc73f8995de39f64c9701cf8263840e7b531bf873d498df839e74c6f21ceda60768e761303a4739e9816639cc4c0b01ce4a60570e719302ac737a97fe839ba4bfea1cd8a5ee60e6b92f708735097b7e39a54bdb71ccb247c40e64d23df8732091ef8398d48f721cc5247b80e61d23d98730291ec4397e48f58
        else
          0x1daf26e128ed6136e3076aa9b7143b524db811da7a6dbe8ed25368a0768c9b43c3b434da1b1da026d098ece9364e0766e9b25c3b314d92c1d9726c910eca1361ac764a9b0c63b1f4d7d91d8e26bea8ec4135e40761a9af1c3b044cfcc1d80a67e48ebf933f1475f699f843af54cf841d79267bd0eba533d2075cc99e8a3ae34cf411d702679f0eb5d33cf075a899e723ad14cf351d67267990eb2133b40758a99d8c3ac24cec31d5fa675d8eae533ae0756c99d5c3ab04ceac1d56a67510ea9d338a0754899c3c3a9e4ce1c1d4da67090ea5533744752499b9a3a744cd4c
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1e16aba868f09d5cffc7848ae7ee3c1e573f31e0dab9f58f0555bad07824add543c0c56e301e04ab7130f0195b8907806adc343bfd56df11dfd2b6f68efd15a8c077e2ad45a3beb568241df42b40d0ef8959e8077beacf2c3bdc567941decab3c50ef4d565e077a0ab2dc3bca5541f1de3aaa0b8ef11550507782aa8143bbb5146c1ddc28a310eed5451807764a28ac3baf514531dd628a258ee9944a007746a24ec3ba0512731dcea89358ee513b75077229dba43b8b4edc81dc4276e30ee093b57076fe9dab43b794ed501dbb276a70eda9392f076ce9c9743b614dc29
        else
          0x1e812e31a0f3fd718c879f8b8c523cf95c6251e79ae30e0f3c17186879dab8c223cea5c60d1e722e3038f385717fc79b6b8bf63cd85c5f31e662e2b00f325715587986b87ba3cc05c3d91e5eae1e80f2e970f387968b76503cb15bb1e1e55adcec0f2a16e7387938b3d483c9959ea21e4b2cf4a0f2416755c791ab3a9e3c8a59d4b1e43acea18f20565c3478fcb2e123c78594241e3aaca108f1bd6368c78d8b1b363c6658d7f1e31ac6bb8f175635cc78b4b1ad63c5458bf31e28ac5f58f12d6284c7890b14163c425757f1e1fababb8f0e55d5c0786caeadc3c3057511
      else
        if x < 11 then
          0x1ef635f888f7a5afc347bb4d75f83dd76bafa1eea35d780f745aebb87b96d71d83dc86b8ea1ee135c700f6fdae3787b6cd71663db36b8b01ed835c570f6b5ae2ac7b4ed6b603da46b5ae1ecf358698f66dac32c7b2ad60e63d926b06b1ec6358200f625ac0f87b0cd606a3d836b0311ebeb58080f5e9ac0387ae8d5e463d716af1b1eb5b56a18f5a1ab4ec7ac4d54103d5f6a9fe1eae354fe0f565aa7c87aa6d43483d506a19a1ea3b09720f51184b887a76ba6183d385d30a1e992e9040f4bd747f87a46ba2a63d205d14b1e8bae3aa0f45171d487a16b8e903d085c746
        else
          0x1f563a9880faa5d4c187d46ea5a23ea0752cd1f48ba7898fa39d3c2c7d10e1a503e8570d261f413868e0f9fdc34687cf8e1a223e7970d0d1f39b866b8f9c1c333c7cdae19983e6a70cc21f33b865f0f985c30807cbce183c3e5b70c151f2c386088f955c30207ca4e180c3e4970a371f23385178f90dc28b07c80e14443e3d70a201f1d3850f0f8ddc28587c62e08103e2e703fe1f15b81fe0f8a1c0fc87c4ae07e03e22703e61f0fb81f20f871c0f687c2cdd5fe3e136eaf61f06b6fd40f829b7e787c02d8da03dfe6c6c61efdb63620f7e1b1ae87be4d7e383def6bf1a
    else
      if x < 14 then
        if x < 13 then
          0x1fb646eb30fd9a3757c7ec71baae3f5d8dcfc1fad46e7d0fd5e373c07ea91b9dc3f4b8db041fa446d810fd1636bd07e7908a083f39845021f9b4227c0fcce113d87e61089d03f2d844e01f954226f0fc9210b7c7e43085ae3f1e842d31f8dc21658fc560e6007e25072ec3f0f839731f8641cb58fc1a0da247e0706d0a3f008367c1f7ec1b3d0fbea0d9c07def06cdc3ef4836601f77418020fbae0c0087dd105ff03ee582ff61f71417f60fb7e0bfa87db3016a63ed680b4a1f69c05a40fb4202cf87d8efbd803ec47deb61f60bef5a0faf9f7aa87d6af20a83eb27904a
        else
          0x20224b581101065abe0807d2d5ec403b96aec201c4b575100ca565f0805f2b2f24029923802013491bb1008248b88802f244d84014922622007486421002e43208800b218f0400290c761ffcc844a0ffda422487fe1211103fed908861ff247b2c8ff863d9547fb71eb183fd88f58a1feac7ac00ff4a3d5f87f991eae83fc98f5721fe347ab40ff0e3d5987f7b1e54e3fba8f29f1fd8c794d8feba3ca4c7f4b1ddf03fa28eef11fcfc77768fe4e379f07f211bcf43f8d8de711fc546f368fe12376307f031bb143f7e8dd801fbdc6ebf0fdd6375d07ee51bae43f6f8dd68
      else
        if x < 15 then
          0x207f511f1103e28482c81eb4240640f2a12002077d08fb103a68479c81cd423be40e3a11dc2070508e91036a8467c81af4232e40d4a11932068d08c59032e841c08191420dc40c2a104c205fd0825102e682e10816d4170440b3a0b782058505bb102aa8227c814f4112e40a1a06b3204f50355902627501c812b3a7fe40929d3fa20464bec6102265f60881072eab040809754e203ecbaa6101ea5d50880ef2ea7e40749753720374ba1c101ae5d0b880d12e85840659742220314ba0f9017e5d05c80b92e82640599740b2029cb8a0901425c4f4809b2e260404796b04
        else
          0x20e85a40110736d1fe0839568fec41c7b47ec20e25a3f5106face65483776732241b8b398820dad9cc3106cace5f0835f672f441a9b330420d3599811068eccbe08341665ec4194ac6c820c8d63631062eb1ab0830b586504182ac32120bfd618e905daabb3082e755d84416daaea820b55574f1059eaba7082c955d24415baa0b920ac5505a9054aa7fec829f53fe64143a4bc820a0525e3104ea92c50826f496244131a2f702097517b3104a289440824b44a1c4122a2500208cd12419045a891ec8227448f04110a24762086d12371041e88fc08209447dc4101a23e4

private def refPage1 (x : Nat) : Nat :=
  if x < 20 then
    if x < 18 then
      if x < 17 then
        0x217260dfd10b6f06fc085b1837dc42bdc1108215d6087f10adf043f08569821e442aec0ff12155e07f690a5afb1d085277d8e44290bec682146df63310a1efb08c85097d8364281bec1a213ddf5f9909e2fafa884c17d516425dbea822125df11a10922f88c4848b7c45a4242be22a211e5ed82108e6f6c0884677b4a64230bda4b21155ed179089ef689c843d7b1be421bbd8d7210adec579084af629c841f7b146420cbd89b21035e9c41080ef4df883fb7a5b841fabd2da20fa5e8ac107baf301083d77980441e5bcbe320f15e5ed90772f208c83b37903641d3b4804
      else
        0x21e5e45e890f2322f20878b9178c43bfc6be921de635f290edb1af8087678d7ac43a4c6a6921d0e353290e6f1a3dc87318d1de4392c68e821c7e347310e271a340870d8d19c4380c3ea021bee1f4f10dd30e3a486e3871ca4368c38a321b2e1c5010d8b0e27886bf871364353c35a021a861acf10d370d674869586b38433bc357c219c61abd10ccb0d5c0865f86adc4329c33c42193619dd10c8f0cedc86418675e431ac33ac218be19d110c470ce80861d8672c430bc33932184619c590c0b0708085ff8383c42f9c1c17217b60e0790bc30702085db8380c42e7c1bfc
    else
      if x < 19 then
        0x2265683299131f4192c8983a04c044bed025e225c67fb0912d73fd74895f9fe7a44accff39225367f989128f3fcb489359fe524497cff25224a67f92112473fc8489179fe084488cfefa223ce7f6e911db3fb6488e19fda2446dcfecd2233e7f26111933f92888bd9fc50445bcfe26222ae7e559114b3f28888999f81e4449cfc072221e7df5911033ef8c88759f3104437cf97e2215e7998910a33ccb488459e560441fcf2a6220ce78321105b3c168881598b984407cc5c42202662e110ffb30dec87f7986e643f8cc36f21fae61b390fbf2f62087d997afc43cec8bd5
      else
        0x22e3755b691703aa0e08b7bd505c45b7ea82c22da75411116bb97f208b57cbf8c45a5e5f4422d172fa11167397c508b33cbe244593e5d8822c872ec31162b96ea08b0fcb74c4581e46f422bf72375115e391ab08aebc8d44456fe3f7022b671fb71159b8eec08ac7c775c455ddea1422ad6f509115537a7f08aa3bd3f4453cdbf4c229cedfa1114cf6fae48a61b7d6a4518d44e4228aea2711143f510908a19a88444509d441922836a20a9140350cd089fba866444f7d4328227a6a193113bb509d489d7a84e244e5d426922716a132913674702089ada37fc44cdd065e
  else
    if x < 22 then
      if x < 21 then
        0x234f82e4511a6411ccc8d2c08e564690046e823468237311a1c0fc248d0807e0a467e03ee8233d81f6f119e00fb6c8cea07da6466f03eac233601f51119980f6c08cc607b4c466003da3232e81ecd9195c0e2108ca807104464b030e323240186d918fc0c0e08c780606c463602b8c2319815c1118b3fbdf08c53fdef44626fef702311ff7b71185fe12748c29f09324611f849023077c24711823d9f5c8c0becf9e4602f67cc22fffb3e1117e7c9c908bede4e4445edf270d22f5793849179fc9c008bc9e4dfc45deeabbb22edf55d991757aae008ba5d56ec45c9eab71
      else
        0x23be99f4211de8cfa088eee67cf0477433e7623b718dcd91dacc6e488ec4614c8475f30a6223ae1852c11d64c29588eac6149a475330a4923a69491c11d28a48b88e88439ae474121ccf239f10e6511ce086c048e6a435fa473221af4239790d7911cb086ba48e52435ca47231fe9823900ff4b11c5c7fa008e283fcfc47111fe7c23858ff3011c207f9588df83f6d046f91fb6623798c79091bc063c748daa2510846d21288223678943c11b304a1d88d92250d846c61286a23600685211af4342688d680bb7046b105db1235702ed691aa0172808d4a0b92c46a205c94
    else
      if x < 23 then
        0x2439b5499121c1aa4a090dad524c486a6a91d2433b548c921857918c90bcbc8b6485b5e458242c2f2271214971420909eb89fc48495c04924232e02292101700f4907ab8072483a5c030241bae017120c558a50905cac524482252fb8240fa97db1206546e10902ca3704481351b78240828dbb11fa4f52208fcc7a8fc47dd3d43123ed1ea1691f5cf50b08fa279a0847ce3cd0223e59e67a11f14f2d8c8f84796b647bf3cb5723de1e5a791ed8eb4908f6675a42479e3538423cd9a9c111e60d4de08f2a6a6ec47923536823c61a8c191e24d45ec8f0c6a2ee47833516f
      else
        0x1234dfd81091a0fec0448ca7ee882463bf73f12305fb9e89176fce0048b57deeb24593ef71922b1f7b1c9152fbd7e48a37dd7724503eeb792269d9220912eec8fc488b6e3e42444371f112215b8f649104dc7aa48766a934

private def refPage (x : Nat) : Nat :=
  if x < 16 then
    refPage0 x
  else
    refPage1 x

/-- A 52-bit record stores a 20-bit variable and two 16-bit factors. -/
private def entry (p k : Nat) : Nat := p / 4503599627370496^k % 4503599627370496

private def seek (w p : Nat) : Nat → Nat → Nat
  | 0, lo => entry p lo
  | n+1, lo =>
    let mid := lo + 2^n
    seek w p n (if w < entry p mid % 1048576 then lo else mid)

private def lookup (w : Nat) : Nat × Nat :=
  let z := seek w (productPage w) 5 0
  if z % 1048576 = w then (z / 1048576 % 65536, z / 68719476736)
  else (0,0)

def db : Database := MinorProducts.database 62534 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1123).map item

theorem count : rows.length = 1123 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 1,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4430,[(62659,false)]) ∧
    item 1 = (4431,[(62660,false),(60517,true)]) ∧
    item 3 = (4436,[(62949,false),(62059,true)]) ∧
    item 5 = (4439,[(62951,true),(60515,false),(62071,false)]) ∧
    item 823 = (5720,[(266542,false),(1,true)]) ∧
    item 1122 = (6214,[(523436,false),(61479,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62534 by omega),
    MinorLinks.extend,MinorDictionary1697.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62534 := by
    by_contra! h
    rw [MinorDictionary1697.outside _ (Or.inr (show 62532 < id by omega))] at lookupEq
    contradiction
  exact (MinorProducts.below db _ id h).trans
    (MinorLinks.binds_extend table base B r id meaning lookupEq)

theorem active {base : Nat → Prop} {B : Interaction} {r : State}
    (h : WallClauses.Active base B r) : WallClauses.Active (truth base B r) B r := by
  intro s hs
  exact h s ((lower base B r (833 + s.val) (by omega)).mp hs)

theorem direct (base : Nat → Prop) (B : Interaction) (r : State) :
    ∀ row ∈ rows, Satisfied (truth base B r) row.2 :=
  sound (bindings base B r).1

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``count, ``examples, ``sound, ``lower, ``bindings, ``active, ``direct] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1697

-- cert31 section ProductTrace1697
-- Generated by generate.py from 1697 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1697

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4430. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1697
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1697 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 7 then
    if x < 3 then
      if x < 1 then
        0x15448c01500530148051122c050013c04e013448a013004b0128049122404812200470118487011404412180430108485010404000fc48400f848300f403c120803b00e80391204038120003711fc03600d403400cc47e11f403200c403011f002f00b802d00b047b00ac02a11e847900a4028009c0260094024008c02211e00210080477007c01e11d801d11d401c006c4740068019006001711cc01611c847111c046f005401411b846d11b0013004801111ac010003c46a003800d003000b11a400a0024468119c008001c00600140041198003000846511904630004000
      else
        if x < 2 then
          0x2a80a902a00a702984b702940a412d80a302880a112d40a0027c4b412cc09e02744b212c44b012bc4ae12b409c026c4ac026809912ac098025c4aa025809512a4094024c4a80248091129c4a6024008f023808d129408c022c4a40228089128c4a212844a0127c49e022008702180851274084020c0821270081020007f126c07e01f407c01ec07a126807901e0077126407601d407401cc072126007101c049701bc06e125849501b406c01ac06a01a449401a0067124c0660194492019006312440620184060017c490017805d017005b123c05a12380590160057015848d
        else
          0x39c0e603944fa13e40e4038c0e213e04f703840e0037c0de13d84f503740dc036c4f403680d913cc0d8035c4f213c44f013bc0d603540d4034c0d203444ee13b40d0033c0ce13b04eb13a84e913a04e713984e513904e313884e113804df13784dd13704db13684d913604d713584d513504d313484d113404cf13380cd03304cd032c0ca03240c813304cb13280c703180c503104c9030c0c213200c103004c713184c502fc0be13104c302f40bc13080bb02e80b902e04c113000b702d84bf12f80b502d00b312f40b202c44bc02c00af02b84bb12e84b902b40ac12e00ab
    else
      if x < 5 then
        if x < 4 then
          0x4d052d14b052b04cc13214a852904c413004bc12e14a052704b412c149852504ac12a149012904a05231488521148012704981250490123048851f0484120047c51e047811d047011b147411a0464118045c51c04581150450113146c112044451a044010f146410e043410c042c518145c5161454514144c10a04245120420107144410604145100410103143c102040450e04000ff14340fe03f450c03f00fb142c0fa03e450a1424508141c50603e00f714140f603d450403d00f3140c0f203c450203c00ef140450013fc0ee03b44fe03b00eb13f40ea03a44fc13ec0e8
        else
          0x604560060017f157c17e05f417c05ec55e05e817905e0177157417605d455c05d0173156c17205c455a05c016f1564558155c16e05b4556155416c05ac16a05a455405a0167154c5520598165059016315445500588161058015f153c15e057415c056c54e05681591534158055c54c0558155152c154054c54a05481511524548151c5461514544150c5421504150053c54014fc53e053814d14f453c053014b14ec53a0528149052014714e41460514538051014314dc53614d453414cc1420504532050013f14c413e04f413c04ec53004e813914bc13814b813704d8135
      else
        if x < 6 then
          0x16281d7075858907541d4162058716181d3074858507441d0073c1ce16101cd0730583072c1ca160858116001c907201c715fc1c607141c4070c57e07081c115f41c006fc57c06f81bd15ec1bc06ec57a06e81b915e41b806dc57806d81b515dc1b406cc57606c81b115d41b006bc57406b81ad15cc1ac06ac57206a81a915c41a8069c1a6069457006901a315bc1a2068456e068019f15b419e067419c066c56c066819915ac198065c196065456a06501930648191064018f15a418e063418c062c568159c18a06245660620187159418606145640610183158c5621584182
        else
          0x8bc5b208b822d08b022b08a822916c45b008a02270898225089022308885af0884220087c21e087421c086c21a16b821908605ad085c21616b05ab0854214084c21216a8211084020f08385a916a05a7169820d083020b08285a50824208169020708185a31688205081020308085a1080420016801ff07f859f07f41fc16781fb07e81f907e059d07dc1f616701f507d059b07cc1f216681f107c01ef07b859907b41ec166059707ac1ea165859507a41e816501e70798593164859107941e4164058f078c1e2163858d07841e016301df07781dd077058b076c1da07641d8
  else
    if x < 10 then
      if x < 8 then
        0x175828b0a285d50a242880a1c28617502850a102830a085d30a0428017485d109fc27e17405cf09f427c09ec5ce17345cc09e827909e0277172c27609d427409cc5ca09c827109c026f172426e09b45c809b026b09a8269171c5c609a026709985c5171026509902630988261098025f170c25e097425c096c5c20968259096025717042560954254094c2520944250170024f093824d093024b09285bf0924248091c24616f85bd0914244090c24216f05bb090424016e823f08f85b908f423c16e05b716d85b508ec23a16d023908e023708d823508d05b308cc23208c4230
      else
        if x < 9 then
          0xb982e517ec5fa0b902e317e42e20b845f817dc5f60b802df17d42de0b745f40b702db17cc2da0b642d817c85f10b5c2d60b542d40b4c5f00b482d10b402cf17bc2ce0b342cc0b2c5ee0b282c90b202c717b42c60b142c40b0c5ec0b082c117ac2c00afc5ea0af82bd0af02bb17a42ba0ae45e80ae02b7179c2b60ad42b417982b30ac85e50ac42b00abc2ae0ab42ac17902ab0aa82a90aa02a70a982a50a905e30a8c2a20a845e20a8029f0a7829d0a7029b178429a0a645e00a60297177c29617785dd0a5429417702930a485db0a4429017685d90a3c28e176028d0a305d7
        else
          0xcc032f18c46300cb832d18bc62e18b462c18ac62a18a46280cb032b0ca8329189c3280c9c6261894624188c62218843260c943240c8c6200c883210c8061f0c7c31e187861d187061b1868619186031d0c70617185861518506130c6c31a0c6431818483170c586110c5431418403130c4860f18383110c4060d0c3c30e0c3430c183030b0c2860b0c24308182830718243060c146080c10303181c3020c046060c002ff0bf82fd0bf02fb18142fa0be42f80bdc2f60bd46040bd02f30bc82f1180c60218042f00bbc6000bb85ff0bb42ec0bac5fe17f42ea0ba45fc0ba02e7
    else
      if x < 12 then
        if x < 11 then
          0xdec37a19983790de06650ddc37619903750dd06630dcc37219883710dc0661198065f0dbc36e197836d0db065d0dac36a197065b19683690da036719643660d943640d8c6580d88361195c6561954654194c6521944650193c3600d7c35e0d7464e0d7035b193435a0d6464c192c64a19243580d5c6480d58355191c3540d4c6460d4835119143500d3c644190c34e0d34642190434c0d2c34a0d2464018fc63e0d203470d1834518f463c18ec63a0d1034318e43420d046380d0033f0cf833d18dc33c0cec6360ce83390ce033718d43360cd46340cd033318cc3320cc4632
        else
          0xf183c51a6c3c40f0c69a0f083c11a646980f003bf1a5c3be0ef46960ef03bb1a543ba0ee46940ee03b71a4c3b60ed46920ed03b31a443b20ec46900ec03af1a3c3ae0eb468e0eb03ab1a343aa0ea468c0ea03a71a2c3a60e9468a1a246881a1c6861a143a40e8c6840e883a11a0c6821a0468019fc67e19f43a00e7c67c0e7839d0e7039b19ec39a0e6467a0e6039719e43960e546780e5039319dc6760e4839119d46740e4038f0e386730e3438c19c838b0e286710e2438819c03870e1866f19b83850e103830e0866d0e0438019b066b19a86690dfc37e19a037d0df0667
      else
        if x < 13 then
          0x1b206c71064418105c41610544141b1841310486c51044410103c6c4103840d103040b10284091b0c408101c6c21b0440610144041b0040310086bf1af86bd10044001af03ff0ff86bb1ae86b91ae06b71ad86b51ad03fd0ff03fb0fe83f90fe06b30fdc3f61ac86b10fd43f40fcc6b00fc83f10fc03ef1abc3ee0fb46ae0fb03eb1ab43ea0fa46ac0fa03e70f983e51aac3e40f8c6aa0f883e10f803df1aa43de0f746a81a9c3dc0f6c6a61a943da0f646a40f603d71a8c3d60f543d40f4c6a21a846a00f483d10f403cf1a7c3ce0f343cc0f2c69e0f283c91a7469c0f203c7
        else
          0x1be446211846f8118045f1bdc45e1bd845d1bd445c116c6f411684591bcc458115c6f211584551bc46f01bbc454114c45211446ee1bb46ec114044f113844d113044b1bac44a1124448111c6ea11184451ba4444110c6e81108441110043f1b9c43e10f46e61b946e410f043b1b8c43a10e443810dc6e21b846e01b7c6de1b746dc1b6c6da1b646d81b5c43610d46d61b5443410cc4321b5043110c042f1b4c42e10b442c10ac6d210a84291b446d01b3c6ce1b346cc10a0427109842510906cb108c42210844201b2841f107841d10706c9106c41a

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 3 then
    if x < 1 then
      0x56d81574054d014f40530c14840511014220500813c404d20130404b1012840491012040478811c20468811820458811240439010a404190102403f900fa403d900f2403b900ec203a880e82039880e42037d40db4035d00d25033900c95031500c1402f140b8402d100b0402b100a660281809e20265409720245808b60219408420201007c401e10074401c4c06e301a9006730194806050174c05b201558052301354048501110041300fc803c300dd4035200cc8031200bc802c300a880273008d001f40065801540041400c4002100062001080004
    else
      if x < 2 then
        0xa28828820a05c27d409e14273509b9426a40999026060978825c20968825820958825240939024a409190242408f9023a408d90232408c0822e208b0822a20899022240879021a40859021420848820e4082902064080901fe407ecc1f7407cd01ef407ad01e83079101e04077101d930758c1d24073901cb3072481c72071481c32070481bf206f481bb206e481b7206d481b3206c481af206b481ab206a481a72069481a320684819f20674819b20664819720654819320644818f2062d018560605017d405e50175405c5016f205b481694059501614
      else
        0xfa483e720f8d03de50f6903d640f4903ce40f2903c640f0903be40ee903b640ec903ae40ea903a460e81039c40e61039260e3cc38a50e0dc37e50df0837840dd1037040db1036a20da0836530d85035b60d55835140d35034940d15034320d04833d40ce5033540cc5032d40ca5032540c85031b60c5d031340c3d030b40c1d030520c0c830120bfc82fd20bec82f920bdc82f340bc482ef20bad02e920b9502e140b7502d940b5502d320b4482cf20b3482c940b1502bf60aed02b830ac982b020ab882aa40a9902a240a79029a40a59029240a39028c2
  else
    if x < 5 then
      if x < 4 then
        0x15ee0577415cd0570315b8856a41599056241580855c41561055441541054a615118540414f10538414d88532414c0852e214a185226147185184144985102142d45092140604fc513dd44ef8139e04e16137c84d96135c84d34133d04cb4132484c72131484c1412e9c4b4612b5c4a6712818496a1249048e41230848751205847f211f4847b211d58471411b504694119504614117504594114d844f4112d044741105843d410ec8437410d48431410b5042b210a4842541085041d4106504154103d840961015040140ffc83fd20fe503f360fbd03eb4
      else
        0x1b9d06e341b8486dd41b68c6d821b5886d421b4106cc41b1986c241af186b841ad106b041ab106a841a9106a221a80869e21a70869a21a60869621a41868c41a28868821a18868421a08867c619e10674419c88670219b8866c219a8866821991066221980865e21969065641949064e41929064641909063c618e10634418c4c62d418a5062541879c61771845860f21834860941818c601517fc85fb417d585f1417b505e94179c85e52178505dd4176505d54174145cc4171d45c1616ed85b5616c505ad4169d85a34167d059b4165d05907161e45834
    else
      if x < 6 then
        0x20a888282208d481e52069081822049880e4202908064200907fe41fe907f641fc907ee41fa907e641f8907de41f6907d641f4907ce41f3087ca21f2087c621f1087c041ef107ba21ee087b621ed087b221ec087ac41e9987a241e79079a41e59079421e41078e21e29078731e0d077f41ded077741dd0c77041db8876c21da8876641d89075e41d69075641d49074e41d29074821d18874241cf9073a41ce0873621cc9072d51ca5072721c94872321c84871f21c74871b21c64871361c3d070b41c24870721c14870141bf506f941bd506f141bbc86eb4
      else
        0x95f4256d095832554c95142535094942515094322504893b624e48937224c1c92a62499092242471891842458891422441090a6242089062241089022240088fe223f088fa223e088f6223d088f0423b108e93239508e05237108da2236088d62235088d22233188c75230588bd422ec88b4722c108ac42295c8a142275089a32259089422248888e422290888222188884222088880221f8887c221d20870421b8886a4219548614217508594214d884f42125884542105083d420e50835420c5082c5

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x10961884af4425a0212d310966884b0c4257a212c80edd388380441bfe1d91e106f98837b43b7881dbbb106f408302c4180a1db961056d882b54415a620acd0ed5b076d74415781db1b0ec7107985c3c9dc1da670ec5807e6ec3f36a1da300ec658766383b3121d92b0f8370766243e0e61f06d0ec960765ec3e0b21f0570ec640766243e0821f03f0f81c87c0dc3b27c1ef330f79687647c3b2f01ebdb0f5ea87af4c3d79a1d8ec0ec7587af6c3d7aa1ebce0f5e587af143b1b61d9120ec658763a03b1d21d8ca0ec6a87a6243d30e1d8aa
        else
          0xee6788cb98465c6232dd1196d88cb543b8e81dd571195e0775e446512232871194088c9fc3b8dc1dd791191d88c8d4464662322d0ee6408c5c4462de23169118b38771883ba9223150116b488b59c3b87a1dd581144d88a2543b81e1dd2e0ee6b8888444441e1dbca0ed7a888804443fe2220a0ee5e8766d4443f4221031107e876ef03b56a21ae910d73886bc83b8c21d97d10d71076f0c434d421a6110d2f886964434ae1dc7410d218868f43b8781dc3b10d20077184431f6218f510c798863b43b548216bb10b5a87715042596212c5
      else
        if x < 3 then
          0x169ae8762a83b15600030000128762a83b156000240000c8762a83b15600018168058b40145a0062cffd0f1310b3fec59fea1e0490f2610790ac594422ca1f1650d0b00c45805e2c029160138b00883c3ea2c00315ffe8b001857da62becd15f658afb1457d7c28db9146db876e3c3c4d01e257145f88a2fbc3b7002719b138ca89c64c4e31a1e14c0f0a589c66c4e32a2718e0f3f089bee44df6e1e5a012779893bb43b3121df240ef2388ffac47fca1d9120eebd88cfcc467da233eb119f28772003baf6233a1119cf88ce644672e1dcd6
        else
          0x6c8baa8c5d53a1d8c20ec588b656c5b2aa2d95316ca68b652c5b28a0023e16c488b623c003761d8b016bd48b5e9c003a61d8b016bc88b5e3c003761d8b016bb08b5d7c003161d8b00ec578b5d845aebe0048a000298762c0000761d8b00ec57800ce8000461d8b00ec57800c88000922d4eb16a728762a8001e22d3fb169fa8762a8001ca2d3f3169f68762a8001b22d3eb169f28762a80019a2d3e3169ee8762a8000c22d37b169ba8762a8000aa2d373169b68762a83b1562d371169b7800150000922d36b169b28762a80007a2d363
    else
      if x < 6 then
        if x < 5 then
          0xa00074c5e1922f0c70ec640763245e1862f0bd1785d8bc2d40038c001bb178588bc2bc3b1901d8c9178598bc2b4003741d8c7178588bc2bc00974001d3178048bc01c3b190001af177f48bbf9c3b190001a30ec64076324003441d8c7177f08bbf7c0092c2ed63176ae800c2c3b18c1d8c9176b18bb574000141d8c3176788bb3bc5d9d22ece70009c0010b45d9c22ecdf0ec6207630c5d9c22ecdf000960003645d9462ec9d0ec61076314001b22ec9e000968bab8c5d5ba1d8c2000788baaac5d54a1d8c2000728763083b18a003e4
        else
          0x178c18bc5f4003721d8ca0ec668006e45e3001d8cb0025c8bc6083b1962f181178bf8006e05e2e62f16d000d08763283b19a001a1178b80004743b1941d8cb0008e0004443b1941d8cb000880004143b1941d8cb000820003e43b1941d8cb0007c0003b43b1941d8cb000760003843b1941d8cd001f007632c001c0000d50ec6507632c001a8000c90ec6507632c001900005d0ec6507632c000b8000510ec6507632c000a0000450ec6507632c00088000390ec6507632c000700002d0ec6507632c00058000210ec6507632c000401d8cb
      else
        if x < 7 then
          0xd08763683b1b6001a00ec6d8006505f6c62fb5d000048763680004a2f6f117b778763503b1aa2f6e317b6e800030002a22f69917b4b876350002722f68917b438763503b1aa000900ec6a8001e05e4762f235001368763283b1962f2191790b800a705e4162f205001428763285e4062f1fd0013c8763283b1962f201178ff8009e03b19a0026d178fc07632c5e3f22f1f7001360bc7ac5e3ca002550ec6507632c5e3d22f1e70012a0bc78c5e3ba002490ec65076334004922f1e0178c98bc634003a21d8ca0ec658bc6245e30e001c4
        else
          0x1851d8c28d461480308391841b8c20c46105e1d8ec184088c203c61012308070ec760c1fa460fce307e1183ef8763b03b1d23051b1828a800a70609c2304df001248763a03b1c6304591822b8c11446089e0023e00059876388001361d8e20ec72800e68001061d8e20ec72800e085fc362fe15001368763685fc262fe0d001308763685fc162fe050012a8763685fc062fdfd001248763683b1b62fdb117ed78009803b1b62fda117ecf8009203b1b62fd9117ec78007400038a2fd6b17eb2876368003722fd6317eae8763683b1b6001ac
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x2b007644c004c000255199718ccb743b2241d913199308cc97c003101d915199218cc8f46647633235002680cc7ec663ea001a10ec8907644c007c2330f40ec888cbd6c65eaa32f53197a68008f8004061d9100ec87801408008ea32b49195a38764300027232b231958e8764283b21632b211958f8004e00019a32aa31954e8764283b21a32aa31954e800f30002ba32933194968764283b21a3293319496801170002a23292b194928764280028a1d90a0ec868011103b216001441852d8c2954614a630a4d185258c29143b1d41d8ed
        else
          0x19a458cd214669063347d000ff076464668f633475000f9076464668e63346d000f30764646683633415000c9076464668263340d000c30ccf84667be001870ec8c0004cc3b2301d9190009900049c3b2301d9190009300034c3b2301d9190006900031c3b2301d9190006300022c66712333870ec8c0001cc3b230000670ec8c0000ac666d2333670ec8c00004c3b2300026d199958ccc943b22400255199918ccc743b2241d913199908ccc7c004a800279199798ccbb43b2240026d199758ccb943b224002610ec890015843b2281d915
      else
        if x < 11 then
          0xcf8d2384691be1d92c000c98764b03b25a001921a1948d0c9c3b2501d91f19eb88cf5bc001f81d91f19e848cf41c67a0233cff0005a0005746783633c1519e098cf0343b23c0010919dbd8cedd43b23c000fd19db98cedb43b23c0009d19d798cebb43b23c1d91f19d488cea3c000a8000490ec8f076484006901d91f19d308ce97c000183353119a97800a9c3b2301d91919a998cd4b40054c1d91919a818cd3f40054c334d919a6b80094c3b2301d91919a6d8cd354004a4334d119a6780091c3b2301d91919a698cd3340048c1d919
        else
          0x1d1d28765e80098e3a3a11d1cf8765f03b2f63a3611d1af800628003a63a2ab1d1528765e80038e3a2a31d14e8765e83b2f239f231cf8e8005703b2f239ecb1cf628e7b0c73d7a0012c000848e7a8473d3e1d978000848e70847383e1d9780ecbc8e6b0c7357a0003c0ecbc8e69ac734ca39a631cd2e800030721f6390f50ecb50e35ac71aca38d631c6ae8765a86c5e6362ed1b1758d8b946c5c6362dd0eca10d86ac6c34a361a31b0ce8765083b27e000d21a49c8d24dc003e61d92c1a4988d24bc003ce1d92c000d58d23a4691ce1d92c
    else
      if x < 14 then
        if x < 13 then
          0xecda0f65a47b2ce002491ecb08f657c3b3681d9b51ecad8f6554003b81d9b51eca98f6534003a0001c50ecda0766d4003881d9b51ec758f6394003283d7e91ebf38f5f847afbe001050ecda0003047a4363d2150ecd50005a47a2763d1350ecd50002a43b3541d9ab0005407665c77e323bf171df860ef8ec77c6a3be331df16876658774123ba07001598766503b31e3b8191dc0b800a703b3123b3c31d9de8009483b3123b3ab1d9d28009783b3123b3a31d9ce8009483b3123b2a31d94e8006183b3123b1631d8ae800318003a63a3ab
        else
          0x23af191d7743b47c0024923ad191d6743b47c1da3f23ac091d5fc8eaf247577000e80768fc8eac24755f000dc11d30c8e97a001b90ed1f11ce0c8e6fa000f90ed1f0768f48e2b647155238a991c5340047c000fd235e191aef43b46c001330ecf600022c8193240c970ecf60767b40000c1d9bb1f1048f881c005640020b1f0ad8f85543b374001f30ecdd0766ec003e43e0e31f06e80061c3b3743da391ed1b800a143b3681d9b31ed1c8f68dc00b083da311ed178009e43b3681d9b31ed188f68bc00af03d9791ecbb8009547b2e23d96f
      else
        if x < 15 then
          0x2595892cabc3b4f04b17b258ba92c5cc962da4b16b258b28769d83b4f24b17b258ba92c5cc962da4b1680ed3a92b56c95aaa4ad53256a692b52c95a8a4ad432569e800b809395649ca5000e987699892a3649515000f88769783b4be0019024245921214909064847d0ed270005148fed247f6723fb091fd7c3b498000310ed260000343b4981da4d0000607691c8f95247ca723e5091f27c00368002bf23da491ed1c3b488002b323da091ecfc3b488002b323d9091ec7c3b4881da4523d9191ec74005644792123c8f80049c3b48800285
        else
          0x2c0f296078cb03ba1db3a2bdd595ee94af74657b9d0ed9b076cdcaf362579af2bcd495e69caf3425799f2bcca076cccaeab2575572baa895d53caea92575470017015738cab9ba001d32ae6d9573543b634001f10ed80076c04a7e5653f2529f9194fc7400368001890ed73142b8ca15ba002a50ed61076a949c4164e205000e9076a8c9c3c24e1df0024b00062c3b5481daa5000c5076a8c009141daa526fb1937d74000144b371259b792cda4966ce4b361259af8769e03b4f24b33b2599a92cccc9665a4b3282596092cafc965724b2b7

private def payloadPage1 (x : Nat) : Nat :=
  if x < 23 then
    if x < 19 then
      if x < 17 then
        0xedd397e424bf20e5f9012fc7f8002a03b74e5f8f92fc7b97e3c4bf1de0009c0006097dc6cbee2a1dba60005a97dc4cbee1a1dba60edd497dc4cbee1a003b400030876e983b7465f4a12fa4f97d2903b73a000a00edce8002503b7265e9a92f4d397a684bd33e0025e0edc997a424bd20e5e9012f47f8007c83b7265e8f92f47b97a3c4bd1de001e62f47597a394004161db920edc997a2a4bd14e5e8a12f44f800648000561db920edc7979d64bceae005e12f3a60009243b7001db3b2c1ac960d5cb06a25834f2c1a0960cfcb0688581eb
      else
        if x < 18 then
          0xee2d077104d1ab668d55346a8077034ca766653ad0001a1938ecc9c6a64e33327169938acc9c4a1dbfa326bd9935d4c9ae664d6d326b5993594c9ac664d5d0edfd076fecc970264b7f325ba076fdcc8eb264757323a8991d3cc8e92647470016518eea4c774e001d30edf8185eacc2f4a002810ede5076f340042a617400ede6801300c2de6616ed000c2876f28c10b26085700105876ee0c10a26084f000ff876ee03b772001aa302dc9816dc000561dbb8302d89816bc0003e1dbb80020a97e644bf31e1dba80edd397e644bf31e00114
        else
          0x38ae89c573c00520001b938aa99c55343b9741dcbd0026e0772ec003b86dd3136e97800b543b9006dcb936e5b8009143b9006ca4b36522800afc3b8dc1dc6b361b09b0d7cd86a86c3033617e9b0becd85ea1dc6a0ee369b0c0cd85fa6c2f8361509b0a7cd85326c2970ee36077184d6d666b6ad35b559ada940038c1dc6135b4d9ada54d6d266b68d000d7077184d6cd66b66535b319ad97400314001bb35ad09ad67c3b8c0001a335ac49ad61c3b8c01dc5b3592c9ac95cd64a26b24f000c0077174d60d66b065001aa0003f4d5e466af1d
    else
      if x < 21 then
        if x < 20 then
          0xdc9f970cfcb7a1dd720eeb89f896cfc4aa0023e000e99f87a4fc3ce1dd700eeb780074cfc1c81dd6b3eeac9f755c003001dd6d3eea19f74f4008b80015d3ed619f6af43bad4785593c2ab9e1544f0a9e785493c2a3877490ef77277bb73bdd89deebcef75277ba70ee9007746ceeeb2777573bba89ddd3c00594002210ee6b07735c004401dcd7397989cbcbc003681dcd70025a9cbc703b9ae72cc13965f800cd4e59880020b0ee64077324e3e6671f2d000cf077324e3e3671f1538f899c7c340030c715d138ae78016443b9781dcbb
        else
          0x40550a02a7c0038e1dd980002f8776600008e1dd980eecb800d180005e1dd980eecb800cb8fe5f27f2f73f9789fcbbc005461dd800eec09fcb0cfe57a002720eec09fca8cfe53a00242000e58776003bb02001ca000d98776003bb02001b20eec08006683bb02001820eec09fc6ccfe35a000da0eec08001283bb02000320eec08000680054e7ec213f60f8775e03baf27ec233f60e800a983bae67e7593f3ab800a70004f27e6e33f36e8775c8004c27e6cb3f3628775c8fcbd67e5e5000e88775c83baea7e5eb3f2f2801340fcb967e5c5
      else
        if x < 22 then
          0x411e0a08efc3bb701ddb700084a08ef0001e21ddb80eedc8003c03bb6e003f000072a08ea50474e1ddb800066a08e850473e1ddb80eedca08a0d044fa8227b4113a8000903bb7282273411368000603bb728226b41132a0898d044ba0000c0eed1a04b050257e002724095da04ad4004b61dda20eed1a04ac50255e0025a0eed1a04aa50254e0024240950a04a7c00a861dda40eed1a04a850253e00242000858776883bb460010a000798776883bb4a003f20eed18003c8001b61dda20eed18003683bb3280b5b405aaa02d4d0169a0023e
        else
          0x44125a209143bc3c1de1943f2da1f9540047c000bf0ef0c00029c3bc301de17001d300023c3bc301de17001c70777f400358001a10eefe0777f40034085d3942e9ba174c50ba5e000d50eefe211fc508fde0028b0eeee07777508fd6847e50013900096c3bbb81dddd0012d07776c00ab4846f14237780066c3bbb81dddd422fda117d4001b4845f1422f780036c3bbb8845e1422ef80030c3bbb81ddbb414e0a0a6fc0038c001af0eedd0004e504be2825ef0eedc00042504b82825bf0eedc0776e504b86825bd000840003c43bb7000109
  else
    if x < 27 then
      if x < 25 then
        if x < 24 then
          0x13007791d154428aa1f0012407791d154328aa170014e07791c00b3a8aa1a00142a2a80d153fa1de46001368779183bc920056c0ef238009b03bc8e8a9e9454f38009803bc8e8a9e1454ef8009203bc8e8a989454c38006b03bc8e8a971454b7800651150e68a86d0006a877919150168a8050007687791914fe68a7ed0006a8779183bc8a8a65b4532a8008f80041e1de440ef218014383bc7e8a2214510f8004b0001e28a1cb450e28778f8002d28a0434501e8778f8002a21de3e0ef1f8005403bc3e883d9441eba20f71104a68824d
        else
          0x2a1877b80002161dede0006d877b783bdc2003da00061877b783bdc2003c249519a4a8b400b4e1debe494e8a4a73c0048e1dec000099877b000024e1dec000063877b00000261dec00ef608000480000e1dec000030a362651b12e1de7c000aea360651b02e8d81146c078779f0002128d77946bbb8779f0001fa8d77146bb78779f0001528d6f946b7b8779f00013a8d6f146b778779f00007a1de7c0ef2ea2f56d17aaa002ea0015d8779703bca28aee34576ea2bba1158828ac3f0ef2807791d154828aa3f0014207791d154528aa27
      else
        if x < 26 then
          0x52296877f28003baa1a1950d0b877ea0003721dfa8000d6a868254340ea1a0150cff877ea138fa69c7cd00145877d4938f569c7a500121877d4938f429c79f002a1877d503bea69c7a14e3cf80090938af69c57500079877d483beaa9c5734e2b6800fc932a629952f00159877c90004d6994d94ca6b877c90004d6994b94ca5b877c9132762993af000c9877c91324e29926f00069877c9000376984a34c24e877c580032e984734c236877c58001fa97fa14bfcf877c50001fa97d214be8f877c5128d72946b7002ad877b8128d52946a7
        else
          0xc28782503c0b6ae9215748faba4915d0d6ae86557431aba1743c0b4002a756d11ab68743c0941e04b56cf8ab67bc004a40025556a58ab52bc3c0901e04956a4dab52555a926ad48d000ee0781255a8e6ad46d000e20781255a796ad3c5569e1ab4ef4003701e0435682cab415c0047c0045d565a1ab2cf43c07c1e041565a1ab2cf4002b80010956568ab2b3c3c0801e03f56568ab2b3c008101e041563d9ab1eb400150a9fa954fd3aa7e8553f3e1e020000b58780583bfee0042652c34a9619d4b0c2a585f0efec2914ed48a6aa4533
    else
      if x < 29 then
        if x < 28 then
          0x65e89b2f43400520000090f10032c6659632ecb191658c7b2c6259630e1e1f4000eeb185ed8c2ea1e1b20f0b4b04ced8266ac133060900b047fd823f2c11f7608f8b047bc3c2d0bff115ff87800aec3c2b0bff015ff7f800a8c3c2b01e15700151affbf17fdd6bfee5002b9878558004861e1580f0ab8015097f9e2bfcef0006d8785603c226bb4c15da5f800420001b21e1120f08a800f603c226000d800085878380001e61e0e00f06f800fc8001861e0e00f067adc1656e0aeb70515b827adc1256e08e002e00f052acd70d66b7a003f2
        else
          0xf199b84965c24aee125170927800b283c60a001b20f1828006683c60a001820f1828001283c60a000320f1828000683c60a00002000da878ba80033e1e2d80002a878b18005461e27a0f134b4e16da70aa002e000152b4e085a703e1e2680f133800a95a70381e263699acb4cd5da6698d32436991eb4c8eda646a1e2620f12bb47865a3c2e0029c0012a878958002721e24e0f1278004e0002d61e224000a98788903c436ce2596712bb389459c49ece24467081b383f59c1f6ce0f50f10d07884d9a8b2cd45766a28b3513c005c01e201
      else
        if x < 30 then
          0xf268000b55fe8b6ff4550f265079334005aaff4500f263800afdfdea8002857f4f9bfa7b43c9840026d7f4edbfa7543c984fe8fb7f47a8007743c9841e4857cc2dbe615400594002210f22c07916400428f42997a14b800985e8522f428f0f21e0007743c8781e43d000e83c6de5e36eef1b7178db7bc6da5e36ce1e41c0f1d6ba610dd307ae983b74c1a8003483c732e835b741aa80060000212e803174017878e60001fae802974013ba0085d003e1e3980f1b1b906e5c836e0025a00079878d88001b61e3620007ab87f45c3f9e1e348
        else
          0x3fe565ff2ae002d3

private def payloadPage (x : Nat) : Nat :=
  if x < 16 then
    payloadPage0 x
  else
    payloadPage1 x

def selector (i : Nat) : Nat := selectorPage (i / 128) / 16384^(i % 128) % 16384

private def offset (i : Nat) : Nat := offsetPage (i / 96) / 262144^(i % 96) % 262144

private def literal (k : Nat) : Literal :=
  let n := payloadPage (k / 80) / 2097152^(k % 80) % 2097152
  (n / 2,decide (n % 2 = 1))

def remaining (i : Nat) : List Literal :=
  let code := offset i
  (List.range (code % 16)).map fun j => literal (code / 16 + j)

def leftover : Clauses := (List.range 663).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1123 then (item (selector i)).2
  else remaining ((selector i - 1123) % 663)

def suffix : Clauses := (List.range 1786).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 663 ∧ suffix.length = 1786 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1123) % 663,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 663)),rfl⟩

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) : All v suffix := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact row_sound bound rest i

theorem block_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (start count : Nat) : All v (block start count) := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact row_sound bound rest i

/-- A small cost and ordering check. The full input equality must be
verified at the point of application to the raw SAT proof. -/
theorem first64 : block 0 64 =
    [[(62659,false)],
     [(62660,false),(60517,true)],
     [(60501,false),(62659,true),(62660,true),(60522,true)],
     [(60517,false),(60532,true)],
     [(60532,false),(60517,true)],
     [(62946,false)],
     [(62949,false),(62059,true)],
     [(60553,false),(60525,true),(62946,true),(62949,true)],
     [(62950,false)],
     [(62951,true),(60515,false),(62071,false)],
     [(62953,false),(60516,true)],
     [(62954,false),(60525,true)],
     [(62957,false)],
     [(62951,false),(62954,true),(62957,true),(60533,true)],
     [(60534,false),(62950,true),(62953,true),(62954,true),(62957,true)],
     [(63382,false)],
     [(63385,false),(62059,true)],
     [(60604,false),(60559,true),(63382,true),(63385,true)],
     [(63515,false)],
     [(63516,false),(60513,true)],
     [(63519,false)],
     [(63520,false),(60564,true)],
     [(60575,false),(63515,true),(63516,true),(63519,true),(63520,true),(60612,true)],
     [(63531,false),(60577,true)],
     [(63532,false)],
     [(60516,false),(63531,true),(63532,true),(60605,true)],
     [(63542,false)],
     [(63543,true),(60577,false),(62059,false)],
     [(63545,false),(62059,true)],
     [(60566,false),(63542,true),(63545,true),(60612,true)],
     [(63543,false),(60565,true),(60612,true)],
     [(60615,false),(60517,true)],
     [(64730,false)],
     [(64733,false),(60551,true)],
     [(60696,false),(64730,true),(64733,true)],
     [(60504,false),(60723,true)],
     [(62071,false),(62219,true)],
     [(60529,false),(60813,true)],
     [(66910,true),(60796,false),(62060,false)],
     [(66910,false),(60846,true)],
     [(66918,false),(60796,true)],
     [(66921,false)],
     [(66922,false)],
     [(66925,false)],
     [(60763,false),(66918,true),(66921,true),(66922,true),(66925,true)],
     [(67074,false),(62160,true)],
     [(67077,false)],
     [(60875,false),(67074,true),(67077,true)],
     [(67316,true),(60876,false),(62058,false)],
     [(67316,false),(60893,true)],
     [(67318,false)],
     [(67321,false),(60876,true)],
     [(60898,false),(67318,true),(67321,true)],
     [(67327,false),(60711,true)],
     [(67328,false)],
     [(60559,false),(67327,true),(67328,true),(60883,true)],
     [(67934,false),(60577,true)],
     [(67937,false)],
     [(67938,false),(60731,true)],
     [(67940,true),(60732,false),(62089,false)],
     [(67941,false)],
     [(67942,false),(60882,true)],
     [(67944,true),(60881,false),(62062,false)],
     [(67945,false)]] := by decide +kernel

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``counts, ``row_sound, ``sound, ``block_sound, ``first64] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1697

-- cert31 section SumBatch1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1697 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
open Maths.Counterexample
open MinorDictionary1697 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1697 (db)
open ProductTrace1697 (selector remaining)
noncomputable section

abbrev Columns := Species → Species → Bool → Link

structure Frame where
  H : Five
  links : Fin 13 → Bool → Link

def validColumns (cols : Columns) : Bool :=
  (List.finRange 6).all fun j => (List.finRange 6).all fun i =>
    MinorIncidence.pair key table (Function.update (basisColumns ∅) i (interactionCode j))
      (cols j i)

def validFrame (f : Frame) : Bool :=
  (List.finRange 13).all fun j =>
    MinorIncidence.pair key table (appendColumn f.H j) (f.links j)

def system (cols : Columns) (f : Frame) (m : Mode) : Data :=
  ⟨f.H,m,fun i => f.links (label m i),match m with
    | .column j => cols j
    | .face _ => fun _ _ => ⟨0,id⟩⟩

theorem checked {cols : Columns} {f : Frame} (vc : validColumns cols = true)
    (vf : validFrame f = true) (m : Mode) :
    MinorIncidence.checked key table (system cols f m) = true := by
  rw [MinorIncidence.checked,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro i _
    exact List.all_eq_true.mp vf (label m i) (List.mem_finRange _)
  · cases m with
    | face _ => rfl
    | column j => exact List.all_eq_true.mp vc j (List.mem_finRange _)

structure Request where
  index : Nat
  core : Nat
  term : Fin 7
  negative : Bool
  leftNegative : Bool
  trigger : Nat

structure Group where
  mode : Mode
  requests : List Request

def aligned (q : Request) : Prop :=
  4430 ≤ q.core ∧ q.core ≤ 6215 ∧ q.index < 663 ∧
    selector (q.core - 4430) = 1123 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4430 ≤ n ∧ n ≤ 6215 ∧ selector (n - 4430) = 1123 + k ∧
    ProductTrace1697.row (n - 4430) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1697.row,eq,ite_eq_right (by omega),
    Nat.add_sub_cancel_left,Nat.mod_eq_of_lt small]

def Result (k : Nat) : Prop :=
  Located k ∧
  ∀ {B : Interaction} {r : State} {v : Nat → Prop},
    (∀ i, B i i < 0) → WallOptional.Fits key B →
    PrincipalGrowth.PrincipalPositive 6 (-B) →
    MinorLinks.Binds table v B r → Atoms v B r → MinorProducts.Binds db v →
    MinorProducts.Satisfied v (remaining k)

def Covers (ks : List Nat) : Prop := ∀ k ∈ ks, Result k

theorem batch {cols : Columns} {f : Frame} {gs : List Group}
    (vc : validColumns cols = true) (vf : validFrame f = true)
    (ok : passed cols f gs = true) : Covers (indices gs) := by
  intro k mem
  obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
  have good := List.all_eq_true.mp (List.all_eq_true.mp ok g hg) q hq
  rw [accepts,Bool.and_eq_true] at good
  refine ⟨located (of_decide_eq_true good.1),?_⟩
  intro B r v diag fit principal bound atoms products
  exact MinorIncidence.sound diag fit principal bound atoms (checked vc vf g.mode) products good.2

theorem Covers.append {xs ys : List Nat} (a : Covers xs) (b : Covers ys) :
    Covers (xs ++ ys) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (a k) (b k)

theorem Covers.transport {xs ys : List Nat} (a : Covers xs) (eq : xs = ys) : Covers ys :=
  eq ▸ a

theorem all {B : Interaction} {r : State} {base : Nat → Prop}
    (complete : Covers (List.range 663))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1697.truth base B r) ProductTrace1697.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1697.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1697.lower base B r n (by omega)).trans (low n lo hi))) products

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``checked, ``located, ``batch, ``Covers.append, ``Covers.transport, ``all] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumOrder1697
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1697

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 2 ++ List.range' 3 3)) ++ (List.range' 6 1 ++ (List.range' 7 1 ++ List.range' 8 3))) ++ ((List.range' 11 1 ++ (List.range' 12 1 ++ List.range' 13 1)) ++ (List.range' 14 1 ++ (List.range' 15 1 ++ List.range' 16 2)))) ++ (((List.range' 18 1 ++ (List.range' 19 2 ++ List.range' 21 1)) ++ (List.range' 22 2 ++ (List.range' 24 1 ++ List.range' 25 1))) ++ ((List.range' 26 4 ++ (List.range' 30 2 ++ List.range' 32 1)) ++ (List.range' 33 3 ++ (List.range' 36 1 ++ List.range' 37 1)))))

def packet1 : List Nat :=
  ((((List.range' 38 2 ++ (List.range' 40 1 ++ List.range' 41 1)) ++ (List.range' 42 3 ++ (List.range' 45 1 ++ List.range' 46 1))) ++ ((List.range' 47 1 ++ (List.range' 48 1 ++ List.range' 49 1)) ++ (List.range' 50 2 ++ (List.range' 52 1 ++ List.range' 53 1)))) ++ (((List.range' 54 1 ++ (List.range' 55 2 ++ List.range' 57 1)) ++ (List.range' 58 2 ++ (List.range' 60 15 ++ List.range' 75 11))) ++ ((List.range' 86 10 ++ (List.range' 96 12 ++ List.range' 108 49)) ++ (List.range' 157 6 ++ (List.range' 163 14 ++ List.range' 177 6)))))

def packet2 : List Nat :=
  ((((List.range' 183 2 ++ (List.range' 185 5 ++ List.range' 190 11)) ++ (List.range' 201 3 ++ (List.range' 204 14 ++ List.range' 218 26))) ++ ((List.range' 244 10 ++ (List.range' 254 1 ++ List.range' 255 6)) ++ (List.range' 261 1 ++ (List.range' 262 2 ++ List.range' 264 2)))) ++ (((List.range' 266 6 ++ (List.range' 272 5 ++ List.range' 277 5)) ++ (List.range' 282 1 ++ (List.range' 283 1 ++ List.range' 284 2))) ++ ((List.range' 286 4 ++ (List.range' 290 12 ++ List.range' 302 5)) ++ (List.range' 307 3 ++ (List.range' 310 1 ++ List.range' 311 1)))))

def packet3 : List Nat :=
  ((((List.range' 312 6 ++ (List.range' 318 5 ++ List.range' 323 1)) ++ (List.range' 324 4 ++ (List.range' 328 1 ++ List.range' 329 2))) ++ ((List.range' 331 1 ++ (List.range' 332 1 ++ List.range' 333 5)) ++ (List.range' 338 6 ++ (List.range' 344 1 ++ List.range' 345 1)))) ++ (((List.range' 346 2 ++ (List.range' 348 1 ++ List.range' 349 1)) ++ (List.range' 350 2 ++ (List.range' 352 2 ++ List.range' 354 1))) ++ ((List.range' 355 1 ++ (List.range' 356 6 ++ List.range' 362 2)) ++ (List.range' 364 1 ++ (List.range' 365 8 ++ List.range' 373 5)))))

def packet4 : List Nat :=
  ((((List.range' 378 4 ++ (List.range' 382 1 ++ List.range' 383 1)) ++ (List.range' 384 3 ++ (List.range' 387 1 ++ List.range' 388 1))) ++ ((List.range' 389 3 ++ (List.range' 392 5 ++ List.range' 397 4)) ++ (List.range' 401 1 ++ (List.range' 402 2 ++ List.range' 404 5)))) ++ (((List.range' 409 3 ++ (List.range' 412 5 ++ List.range' 417 1)) ++ (List.range' 418 1 ++ (List.range' 419 1 ++ List.range' 420 3))) ++ ((List.range' 423 3 ++ (List.range' 426 6 ++ List.range' 432 2)) ++ (List.range' 434 13 ++ (List.range' 447 7 ++ List.range' 454 13)))))

def packet5 : List Nat :=
  ((((List.range' 467 14 ++ (List.range' 481 2 ++ List.range' 483 9)) ++ (List.range' 492 4 ++ (List.range' 496 6 ++ List.range' 502 2))) ++ ((List.range' 504 5 ++ (List.range' 509 3 ++ List.range' 512 16)) ++ (List.range' 528 2 ++ (List.range' 530 2 ++ List.range' 532 7)))) ++ (((List.range' 539 8 ++ (List.range' 547 7 ++ List.range' 554 2)) ++ (List.range' 556 2 ++ (List.range' 558 5 ++ List.range' 563 6))) ++ ((List.range' 569 3 ++ (List.range' 572 1 ++ List.range' 573 1)) ++ (List.range' 574 1 ++ (List.range' 575 1 ++ List.range' 576 1)))))

def packet6 : List Nat :=
  ((((List.range' 577 5 ++ (List.range' 582 1 ++ List.range' 583 4)) ++ (List.range' 587 2 ++ (List.range' 589 2 ++ List.range' 591 1))) ++ ((List.range' 592 1 ++ (List.range' 593 1 ++ List.range' 594 4)) ++ (List.range' 598 4 ++ (List.range' 602 7 ++ List.range' 609 2)))) ++ (((List.range' 611 1 ++ (List.range' 612 1 ++ List.range' 613 2)) ++ (List.range' 615 1 ++ (List.range' 616 2 ++ List.range' 618 2))) ++ ((List.range' 620 2 ++ (List.range' 622 2 ++ List.range' 624 2)) ++ (List.range' 626 3 ++ (List.range' 629 1 ++ List.range' 630 1)))))

def packet7 : List Nat :=
  ((((List.range' 631 1 ++ List.range' 632 1) ++ (List.range' 633 7 ++ List.range' 640 1)) ++ ((List.range' 641 1 ++ List.range' 642 3) ++ (List.range' 645 3 ++ List.range' 648 1))) ++ (((List.range' 649 1 ++ List.range' 650 3) ++ (List.range' 653 2 ++ List.range' 655 1)) ++ ((List.range' 656 3 ++ List.range' 659 1) ++ (List.range' 660 2 ++ List.range' 662 1))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 663 := by decide +kernel

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``partition] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumColumns1697
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1697

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62160,![0,5,1,2,3,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62289,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62061,![0,1,2,3,5,4]⟩,⟨62058,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62290,![5,0,1,2,3,4]⟩,⟨62161,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨62162,![0,5,1,2,3,4]⟩,⟨62089,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨62062,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

theorem columns_checked : validColumns cols = true := by decide +kernel

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``columns_checked] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumPilot1697
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1697

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 3,[⟨0,4432,3,false,false,60501⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 4,[⟨1,4433,4,false,false,60517⟩,⟨2,4434,6,true,true,60532⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 2) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,4,5,3]⟩,⟨60526,![0,1,2,4,5,3]⟩,⟨60534,![0,1,2,4,5,3]⟩,⟨60542,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60548,![0,1,2,4,5,3]⟩,⟨60552,![0,1,2,4,5,3]⟩,⟨60554,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,4,5,3]⟩,⟨60525,![0,1,2,4,5,3]⟩,⟨60533,![0,1,2,4,5,3]⟩,⟨60541,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60547,![0,1,2,4,5,3]⟩,⟨60551,![0,1,2,4,5,3]⟩,⟨60553,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 4,[⟨3,4437,6,true,true,60553⟩]⟩,
   ⟨.column 5,[⟨4,4443,3,true,false,62951⟩,⟨5,4444,5,true,true,60534⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 3 3) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60507,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60560,![0,1,2,4,5,3]⟩,⟨60572,![0,1,2,4,5,3]⟩,⟨60582,![0,1,2,4,5,3]⟩,⟨60590,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60601,![0,1,2,3,5,4]⟩,⟨60603,![0,1,2,3,5,4]⟩,⟨60605,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60559,![0,1,2,4,5,3]⟩,⟨60571,![0,1,2,4,5,3]⟩,⟨60581,![0,1,2,4,5,3]⟩,⟨60589,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60602,![0,1,2,3,5,4]⟩,⟨60604,![0,1,2,3,5,4]⟩,⟨60606,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 4,[⟨6,4447,6,true,true,60604⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 6 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.face 1,[⟨60,4627,5,false,false,12⟩,⟨61,4628,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨62,4629,5,false,false,18⟩,⟨63,4630,6,true,true,60501⟩]⟩,
   ⟨.face 3,[⟨64,4631,5,false,false,24⟩]⟩,
   ⟨.face 4,[⟨65,4634,6,true,true,60501⟩]⟩,
   ⟨.face 5,[⟨66,4637,6,true,true,60501⟩]⟩,
   ⟨.face 6,[⟨67,4642,5,false,false,42⟩,⟨68,4643,6,true,true,60501⟩]⟩,
   ⟨.face 7,[⟨69,4646,6,true,true,60501⟩]⟩,
   ⟨.face 16,[⟨70,4649,6,true,true,60501⟩]⟩,
   ⟨.face 17,[⟨71,4652,6,true,true,60501⟩]⟩,
   ⟨.face 18,[⟨72,4655,6,true,true,60501⟩]⟩,
   ⟨.face 19,[⟨73,4658,6,true,true,60501⟩]⟩,
   ⟨.face 37,[⟨74,4661,6,true,true,60501⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 60 15) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover3, ``cover40] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumStress1697
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1697

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame44 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,2,3,4,5]⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 1,[⟨108,4744,3,false,false,10⟩]⟩,
   ⟨.face 2,[⟨109,4745,3,false,false,16⟩,⟨110,4746,6,true,true,60517⟩]⟩,
   ⟨.face 3,[⟨111,4747,3,false,false,22⟩,⟨112,4748,6,true,true,60517⟩]⟩,
   ⟨.face 4,[⟨113,4749,3,false,false,28⟩,⟨114,4750,6,true,true,60517⟩]⟩,
   ⟨.face 5,[⟨115,4751,3,false,false,34⟩,⟨116,4752,6,true,true,60517⟩]⟩,
   ⟨.face 6,[⟨117,4753,3,false,false,40⟩,⟨118,4754,6,true,true,60517⟩]⟩,
   ⟨.face 7,[⟨119,4755,3,false,false,46⟩,⟨120,4756,6,true,true,60517⟩]⟩,
   ⟨.face 16,[⟨121,4757,3,false,false,100⟩,⟨122,4758,6,true,true,60517⟩]⟩,
   ⟨.face 17,[⟨123,4759,3,false,false,106⟩,⟨124,4760,6,true,true,60517⟩]⟩,
   ⟨.face 18,[⟨125,4761,3,false,false,112⟩,⟨126,4762,3,true,false,496⟩,⟨127,4763,6,true,true,60517⟩]⟩,
   ⟨.face 19,[⟨128,4764,3,false,false,118⟩,⟨129,4765,6,true,true,60517⟩]⟩,
   ⟨.face 20,[⟨130,4766,3,false,false,124⟩,⟨131,4767,6,true,true,60517⟩]⟩,
   ⟨.face 21,[⟨132,4768,3,false,false,130⟩,⟨133,4769,6,true,true,60517⟩]⟩,
   ⟨.face 22,[⟨134,4770,3,false,false,136⟩,⟨135,4771,6,true,true,60517⟩]⟩,
   ⟨.face 23,[⟨136,4772,3,false,false,142⟩,⟨137,4773,6,true,true,60517⟩]⟩,
   ⟨.face 34,[⟨138,4777,5,true,true,96440⟩,⟨139,4778,6,true,true,60517⟩]⟩,
   ⟨.face 36,[⟨140,4785,3,false,false,220⟩,⟨141,4786,5,false,true,96449⟩,⟨142,4787,5,true,true,96448⟩,⟨143,4788,6,true,true,60517⟩]⟩,
   ⟨.face 37,[⟨144,4791,3,false,false,226⟩]⟩,
   ⟨.face 38,[⟨145,4794,6,true,true,60517⟩]⟩,
   ⟨.face 48,[⟨146,4798,5,true,true,96496⟩,⟨147,4799,6,true,true,60517⟩]⟩,
   ⟨.face 49,[⟨148,4804,3,false,false,298⟩,⟨149,4805,6,true,true,60517⟩]⟩,
   ⟨.face 51,[⟨150,4809,3,false,false,310⟩,⟨151,4810,5,true,true,96508⟩]⟩,
   ⟨.face 52,[⟨152,4815,3,false,false,316⟩,⟨153,4816,6,true,true,60517⟩]⟩,
   ⟨.face 53,[⟨154,4819,6,true,true,60517⟩]⟩,
   ⟨.face 55,[⟨155,4822,3,false,false,334⟩]⟩,
   ⟨.face 59,[⟨156,4825,6,true,true,60517⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 108 49) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61479,![1,2,3,4,5,0]⟩,⟨61749,![1,2,3,4,5,0]⟩,⟨61921,![1,2,3,4,5,0]⟩,⟨62529,![1,2,3,4,5,0]⟩,⟨62033,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62056,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61480,![1,2,3,4,5,0]⟩,⟨61750,![1,2,3,4,5,0]⟩,⟨61922,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62034,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62055,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 61,[⟨662,6215,6,false,false,62056⟩]⟩]

theorem match183 : passed cols frame176 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 662 1) :=
  (batch columns_checked frame176_checked match183).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover44, ``cover183] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumPacked1697_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1697

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60564,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨60586,![0,1,2,4,5,3]⟩,⟨60596,![0,1,2,4,5,3]⟩,⟨60604,![0,1,2,4,5,3]⟩,⟨60608,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60611,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60563,![0,1,2,4,5,3]⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨60585,![0,1,2,4,5,3]⟩,⟨60595,![0,1,2,4,5,3]⟩,⟨60603,![0,1,2,4,5,3]⟩,⟨60607,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60612,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 5,[⟨7,4452,5,false,false,60575⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 7 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨60578,![0,1,2,4,5,3]⟩,⟨60588,![0,1,2,4,5,3]⟩,⟨60598,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨60610,![0,1,2,4,5,3]⟩,⟨60612,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨60577,![0,1,2,4,5,3]⟩,⟨60587,![0,1,2,4,5,3]⟩,⟨60597,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨60609,![0,1,2,4,5,3]⟩,⟨60611,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 2,[⟨8,4455,2,false,false,60516⟩]⟩,
   ⟨.column 4,[⟨9,4459,4,true,true,60566⟩,⟨10,4460,5,true,false,63543⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 8 3) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,3,4,5,2]⟩,⟨60555,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60613,![0,1,2,3,5,4]⟩,⟨60615,![0,1,2,3,5,4]⟩,⟨60617,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60619,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,3,4,5,2]⟩,⟨60556,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60614,![0,1,2,3,5,4]⟩,⟨60616,![0,1,2,3,5,4]⟩,⟨60618,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60620,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 2,[⟨11,4461,6,false,false,60615⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 11 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,3,4,5,2]⟩,⟨60609,![0,1,3,4,5,2]⟩,⟨60637,![0,1,3,4,5,2]⟩,⟨60663,![0,1,3,4,5,2]⟩,⟨60683,![0,1,3,4,5,2]⟩,⟨60695,![0,1,3,4,5,2]⟩,⟨60701,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60706,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60552,![0,1,3,4,5,2]⟩,⟨60610,![0,1,3,4,5,2]⟩,⟨60638,![0,1,3,4,5,2]⟩,⟨60664,![0,1,3,4,5,2]⟩,⟨60684,![0,1,3,4,5,2]⟩,⟨60696,![0,1,3,4,5,2]⟩,⟨60702,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60705,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 1,[⟨12,4464,6,true,true,60696⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 12 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,2,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60708,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60721,![0,1,2,3,5,4]⟩,⟨60723,![0,1,2,3,5,4]⟩,⟨60725,![0,1,2,3,5,4]⟩,⟨60727,![0,1,2,3,5,4]⟩,⟨60729,![0,1,2,3,5,4]⟩,⟨60731,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60707,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60722,![0,1,2,3,5,4]⟩,⟨60724,![0,1,2,3,5,4]⟩,⟨60726,![0,1,2,3,5,4]⟩,⟨60728,![0,1,2,3,5,4]⟩,⟨60730,![0,1,2,3,5,4]⟩,⟨60732,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 1,[⟨13,4465,1,true,true,60504⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 13 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,3,4,5]⟩,⟨60815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 5,[⟨14,4466,3,false,true,62071⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 14 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,2,5,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60530,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60727,![0,1,3,4,5,2]⟩,⟨60775,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60808,![0,1,2,4,5,3]⟩,⟨60814,![0,1,2,4,5,3]⟩,⟨60820,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60825,![0,1,2,3,5,4]⟩,⟨60827,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60529,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60728,![0,1,3,4,5,2]⟩,⟨60776,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60807,![0,1,2,4,5,3]⟩,⟨60813,![0,1,2,4,5,3]⟩,⟨60819,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60826,![0,1,2,3,5,4]⟩,⟨60828,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 1,[⟨15,4467,1,false,false,60529⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 15 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60763,![0,1,3,4,5,2]⟩,⟨60795,![0,1,3,4,5,2]⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨60845,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60872,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60764,![0,1,3,4,5,2]⟩,⟨60796,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60846,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62235,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 0,[⟨16,4469,4,false,false,66910⟩]⟩,
   ⟨.column 3,[⟨17,4474,3,true,true,60763⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 16 2) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def groups90 : List Group :=
  [⟨.face 63,[⟨355,5402,0,false,false,193446⟩]⟩]

theorem match90 : passed cols frame11 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 355 1) :=
  (batch columns_checked frame11_checked match90).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60876,![0,1,2,3,4,5]⟩,⟨60878,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62160,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,4,5]⟩,⟨60875,![0,1,2,3,4,5]⟩,⟨60877,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 5,[⟨18,4477,6,true,true,60875⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 18 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def groups92 : List Group :=
  [⟨.face 12,[⟨362,5427,1,true,true,74⟩]⟩,
   ⟨.face 13,[⟨363,5428,1,true,true,80⟩]⟩]

theorem match92 : passed cols frame12 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 362 2) :=
  (batch columns_checked frame12_checked match92).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62168,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60876,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60893,![0,1,2,3,5,4]⟩,⟨60897,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60902,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60875,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60894,![0,1,2,3,5,4]⟩,⟨60898,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60901,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 3,[⟨19,4479,5,true,true,67316⟩]⟩,
   ⟨.column 4,[⟨20,4482,6,true,true,60898⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 19 2) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def groups96 : List Group :=
  [⟨.face 34,[⟨378,5470,6,true,true,60901⟩]⟩,
   ⟨.face 37,[⟨379,5471,1,true,false,608⟩]⟩,
   ⟨.face 44,[⟨380,5473,3,true,true,199584⟩]⟩,
   ⟨.face 53,[⟨381,5476,6,true,true,60901⟩]⟩]

theorem match96 : passed cols frame13 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 378 4) :=
  (batch columns_checked frame13_checked match96).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,3,4,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60560,![0,2,3,4,5,1]⟩,⟨60712,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60878,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60884,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60895,![0,1,2,3,5,4]⟩,⟨60899,![0,1,2,3,5,4]⟩,⟨60901,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60559,![0,2,3,4,5,1]⟩,⟨60711,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60877,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60883,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60896,![0,1,2,3,5,4]⟩,⟨60900,![0,1,2,3,5,4]⟩,⟨60902,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 1,[⟨21,4485,1,false,false,60559⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 21 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,3,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60578,![0,2,3,4,5,1]⟩,⟨60732,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60881,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60918,![0,1,2,4,5,3]⟩,⟨60926,![0,1,2,4,5,3]⟩,⟨60936,![0,1,2,4,5,3]⟩,⟨60940,![0,1,2,4,5,3]⟩,⟨60942,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60577,![0,2,3,4,5,1]⟩,⟨60731,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60882,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60917,![0,1,2,4,5,3]⟩,⟨60925,![0,1,2,4,5,3]⟩,⟨60935,![0,1,2,4,5,3]⟩,⟨60939,![0,1,2,4,5,3]⟩,⟨60941,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 5,[⟨22,4494,2,true,true,67940⟩,⟨23,4495,4,true,true,67944⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 22 2) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62260,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60969,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60976,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62119,![0,2,3,4,5,1]⟩,⟨62194,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60970,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60975,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 3,[⟨24,4498,6,true,true,60970⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 24 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def groups103 : List Group :=
  [⟨.face 34,[⟨392,5527,6,false,false,60976⟩]⟩,
   ⟨.face 36,[⟨393,5530,6,false,false,60976⟩]⟩,
   ⟨.face 48,[⟨394,5535,4,true,true,197⟩]⟩,
   ⟨.face 51,[⟨395,5540,4,true,true,215⟩]⟩,
   ⟨.face 53,[⟨396,5545,4,true,true,227⟩]⟩]

theorem match103 : passed cols frame16 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 392 5) :=
  (batch columns_checked frame16_checked match103).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,3,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60598,![0,2,3,4,5,1]⟩,⟨60754,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60891,![0,1,3,4,5,2]⟩,⟨60925,![0,1,3,4,5,2]⟩,⟨60951,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60976,![0,1,2,4,5,3]⟩,⟨60982,![0,1,2,4,5,3]⟩,⟨60984,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60597,![0,2,3,4,5,1]⟩,⟨60753,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60892,![0,1,3,4,5,2]⟩,⟨60926,![0,1,3,4,5,2]⟩,⟨60952,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60975,![0,1,2,4,5,3]⟩,⟨60981,![0,1,2,4,5,3]⟩,⟨60983,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 2,[⟨25,4503,2,true,true,60754⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 25 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60897,![0,1,3,4,5,2]⟩,⟨60931,![0,1,3,4,5,2]⟩,⟨60957,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨60986,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60898,![0,1,3,4,5,2]⟩,⟨60932,![0,1,3,4,5,2]⟩,⟨60958,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60985,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 0,[⟨26,4507,4,true,true,68896⟩,⟨27,4508,6,true,true,60958⟩]⟩,
   ⟨.column 3,[⟨28,4513,6,false,false,60986⟩]⟩,
   ⟨.column 4,[⟨29,4515,5,false,true,68917⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 26 4) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def groups106 : List Group :=
  [⟨.face 50,[⟨402,5567,6,false,false,60992⟩]⟩,
   ⟨.face 60,[⟨403,5570,6,false,false,60992⟩]⟩]

theorem match106 : passed cols frame18 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 402 2) :=
  (batch columns_checked frame18_checked match106).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,3,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60606,![0,2,3,4,5,1]⟩,⟨60762,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60901,![0,1,3,4,5,2]⟩,⟨60935,![0,1,3,4,5,2]⟩,⟨60961,![0,1,3,4,5,2]⟩,⟨60975,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60990,![0,1,2,4,5,3]⟩,⟨60992,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60605,![0,2,3,4,5,1]⟩,⟨60761,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60902,![0,1,3,4,5,2]⟩,⟨60936,![0,1,3,4,5,2]⟩,⟨60962,![0,1,3,4,5,2]⟩,⟨60976,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60989,![0,1,2,4,5,3]⟩,⟨60991,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 1,[⟨30,4517,2,false,true,68977⟩]⟩,
   ⟨.column 2,[⟨31,4521,5,false,true,68985⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 30 2) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62209,![0,2,3,4,5,1]⟩,⟨60894,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61003,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61031,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60893,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61004,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61032,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 3,[⟨32,4524,3,true,true,60894⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 32 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def groups109 : List Group :=
  [⟨.face 4,[⟨412,5592,5,false,false,235106⟩]⟩,
   ⟨.face 36,[⟨413,5594,3,false,false,235406⟩]⟩,
   ⟨.face 38,[⟨414,5597,1,false,false,218⟩]⟩,
   ⟨.face 45,[⟨415,5598,1,false,false,272⟩,⟨416,5599,6,true,true,61035⟩]⟩]

theorem match109 : passed cols frame20 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 412 5) :=
  (batch columns_checked frame20_checked match109).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,4,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60634,![0,2,3,4,5,1]⟩,⟨60794,![0,2,3,4,5,1]⟩,⟨60902,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61009,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61021,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61036,![0,1,2,4,5,3]⟩,⟨61038,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60633,![0,2,3,4,5,1]⟩,⟨60793,![0,2,3,4,5,1]⟩,⟨60901,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61010,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61022,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61035,![0,1,2,4,5,3]⟩,⟨61037,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 1,[⟨33,4526,2,false,true,69885⟩]⟩,
   ⟨.column 2,[⟨34,4530,5,false,true,69893⟩]⟩,
   ⟨.column 3,[⟨35,4533,3,false,false,60901⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 33 3) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,5,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60660,![0,2,3,4,5,1]⟩,⟨60824,![0,2,3,4,5,1]⟩,⟨60936,![0,2,3,4,5,1]⟩,⟨61010,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61055,![0,1,3,4,5,2]⟩,⟨61067,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61080,![0,1,2,4,5,3]⟩,⟨61082,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60659,![0,2,3,4,5,1]⟩,⟨60823,![0,2,3,4,5,1]⟩,⟨60935,![0,2,3,4,5,1]⟩,⟨61009,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61056,![0,1,3,4,5,2]⟩,⟨61068,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61079,![0,1,2,4,5,3]⟩,⟨61081,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 3,[⟨36,4536,6,true,true,61079⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 36 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60958,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61100,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62231,![0,2,3,4,5,1]⟩,⟨60957,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62281,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 3,[⟨37,4539,6,false,false,61100⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 37 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62159,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨60978,![0,2,3,4,5,1]⟩,⟨61024,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61092,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61116,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60977,![0,2,3,4,5,1]⟩,⟨61023,![0,2,3,4,5,1]⟩,⟨62285,![0,2,3,4,5,1]⟩,⟨61091,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61115,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 0,[⟨38,4541,4,true,true,71848⟩]⟩,
   ⟨.column 3,[⟨39,4546,3,false,false,60977⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 38 2) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def groups116 : List Group :=
  [⟨.face 56,[⟨432,5658,2,true,true,339⟩,⟨433,5659,6,false,false,61116⟩]⟩]

theorem match116 : passed cols frame24 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 432 2) :=
  (batch columns_checked frame24_checked match116).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![0,7,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60696,![0,2,3,4,5,1]⟩,⟨60862,![0,2,3,4,5,1]⟩,⟨60982,![0,2,3,4,5,1]⟩,⟨61028,![0,2,3,4,5,1]⟩,⟨61072,![0,2,3,4,5,1]⟩,⟨61096,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61111,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61116,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60695,![0,2,3,4,5,1]⟩,⟨60861,![0,2,3,4,5,1]⟩,⟨60981,![0,2,3,4,5,1]⟩,⟨61027,![0,2,3,4,5,1]⟩,⟨61071,![0,2,3,4,5,1]⟩,⟨61095,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61112,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61115,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 4,[⟨40,4551,4,true,true,61028⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 40 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![0,7,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60698,![0,2,3,4,5,1]⟩,⟨60864,![0,2,3,4,5,1]⟩,⟨60984,![0,2,3,4,5,1]⟩,⟨61030,![0,2,3,4,5,1]⟩,⟨61074,![0,2,3,4,5,1]⟩,⟨61098,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61113,![0,1,3,4,5,2]⟩,⟨61115,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60697,![0,2,3,4,5,1]⟩,⟨60863,![0,2,3,4,5,1]⟩,⟨60983,![0,2,3,4,5,1]⟩,⟨61029,![0,2,3,4,5,1]⟩,⟨61073,![0,2,3,4,5,1]⟩,⟨61097,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61114,![0,1,3,4,5,2]⟩,⟨61116,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 3,[⟨41,4556,3,false,false,60983⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 41 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62235,![0,2,3,4,5,1]⟩,⟨60986,![0,2,3,4,5,1]⟩,⟨61032,![0,2,3,4,5,1]⟩,⟨61076,![0,2,3,4,5,1]⟩,⟨61100,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61118,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60985,![0,2,3,4,5,1]⟩,⟨61031,![0,2,3,4,5,1]⟩,⟨61075,![0,2,3,4,5,1]⟩,⟨61099,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61117,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨42,4558,4,false,false,72030⟩]⟩,
   ⟨.column 3,[⟨43,4563,3,true,true,60986⟩]⟩,
   ⟨.column 4,[⟨44,4565,5,true,false,72051⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 42 3) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![0,8,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60702,![0,2,3,4,5,1]⟩,⟨60868,![0,2,3,4,5,1]⟩,⟨60990,![0,2,3,4,5,1]⟩,⟨61036,![0,2,3,4,5,1]⟩,⟨61080,![0,2,3,4,5,1]⟩,⟨61104,![0,2,3,4,5,1]⟩,⟨61112,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61118,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60701,![0,2,3,4,5,1]⟩,⟨60867,![0,2,3,4,5,1]⟩,⟨60989,![0,2,3,4,5,1]⟩,⟨61035,![0,2,3,4,5,1]⟩,⟨61079,![0,2,3,4,5,1]⟩,⟨61103,![0,2,3,4,5,1]⟩,⟨61111,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61117,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 4,[⟨45,4570,4,false,false,61035⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 45 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![0,8,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60704,![0,2,3,4,5,1]⟩,⟨60870,![0,2,3,4,5,1]⟩,⟨60992,![0,2,3,4,5,1]⟩,⟨61038,![0,2,3,4,5,1]⟩,⟨61082,![0,2,3,4,5,1]⟩,⟨61106,![0,2,3,4,5,1]⟩,⟨61114,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61117,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60703,![0,2,3,4,5,1]⟩,⟨60869,![0,2,3,4,5,1]⟩,⟨60991,![0,2,3,4,5,1]⟩,⟨61037,![0,2,3,4,5,1]⟩,⟨61081,![0,2,3,4,5,1]⟩,⟨61105,![0,2,3,4,5,1]⟩,⟨61113,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61118,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 3,[⟨46,4575,3,true,true,60992⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 46 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,2,10,11,12],
   fun i b => (if b then ![⟨60553,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,3,4,5,2]⟩,⟨61193,![0,1,3,4,5,2]⟩,⟨61207,![0,1,3,4,5,2]⟩,⟨61219,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61227,![0,1,3,4,5,2]⟩,⟨61229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60554,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,3,4,5,2]⟩,⟨61194,![0,1,3,4,5,2]⟩,⟨61208,![0,1,3,4,5,2]⟩,⟨61220,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61228,![0,1,3,4,5,2]⟩,⟨61230,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨47,4578,0,true,true,60553⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 47 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,3,10,11,12],
   fun i b => (if b then ![⟨60611,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61166,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61271,![0,1,3,4,5,2]⟩,⟨61305,![0,1,3,4,5,2]⟩,⟨61329,![0,1,3,4,5,2]⟩,⟨61345,![0,1,3,4,5,2]⟩,⟨61353,![0,1,3,4,5,2]⟩,⟨61355,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60612,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61165,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61272,![0,1,3,4,5,2]⟩,⟨61306,![0,1,3,4,5,2]⟩,⟨61330,![0,1,3,4,5,2]⟩,⟨61346,![0,1,3,4,5,2]⟩,⟨61354,![0,1,3,4,5,2]⟩,⟨61356,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 0,[⟨48,4581,6,true,true,61330⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 48 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨60739,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61509,![0,1,3,4,5,2]⟩,⟨62438,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61590,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61596,![0,1,2,3,4,5]⟩]
        else ![⟨60740,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62448,![0,1,2,4,5,3]⟩,⟨61589,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 2,[⟨49,4584,1,false,false,62160⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 49 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![2,3,7,9,11],
   fun i b => (if b then ![⟨60747,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61573,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62449,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61605,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61610,![0,1,2,3,4,5]⟩]
        else ![⟨60748,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,3,4,5,2]⟩,⟨61574,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61606,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 4,[⟨50,4590,0,true,false,80071⟩,⟨51,4591,6,true,true,61606⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 50 2) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![2,7,10,11,12],
   fun i b => (if b then ![⟨60863,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61612,![0,2,3,4,5,1]⟩,⟨61684,![0,2,3,4,5,1]⟩,⟨61718,![0,2,3,4,5,1]⟩,⟨61740,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61755,![0,1,3,4,5,2]⟩,⟨61757,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60864,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61611,![0,2,3,4,5,1]⟩,⟨61683,![0,2,3,4,5,1]⟩,⟨61717,![0,2,3,4,5,1]⟩,⟨61739,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61756,![0,1,3,4,5,2]⟩,⟨61758,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 0,[⟨52,4594,0,false,false,60864⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 52 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![2,9,10,11,12],
   fun i b => (if b then ![⟨60871,![1,2,3,4,5,0]⟩,⟨61229,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61622,![0,2,3,4,5,1]⟩,⟨61692,![0,2,3,4,5,1]⟩,⟨61728,![0,2,3,4,5,1]⟩,⟨61748,![0,2,3,4,5,1]⟩,⟨61758,![0,2,3,4,5,1]⟩,⟨61760,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60872,![1,2,3,4,5,0]⟩,⟨61230,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61621,![0,2,3,4,5,1]⟩,⟨61691,![0,2,3,4,5,1]⟩,⟨61727,![0,2,3,4,5,1]⟩,⟨61747,![0,2,3,4,5,1]⟩,⟨61757,![0,2,3,4,5,1]⟩,⟨61759,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 0,[⟨53,4597,6,false,false,61748⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 53 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![4,7,10,11,12],
   fun i b => (if b then ![⟨61029,![1,2,3,4,5,0]⟩,⟨61413,![1,2,3,4,5,0]⟩,⟨61683,![1,2,3,4,5,0]⟩,⟨61833,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61966,![0,2,3,4,5,1]⟩,⟨61990,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62005,![0,1,3,4,5,2]⟩,⟨62007,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61030,![1,2,3,4,5,0]⟩,⟨61414,![1,2,3,4,5,0]⟩,⟨61684,![1,2,3,4,5,0]⟩,⟨61834,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61965,![0,2,3,4,5,1]⟩,⟨61989,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62006,![0,1,3,4,5,2]⟩,⟨62008,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 4,[⟨54,4603,0,true,false,89951⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 54 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![4,8,10,11,12],
   fun i b => (if b then ![⟨61037,![1,2,3,4,5,0]⟩,⟨61419,![1,2,3,4,5,0]⟩,⟨61689,![1,2,3,4,5,0]⟩,⟨61841,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61974,![0,2,3,4,5,1]⟩,⟨61998,![0,2,3,4,5,1]⟩,⟨62006,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62009,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61038,![1,2,3,4,5,0]⟩,⟨61420,![1,2,3,4,5,0]⟩,⟨61690,![1,2,3,4,5,0]⟩,⟨61842,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61973,![0,2,3,4,5,1]⟩,⟨61997,![0,2,3,4,5,1]⟩,⟨62005,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62010,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 2,[⟨55,4607,5,true,false,90115⟩]⟩,
   ⟨.column 4,[⟨56,4613,0,false,true,90129⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 55 2) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![5,8,10,11,12],
   fun i b => (if b then ![⟨61081,![1,2,3,4,5,0]⟩,⟨61455,![1,2,3,4,5,0]⟩,⟨61725,![1,2,3,4,5,0]⟩,⟨61891,![1,2,3,4,5,0]⟩,⟨61973,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62030,![0,2,3,4,5,1]⟩,⟨62040,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62043,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61082,![1,2,3,4,5,0]⟩,⟨61456,![1,2,3,4,5,0]⟩,⟨61726,![1,2,3,4,5,0]⟩,⟨61892,![1,2,3,4,5,0]⟩,⟨61974,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62029,![0,2,3,4,5,1]⟩,⟨62039,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62044,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 4,[⟨57,4617,0,false,true,91405⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 57 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![6,8,10,11,12],
   fun i b => (if b then ![⟨61105,![1,2,3,4,5,0]⟩,⟨61475,![1,2,3,4,5,0]⟩,⟨61745,![1,2,3,4,5,0]⟩,⟨61917,![1,2,3,4,5,0]⟩,⟨61997,![1,2,3,4,5,0]⟩,⟨62029,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62050,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62053,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61106,![1,2,3,4,5,0]⟩,⟨61476,![1,2,3,4,5,0]⟩,⟨61746,![1,2,3,4,5,0]⟩,⟨61918,![1,2,3,4,5,0]⟩,⟨61998,![1,2,3,4,5,0]⟩,⟨62030,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62049,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62054,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 1,[⟨58,4621,6,true,true,62049⟩]⟩,
   ⟨.column 2,[⟨59,4626,2,true,true,61745⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 58 2) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover7, ``cover8, ``cover9, ``cover10, ``cover11, ``cover90, ``cover12, ``cover92, ``cover13, ``cover96, ``cover14, ``cover15, ``cover16, ``cover103, ``cover17, ``cover18, ``cover106, ``cover19, ``cover20, ``cover109, ``cover21, ``cover22, ``cover23, ``cover24, ``cover116, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37, ``cover38, ``cover39] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame41 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62062,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.face 2,[⟨75,4662,4,false,true,401⟩,⟨76,4663,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨77,4664,4,false,true,413⟩,⟨78,4665,6,false,false,60504⟩]⟩,
   ⟨.face 6,[⟨79,4666,6,false,false,60504⟩]⟩,
   ⟨.face 32,[⟨80,4669,4,false,true,581⟩,⟨81,4670,6,false,false,60504⟩]⟩,
   ⟨.face 36,[⟨82,4673,6,false,false,60504⟩]⟩,
   ⟨.face 38,[⟨83,4677,6,false,false,60504⟩]⟩,
   ⟨.face 52,[⟨84,4680,6,false,false,60504⟩]⟩,
   ⟨.face 63,[⟨85,4687,4,true,true,287⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 75 11) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62065,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.face 17,[⟨86,4690,6,true,true,60513⟩]⟩,
   ⟨.face 18,[⟨87,4691,5,true,false,498⟩,⟨88,4692,6,true,true,60513⟩]⟩,
   ⟨.face 19,[⟨89,4696,6,true,true,60513⟩]⟩,
   ⟨.face 24,[⟨90,4699,6,true,true,60513⟩]⟩,
   ⟨.face 49,[⟨91,4703,0,true,false,95823⟩,⟨92,4704,6,true,true,60513⟩]⟩,
   ⟨.face 56,[⟨93,4707,5,false,false,150⟩,⟨94,4708,6,false,false,60514⟩]⟩,
   ⟨.face 57,[⟨95,4713,5,false,false,156⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 86 10) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62066,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62069,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 0,[⟨96,4716,4,true,true,5⟩,⟨97,4717,6,true,true,60515⟩]⟩,
   ⟨.face 33,[⟨98,4720,4,false,true,587⟩]⟩,
   ⟨.face 34,[⟨99,4721,4,true,true,209⟩,⟨100,4722,6,false,false,60516⟩]⟩,
   ⟨.face 35,[⟨101,4725,6,false,false,60516⟩]⟩,
   ⟨.face 38,[⟨102,4728,6,false,false,60516⟩]⟩,
   ⟨.face 52,[⟨103,4733,4,false,true,605⟩,⟨104,4734,4,true,true,221⟩,⟨105,4735,6,false,false,60516⟩]⟩,
   ⟨.face 53,[⟨106,4740,4,true,true,227⟩]⟩,
   ⟨.face 54,[⟨107,4743,6,false,false,60516⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 96 12) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62072,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62074,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.face 9,[⟨157,4826,5,true,true,60⟩]⟩,
   ⟨.face 11,[⟨158,4827,5,true,true,72⟩]⟩,
   ⟨.face 25,[⟨159,4830,6,false,false,60522⟩]⟩,
   ⟨.face 27,[⟨160,4833,6,false,false,60522⟩]⟩,
   ⟨.face 32,[⟨161,4836,5,true,true,6⟩]⟩,
   ⟨.face 34,[⟨162,4839,6,false,false,60522⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 157 6) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62075,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62071,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 0,[⟨163,4842,6,true,true,60525⟩]⟩,
   ⟨.face 33,[⟨164,4843,3,false,false,202⟩]⟩,
   ⟨.face 34,[⟨165,4844,3,false,false,208⟩,⟨166,4845,6,true,true,60525⟩]⟩,
   ⟨.face 35,[⟨167,4846,3,false,false,214⟩]⟩,
   ⟨.face 36,[⟨168,4849,6,true,true,60525⟩]⟩,
   ⟨.face 37,[⟨169,4852,6,true,true,60525⟩]⟩,
   ⟨.face 46,[⟨170,4855,3,false,false,232⟩]⟩,
   ⟨.face 48,[⟨171,4858,3,false,false,292⟩]⟩,
   ⟨.face 50,[⟨172,4861,3,false,false,304⟩]⟩,
   ⟨.face 56,[⟨173,4864,6,true,true,60525⟩]⟩,
   ⟨.face 57,[⟨174,4867,6,true,true,60525⟩]⟩,
   ⟨.face 58,[⟨175,4870,6,true,true,60525⟩]⟩,
   ⟨.face 59,[⟨176,4873,6,true,true,60525⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 163 14) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62076,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62078,![0,1,2,3,4,5]⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 10,[⟨177,4874,4,true,false,449⟩,⟨178,4875,6,true,true,60529⟩]⟩,
   ⟨.face 12,[⟨179,4876,4,true,false,461⟩,⟨180,4877,6,true,true,60529⟩]⟩,
   ⟨.face 14,[⟨181,4878,6,true,true,60529⟩]⟩,
   ⟨.face 63,[⟨182,4883,4,false,false,287⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 177 6) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62079,![0,1,2,3,4,5]⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 48,[⟨183,4886,6,false,false,60532⟩]⟩,
   ⟨.face 55,[⟨184,4889,3,true,true,334⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 183 2) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,4,5,3]⟩,⟨62071,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62077,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,5,4]⟩,⟨62079,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60534,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60533,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 32,[⟨185,4894,6,false,false,60534⟩]⟩,
   ⟨.face 34,[⟨186,4899,6,false,false,60534⟩]⟩,
   ⟨.face 36,[⟨187,4904,6,false,false,60534⟩]⟩,
   ⟨.face 62,[⟨188,4908,4,true,true,99616⟩]⟩,
   ⟨.face 63,[⟨189,4915,6,true,true,60533⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 185 5) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60550,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62074,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62082,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 26,[⟨190,4916,5,false,false,162⟩,⟨191,4917,5,true,false,546⟩,⟨192,4918,6,true,true,60549⟩]⟩,
   ⟨.face 27,[⟨193,4921,6,true,true,60549⟩]⟩,
   ⟨.face 28,[⟨194,4924,5,true,false,558⟩,⟨195,4925,6,true,true,60549⟩]⟩,
   ⟨.face 48,[⟨196,4928,5,true,false,486⟩,⟨197,4929,6,true,true,60549⟩]⟩,
   ⟨.face 57,[⟨198,4934,5,false,false,156⟩,⟨199,4935,6,true,true,60549⟩]⟩,
   ⟨.face 62,[⟨200,4938,6,false,false,60550⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 190 11) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62083,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62086,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60552,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62078,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 42,[⟨201,4939,4,false,true,641⟩,⟨202,4940,6,false,false,60552⟩]⟩,
   ⟨.face 63,[⟨203,4945,4,true,true,287⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 201 3) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60554,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62075,![0,1,2,4,5,3]⟩,⟨62079,![0,1,2,4,5,3]⟩,⟨62084,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60553,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 18,[⟨204,4947,5,false,false,104570⟩]⟩,
   ⟨.face 34,[⟨205,4950,6,true,true,60553⟩]⟩,
   ⟨.face 38,[⟨206,4955,3,true,false,616⟩]⟩,
   ⟨.face 40,[⟨207,4958,3,false,false,196⟩]⟩,
   ⟨.face 49,[⟨208,4961,6,true,true,60553⟩]⟩,
   ⟨.face 50,[⟨209,4962,3,false,false,304⟩,⟨210,4963,3,true,false,688⟩,⟨211,4964,6,false,false,60554⟩,⟨212,4965,6,true,true,60553⟩]⟩,
   ⟨.face 51,[⟨213,4968,6,true,true,60553⟩]⟩,
   ⟨.face 52,[⟨214,4971,6,true,true,60553⟩]⟩,
   ⟨.face 57,[⟨215,4976,3,false,false,298⟩,⟨216,4977,6,true,true,60553⟩]⟩,
   ⟨.face 59,[⟨217,4980,6,true,true,60553⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 204 14) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩,⟨60556,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60555,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 1,[⟨218,4981,6,false,false,60556⟩]⟩,
   ⟨.face 3,[⟨219,4984,6,false,false,60556⟩]⟩,
   ⟨.face 8,[⟨220,4985,6,false,false,60556⟩]⟩,
   ⟨.face 9,[⟨221,4986,6,false,false,60556⟩]⟩,
   ⟨.face 11,[⟨222,4989,6,false,false,60556⟩]⟩,
   ⟨.face 16,[⟨223,4990,2,true,true,99⟩,⟨224,4991,6,false,false,60556⟩]⟩,
   ⟨.face 17,[⟨225,4992,2,true,true,105⟩,⟨226,4993,6,false,false,60556⟩]⟩,
   ⟨.face 24,[⟨227,4994,2,true,true,147⟩,⟨228,4995,6,false,false,60556⟩]⟩,
   ⟨.face 25,[⟨229,4996,2,true,true,153⟩,⟨230,4997,6,false,false,60556⟩]⟩,
   ⟨.face 32,[⟨231,5000,6,false,false,60556⟩]⟩,
   ⟨.face 36,[⟨232,5003,2,true,true,195⟩]⟩,
   ⟨.face 37,[⟨233,5006,2,true,true,201⟩]⟩,
   ⟨.face 44,[⟨234,5009,2,true,true,243⟩]⟩,
   ⟨.face 45,[⟨235,5012,2,true,true,249⟩]⟩,
   ⟨.face 46,[⟨236,5017,2,true,true,255⟩]⟩,
   ⟨.face 52,[⟨237,5022,2,true,true,291⟩,⟨238,5023,6,false,false,60556⟩]⟩,
   ⟨.face 53,[⟨239,5028,2,true,true,297⟩,⟨240,5029,6,false,false,60556⟩]⟩,
   ⟨.face 56,[⟨241,5032,2,true,true,339⟩]⟩,
   ⟨.face 60,[⟨242,5037,2,true,true,339⟩,⟨243,5038,6,false,false,60556⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 218 26) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60560,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60559,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 0,[⟨244,5041,5,false,false,6⟩]⟩,
   ⟨.face 5,[⟨245,5042,5,true,false,420⟩,⟨246,5043,6,true,true,60559⟩]⟩,
   ⟨.face 6,[⟨247,5046,5,false,false,42⟩]⟩,
   ⟨.face 12,[⟨248,5049,6,true,true,60559⟩]⟩,
   ⟨.face 20,[⟨249,5052,6,true,true,60559⟩]⟩,
   ⟨.face 21,[⟨250,5055,6,true,true,60559⟩]⟩,
   ⟨.face 28,[⟨251,5060,6,true,true,60559⟩]⟩,
   ⟨.face 46,[⟨252,5065,5,false,false,90⟩]⟩,
   ⟨.face 52,[⟨253,5068,5,false,false,126⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 244 10) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,3,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60564,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,4,5]⟩,⟨60563,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 17,[⟨254,5071,6,false,false,60564⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 254 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60566,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62093,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62096,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 33,[⟨255,5072,2,true,true,201⟩,⟨256,5073,6,false,false,60566⟩]⟩,
   ⟨.face 34,[⟨257,5076,6,false,false,60566⟩]⟩,
   ⟨.face 35,[⟨258,5079,6,false,false,60566⟩]⟩,
   ⟨.face 44,[⟨259,5082,6,false,false,60566⟩]⟩,
   ⟨.face 45,[⟨260,5085,6,false,false,60566⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 255 6) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,2,3,4,5]⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 17,[⟨261,5086,2,false,false,105⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 261 1) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62100,![0,1,2,3,5,4]⟩,⟨62103,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨62107,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 48,[⟨262,5091,6,true,true,60577⟩]⟩,
   ⟨.face 60,[⟨263,5098,6,true,true,60577⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 262 2) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62111,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62119,![0,1,2,3,5,4]⟩,⟨60591,![0,1,2,3,5,4]⟩,⟨62121,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 0,[⟨264,5103,6,true,true,60597⟩]⟩,
   ⟨.face 34,[⟨265,5106,6,true,true,60597⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 264 2) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62095,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62113,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60604,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60603,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 0,[⟨266,5111,5,true,true,6⟩]⟩,
   ⟨.face 4,[⟨267,5114,5,true,true,30⟩]⟩,
   ⟨.face 21,[⟨268,5117,6,false,false,60604⟩]⟩,
   ⟨.face 53,[⟨269,5120,6,false,false,60604⟩]⟩,
   ⟨.face 56,[⟨270,5125,5,true,true,150⟩]⟩,
   ⟨.face 60,[⟨271,5128,5,true,true,174⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 266 6) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60599,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60606,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62114,![0,1,2,4,5,3]⟩,⟨62119,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60600,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60605,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 37,[⟨272,5131,6,true,true,60605⟩]⟩,
   ⟨.face 38,[⟨273,5134,6,true,true,60605⟩]⟩,
   ⟨.face 48,[⟨274,5137,4,false,false,197⟩]⟩,
   ⟨.face 53,[⟨275,5140,6,false,false,60606⟩]⟩,
   ⟨.face 54,[⟨276,5143,6,true,true,60605⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 272 5) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover41, ``cover42, ``cover43, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame62 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,4,5,3]⟩,⟨62107,![0,1,2,4,5,3]⟩,⟨62116,![0,1,2,4,5,3]⟩,⟨62121,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62123,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 20,[⟨277,5146,2,true,true,99⟩]⟩,
   ⟨.face 36,[⟨278,5149,2,true,true,195⟩]⟩,
   ⟨.face 49,[⟨279,5152,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨280,5155,2,true,true,303⟩]⟩,
   ⟨.face 53,[⟨281,5158,2,true,true,297⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 277 5) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,4,5]⟩,⟨60616,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 55,[⟨282,5161,3,false,false,334⟩]⟩]

theorem match63 : passed cols frame63 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 282 1) :=
  (batch columns_checked frame63_checked match63).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,2,3,4,5]⟩,⟨60618,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60617,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 57,[⟨283,5164,6,false,false,60618⟩]⟩]

theorem match64 : passed cols frame64 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 283 1) :=
  (batch columns_checked frame64_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,3,4,5,2]⟩,⟨62089,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,5,4]⟩,⟨62127,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 49,[⟨284,5169,6,true,true,60619⟩]⟩,
   ⟨.face 60,[⟨285,5173,2,false,false,122758⟩]⟩]

theorem match65 : passed cols frame65 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 284 2) :=
  (batch columns_checked frame65_checked match65).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60630,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62072,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60629,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 13,[⟨286,5174,5,false,false,84⟩,⟨287,5175,6,true,true,60629⟩]⟩,
   ⟨.face 29,[⟨288,5178,6,true,true,60629⟩]⟩,
   ⟨.face 47,[⟨289,5181,6,true,true,60629⟩]⟩]

theorem match66 : passed cols frame66 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 286 4) :=
  (batch columns_checked frame66_checked match66).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62126,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 21,[⟨290,5186,6,false,false,60634⟩]⟩,
   ⟨.face 33,[⟨291,5189,3,true,true,202⟩]⟩,
   ⟨.face 37,[⟨292,5190,3,true,true,226⟩,⟨293,5191,6,false,false,60634⟩]⟩,
   ⟨.face 46,[⟨294,5194,3,true,true,232⟩]⟩,
   ⟨.face 47,[⟨295,5197,3,true,true,238⟩]⟩,
   ⟨.face 48,[⟨296,5202,6,false,false,60634⟩]⟩,
   ⟨.face 49,[⟨297,5207,6,false,false,60634⟩]⟩,
   ⟨.face 60,[⟨298,5210,3,false,true,700⟩,⟨299,5211,6,false,false,60634⟩]⟩,
   ⟨.face 61,[⟨300,5214,3,false,true,706⟩,⟨301,5215,6,false,false,60634⟩]⟩]

theorem match67 : passed cols frame67 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 290 12) :=
  (batch columns_checked frame67_checked match67).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62131,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60638,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62096,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60637,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 32,[⟨302,5218,6,true,true,60637⟩]⟩,
   ⟨.face 41,[⟨303,5219,2,false,false,249⟩,⟨304,5220,6,true,true,60637⟩]⟩,
   ⟨.face 47,[⟨305,5223,6,true,true,60637⟩]⟩,
   ⟨.face 57,[⟨306,5226,2,false,false,345⟩]⟩]

theorem match68 : passed cols frame68 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 302 5) :=
  (batch columns_checked frame68_checked match68).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,4,5]⟩,⟨60662,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 0,[⟨307,5227,2,true,true,3⟩]⟩,
   ⟨.face 15,[⟨308,5230,6,false,false,60662⟩]⟩,
   ⟨.face 25,[⟨309,5231,6,false,false,60662⟩]⟩]

theorem match69 : passed cols frame69 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 307 3) :=
  (batch columns_checked frame69_checked match69).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60700,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62133,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60699,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 52,[⟨310,5234,6,true,true,60699⟩]⟩]

theorem match70 : passed cols frame70 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 310 1) :=
  (batch columns_checked frame70_checked match70).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60599,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62153,![0,1,3,4,5,2]⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60702,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,3,4,5,2]⟩,⟨60600,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60701,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 63,[⟨311,5239,4,true,true,287⟩]⟩]

theorem match71 : passed cols frame71 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 311 1) :=
  (batch columns_checked frame71_checked match71).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60704,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62134,![0,1,3,4,5,2]⟩,⟨62145,![0,1,3,4,5,2]⟩,⟨62154,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60703,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 20,[⟨312,5242,6,true,true,60703⟩]⟩,
   ⟨.face 36,[⟨313,5245,6,true,true,60703⟩]⟩,
   ⟨.face 44,[⟨314,5248,3,false,false,220⟩]⟩,
   ⟨.face 46,[⟨315,5253,3,false,false,232⟩]⟩,
   ⟨.face 48,[⟨316,5256,6,true,true,60703⟩]⟩,
   ⟨.face 53,[⟨317,5259,6,true,true,60703⟩]⟩]

theorem match72 : passed cols frame72 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 312 6) :=
  (batch columns_checked frame72_checked match72).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62123,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,3,4,5,2]⟩,⟨62146,![0,1,3,4,5,2]⟩,⟨62155,![0,1,3,4,5,2]⟩,⟨62159,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 28,[⟨318,5262,6,false,false,60706⟩]⟩,
   ⟨.face 57,[⟨319,5267,2,true,true,345⟩,⟨320,5268,6,false,false,60706⟩]⟩,
   ⟨.face 61,[⟨321,5271,6,false,false,60706⟩]⟩,
   ⟨.face 62,[⟨322,5274,6,false,false,60706⟩]⟩]

theorem match73 : passed cols frame73 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 318 5) :=
  (batch columns_checked frame73_checked match73).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60708,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62160,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,4,5]⟩,⟨60707,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 38,[⟨323,5279,1,false,false,218⟩]⟩]

theorem match74 : passed cols frame74 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 323 1) :=
  (batch columns_checked frame74_checked match74).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62164,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60710,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62165,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60709,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 0,[⟨324,5280,5,true,true,6⟩,⟨325,5281,6,false,false,60710⟩]⟩,
   ⟨.face 3,[⟨326,5282,6,false,false,60710⟩]⟩,
   ⟨.face 26,[⟨327,5287,6,false,false,60710⟩]⟩]

theorem match75 : passed cols frame75 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 324 4) :=
  (batch columns_checked frame75_checked match75).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62057,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62163,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62166,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62168,![0,1,2,3,4,5]⟩,⟨60712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62167,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 34,[⟨328,5292,6,true,true,60711⟩]⟩]

theorem match76 : passed cols frame76 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 328 1) :=
  (batch columns_checked frame76_checked match76).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨60715,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60720,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62168,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60716,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60719,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 33,[⟨329,5293,1,false,false,200⟩]⟩,
   ⟨.face 43,[⟨330,5296,6,true,true,60719⟩]⟩]

theorem match77 : passed cols frame77 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 329 2) :=
  (batch columns_checked frame77_checked match77).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62171,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62176,![0,1,2,3,4,5]⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 38,[⟨331,5299,6,true,true,60723⟩]⟩]

theorem match78 : passed cols frame78 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 331 1) :=
  (batch columns_checked frame78_checked match78).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62173,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62178,![0,1,2,3,5,4]⟩,⟨62180,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62182,![0,1,2,3,4,5]⟩,⟨60730,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60729,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 63,[⟨332,5308,1,true,true,368⟩]⟩]

theorem match79 : passed cols frame79 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 332 1) :=
  (batch columns_checked frame79_checked match79).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62062,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨62179,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60732,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62174,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62181,![0,1,2,3,5,4]⟩,⟨62182,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60731,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 38,[⟨333,5316,1,true,true,153780⟩,⟨334,5317,6,true,true,60731⟩]⟩,
   ⟨.face 49,[⟨335,5324,6,false,false,60732⟩]⟩,
   ⟨.face 54,[⟨336,5330,1,true,true,154004⟩]⟩,
   ⟨.face 56,[⟨337,5337,6,false,false,60732⟩]⟩]

theorem match80 : passed cols frame80 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 333 5) :=
  (batch columns_checked frame80_checked match80).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62186,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62194,![0,1,2,3,5,4]⟩,⟨60747,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60754,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60748,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60753,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 0,[⟨338,5340,4,true,true,5⟩]⟩,
   ⟨.face 32,[⟨339,5341,4,false,true,581⟩,⟨340,5342,4,true,true,197⟩,⟨341,5343,6,false,false,60754⟩]⟩,
   ⟨.face 33,[⟨342,5346,4,false,true,587⟩]⟩,
   ⟨.face 38,[⟨343,5349,4,true,true,233⟩]⟩]

theorem match81 : passed cols frame81 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 338 6) :=
  (batch columns_checked frame81_checked match81).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60716,![0,1,2,4,5,3]⟩,⟨62182,![0,1,2,4,5,3]⟩,⟨60740,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60764,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60715,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60739,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62197,![0,1,2,4,5,3]⟩,⟨60763,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 56,[⟨344,5352,6,true,true,60769⟩]⟩]

theorem match82 : passed cols frame82 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 344 1) :=
  (batch columns_checked frame82_checked match82).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62207,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60788,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62198,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60787,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 32,[⟨345,5353,6,true,true,60787⟩]⟩]

theorem match83 : passed cols frame83 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 345 1) :=
  (batch columns_checked frame83_checked match83).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62170,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62209,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60795,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60800,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60796,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 38,[⟨346,5358,1,true,true,218⟩]⟩,
   ⟨.face 41,[⟨347,5359,6,false,false,60800⟩]⟩]

theorem match84 : passed cols frame84 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 346 2) :=
  (batch columns_checked frame84_checked match84).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60814,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62211,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62218,![0,1,2,3,4,5]⟩,⟨60813,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 54,[⟨348,5364,6,true,true,60813⟩]⟩]

theorem match85 : passed cols frame85 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 348 1) :=
  (batch columns_checked frame85_checked match85).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62215,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62220,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,4,5]⟩,⟨60825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 63,[⟨349,5371,1,false,false,368⟩]⟩]

theorem match86 : passed cols frame86 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 349 1) :=
  (batch columns_checked frame86_checked match86).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62216,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60828,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62078,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62181,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,4,5,3]⟩,⟨62221,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60827,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 38,[⟨350,5379,1,false,false,179402⟩]⟩,
   ⟨.face 56,[⟨351,5384,6,true,true,60827⟩]⟩]

theorem match87 : passed cols frame87 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 350 2) :=
  (batch columns_checked frame87_checked match87).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60830,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62079,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62182,![0,1,3,4,5,2]⟩,⟨62203,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62217,![0,1,2,4,5,3]⟩,⟨62219,![0,1,2,4,5,3]⟩,⟨62222,![0,1,2,4,5,3]⟩,⟨62223,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60829,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 48,[⟨352,5389,6,true,true,60829⟩]⟩,
   ⟨.face 63,[⟨353,5397,1,false,false,180642⟩]⟩]

theorem match88 : passed cols frame88 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 352 2) :=
  (batch columns_checked frame88_checked match88).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62207,![0,1,3,4,5,2]⟩,⟨62219,![0,1,3,4,5,2]⟩,⟨62228,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60864,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60863,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 48,[⟨354,5398,6,false,false,60864⟩]⟩]

theorem match89 : passed cols frame89 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 354 1) :=
  (batch columns_checked frame89_checked match89).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60874,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62088,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,3,4,5]⟩,⟨60873,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 3,[⟨356,5403,6,true,true,60873⟩]⟩,
   ⟨.face 37,[⟨357,5408,2,false,false,201⟩]⟩,
   ⟨.face 43,[⟨358,5411,6,true,true,60873⟩]⟩,
   ⟨.face 44,[⟨359,5416,2,false,false,243⟩]⟩,
   ⟨.face 45,[⟨360,5421,2,false,false,249⟩]⟩,
   ⟨.face 54,[⟨361,5426,2,false,false,303⟩]⟩]

theorem match91 : passed cols frame90 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 356 6) :=
  (batch columns_checked frame90_checked match91).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,3,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62089,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,3,5,4]⟩,⟨60875,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60882,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60876,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62239,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60881,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 44,[⟨364,5432,2,false,false,195154⟩]⟩]

theorem match93 : passed cols frame91 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 364 1) :=
  (batch columns_checked frame91_checked match93).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60884,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62090,![0,2,3,4,5,1]⟩,⟨62163,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60883,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 7,[⟨365,5433,6,true,true,60883⟩]⟩,
   ⟨.face 14,[⟨366,5436,5,true,false,474⟩,⟨367,5437,6,true,true,60883⟩]⟩,
   ⟨.face 15,[⟨368,5440,6,true,true,60883⟩]⟩,
   ⟨.face 44,[⟨369,5445,5,false,false,78⟩]⟩,
   ⟨.face 45,[⟨370,5450,5,false,false,84⟩]⟩,
   ⟨.face 54,[⟨371,5453,5,false,false,138⟩,⟨372,5454,6,false,false,60884⟩]⟩]

theorem match94 : passed cols frame92 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 365 8) :=
  (batch columns_checked frame92_checked match94).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62093,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60887,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60892,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,3,5,4]⟩,⟨60888,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60891,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 6,[⟨373,5457,6,false,false,60892⟩]⟩,
   ⟨.face 7,[⟨374,5460,6,false,false,60892⟩]⟩,
   ⟨.face 35,[⟨375,5461,2,true,true,213⟩]⟩,
   ⟨.face 46,[⟨376,5464,6,false,false,60892⟩]⟩,
   ⟨.face 47,[⟨377,5467,6,false,false,60892⟩]⟩]

theorem match95 : passed cols frame93 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 373 5) :=
  (batch columns_checked frame93_checked match95).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover62, ``cover63, ``cover64, ``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover91, ``cover93, ``cover94, ``cover95] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumPacked1697_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1697

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame94 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62252,![0,1,2,3,4,5]⟩,⟨60920,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 38,[⟨382,5479,6,false,false,60920⟩]⟩]

theorem match97 : passed cols frame94 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 382 1) :=
  (batch columns_checked frame94_checked match97).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60924,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62102,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62247,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62255,![0,1,2,3,4,5]⟩,⟨60923,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 63,[⟨383,5486,2,false,false,357⟩]⟩]

theorem match98 : passed cols frame95 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 383 1) :=
  (batch columns_checked frame95_checked match98).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,3,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,2,3,5,4]⟩,⟨62255,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62103,![0,2,3,4,5,1]⟩,⟨62176,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 38,[⟨384,5490,2,false,false,206266⟩]⟩,
   ⟨.face 56,[⟨385,5499,6,true,true,60925⟩]⟩,
   ⟨.face 62,[⟨386,5506,6,true,true,60925⟩]⟩]

theorem match99 : passed cols frame96 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 384 3) :=
  (batch columns_checked frame96_checked match99).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62249,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62256,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60932,![0,1,2,3,4,5]⟩,⟨60934,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62178,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩,⟨60933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 4,[⟨387,5509,1,true,true,26⟩]⟩]

theorem match100 : passed cols frame97 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 387 1) :=
  (batch columns_checked frame97_checked match100).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62113,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60958,![0,1,2,3,4,5]⟩,⟨60960,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62188,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60957,![0,1,2,3,4,5]⟩,⟨60959,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 21,[⟨388,5513,1,true,true,214696⟩]⟩]

theorem match101 : passed cols frame98 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 388 1) :=
  (batch columns_checked frame98_checked match101).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60974,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62118,![0,2,3,4,5,1]⟩,⟨62193,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62241,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60973,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 20,[⟨389,5516,6,true,true,60973⟩]⟩,
   ⟨.face 38,[⟨390,5519,5,true,false,426⟩]⟩,
   ⟨.face 63,[⟨391,5524,5,false,false,192⟩]⟩]

theorem match102 : passed cols frame99 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 389 3) :=
  (batch columns_checked frame99_checked match102).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60592,![0,2,3,4,5,1]⟩,⟨60748,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60970,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60977,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60982,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60591,![0,2,3,4,5,1]⟩,⟨60747,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62243,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60969,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60978,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60981,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 34,[⟨397,5550,6,false,false,60982⟩]⟩,
   ⟨.face 38,[⟨398,5556,2,true,true,221564⟩,⟨399,5557,6,true,true,60981⟩]⟩,
   ⟨.face 42,[⟨400,5561,2,false,false,221610⟩]⟩]

theorem match104 : passed cols frame100 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 397 4) :=
  (batch columns_checked frame100_checked match104).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60887,![0,1,3,4,5,2]⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨60947,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60978,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60984,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62121,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨60888,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60948,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨60977,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60983,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 62,[⟨401,5564,6,true,true,60983⟩]⟩]

theorem match105 : passed cols frame101 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 401 1) :=
  (batch columns_checked frame101_checked match105).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62129,![0,2,3,4,5,1]⟩,⟨62205,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62266,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 39,[⟨404,5571,3,false,false,238⟩,⟨405,5572,3,true,false,622⟩]⟩,
   ⟨.face 44,[⟨406,5575,6,true,true,61021⟩]⟩,
   ⟨.face 54,[⟨407,5578,3,false,false,328⟩,⟨408,5579,6,false,false,61022⟩]⟩]

theorem match107 : passed cols frame102 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 404 5) :=
  (batch columns_checked frame102_checked match107).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62131,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62243,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61023,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61028,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61024,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61027,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 36,[⟨409,5584,2,true,true,195⟩]⟩,
   ⟨.face 38,[⟨410,5587,2,true,true,207⟩]⟩,
   ⟨.face 43,[⟨411,5588,6,false,false,61028⟩]⟩]

theorem match108 : passed cols frame103 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 409 3) :=
  (batch columns_checked frame103_checked match108).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61070,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62141,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62267,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62277,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,4,5]⟩,⟨61069,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 63,[⟨417,5604,2,false,false,357⟩]⟩]

theorem match110 : passed cols frame104 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 417 1) :=
  (batch columns_checked frame104_checked match110).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,5,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62278,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61072,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62142,![0,2,3,4,5,1]⟩,⟨62218,![0,2,3,4,5,1]⟩,⟨62254,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61071,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 38,[⟨418,5611,6,false,false,61072⟩]⟩]

theorem match111 : passed cols frame105 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 418 1) :=
  (batch columns_checked frame105_checked match111).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,5,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62143,![0,2,3,4,5,1]⟩,⟨62219,![0,2,3,4,5,1]⟩,⟨62255,![0,2,3,4,5,1]⟩,⟨62269,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62284,![0,1,2,4,5,3]⟩,⟨62285,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 63,[⟨419,5618,6,false,false,61074⟩]⟩]

theorem match112 : passed cols frame106 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 419 1) :=
  (batch columns_checked frame106_checked match112).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61110,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62156,![0,2,3,4,5,1]⟩,⟨62232,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62273,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62286,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 28,[⟨420,5621,6,true,true,61109⟩]⟩,
   ⟨.face 60,[⟨421,5624,5,true,false,558⟩]⟩,
   ⟨.face 63,[⟨422,5627,5,false,false,192⟩]⟩]

theorem match113 : passed cols frame107 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 420 3) :=
  (batch columns_checked frame107_checked match113).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60970,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62287,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61112,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62157,![0,2,3,4,5,1]⟩,⟨62233,![0,2,3,4,5,1]⟩,⟨60969,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62283,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61111,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 38,[⟨423,5629,3,false,false,258162⟩]⟩,
   ⟨.face 54,[⟨424,5632,6,false,false,61112⟩]⟩,
   ⟨.face 63,[⟨425,5635,4,true,true,287⟩]⟩]

theorem match114 : passed cols frame108 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 423 3) :=
  (batch columns_checked frame108_checked match114).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62158,![0,2,3,4,5,1]⟩,⟨62234,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62274,![0,2,3,4,5,1]⟩,⟨62284,![0,2,3,4,5,1]⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 36,[⟨426,5640,6,true,true,61113⟩]⟩,
   ⟨.face 38,[⟨427,5643,3,true,false,616⟩,⟨428,5644,6,true,true,61113⟩]⟩,
   ⟨.face 50,[⟨429,5647,6,true,true,61113⟩]⟩,
   ⟨.face 52,[⟨430,5650,6,true,true,61113⟩]⟩,
   ⟨.face 63,[⟨431,5653,3,false,false,334⟩]⟩]

theorem match115 : passed cols frame109 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 426 6) :=
  (batch columns_checked frame109_checked match115).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62289,![0,1,2,3,4,5]⟩,⟨62290,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 2,[⟨434,5660,0,true,true,13⟩]⟩,
   ⟨.face 4,[⟨435,5661,0,true,true,25⟩]⟩,
   ⟨.face 6,[⟨436,5662,0,true,true,37⟩]⟩,
   ⟨.face 18,[⟨437,5665,0,true,true,109⟩]⟩,
   ⟨.face 32,[⟨438,5666,0,true,true,193⟩]⟩,
   ⟨.face 34,[⟨439,5667,0,true,true,205⟩]⟩,
   ⟨.face 36,[⟨440,5668,0,true,true,217⟩,⟨441,5669,6,false,false,61120⟩]⟩,
   ⟨.face 38,[⟨442,5670,0,true,true,229⟩,⟨443,5671,6,false,false,61120⟩]⟩,
   ⟨.face 48,[⟨444,5674,0,true,true,289⟩]⟩,
   ⟨.face 52,[⟨445,5678,0,true,true,313⟩]⟩,
   ⟨.face 57,[⟨446,5683,6,false,false,61120⟩]⟩]

theorem match117 : passed cols frame110 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 434 13) :=
  (batch columns_checked frame110_checked match117).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62300,![0,1,2,3,4,5]⟩,⟨61132,![0,1,2,3,4,5]⟩]
        else ![⟨62060,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 3,[⟨447,5684,4,false,true,407⟩,⟨448,5685,6,false,false,61132⟩]⟩,
   ⟨.face 5,[⟨449,5686,4,false,true,419⟩,⟨450,5687,6,false,false,61132⟩]⟩,
   ⟨.face 7,[⟨451,5688,6,false,false,61132⟩]⟩,
   ⟨.face 53,[⟨452,5691,6,false,false,61132⟩]⟩,
   ⟨.face 63,[⟨453,5696,4,true,true,287⟩]⟩]

theorem match118 : passed cols frame111 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 447 7) :=
  (batch columns_checked frame111_checked match118).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61133,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61138,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61134,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62302,![0,1,2,3,4,5]⟩,⟨61137,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 18,[⟨454,5697,0,false,false,109⟩,⟨455,5698,6,true,true,61137⟩]⟩,
   ⟨.face 20,[⟨456,5699,0,false,false,121⟩,⟨457,5700,0,true,false,505⟩,⟨458,5701,6,true,true,61137⟩]⟩,
   ⟨.face 22,[⟨459,5702,0,false,false,133⟩,⟨460,5703,6,true,true,61137⟩]⟩,
   ⟨.face 48,[⟨461,5706,0,false,false,289⟩,⟨462,5707,6,false,false,61138⟩]⟩,
   ⟨.face 49,[⟨463,5710,0,false,false,289⟩]⟩,
   ⟨.face 50,[⟨464,5713,0,false,false,301⟩]⟩,
   ⟨.face 51,[⟨465,5716,6,true,true,61137⟩]⟩,
   ⟨.face 52,[⟨466,5719,0,false,false,313⟩]⟩]

theorem match119 : passed cols frame112 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 454 13) :=
  (batch columns_checked frame112_checked match119).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61148,![0,1,2,3,4,5]⟩]
        else ![⟨62065,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61147,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 0,[⟨467,5724,5,true,true,6⟩]⟩,
   ⟨.face 1,[⟨468,5727,5,true,true,12⟩]⟩,
   ⟨.face 2,[⟨469,5732,5,true,true,18⟩]⟩,
   ⟨.face 16,[⟨470,5735,6,false,false,61148⟩]⟩,
   ⟨.face 18,[⟨471,5738,6,false,false,61148⟩]⟩,
   ⟨.face 19,[⟨472,5739,5,false,true,504⟩,⟨473,5740,5,true,true,120⟩,⟨474,5741,6,false,false,61148⟩]⟩,
   ⟨.face 21,[⟨475,5746,2,false,false,266718⟩,⟨476,5747,6,false,false,61148⟩]⟩,
   ⟨.face 51,[⟨477,5748,6,false,false,61148⟩]⟩,
   ⟨.face 53,[⟨478,5753,5,true,true,132⟩,⟨479,5754,6,false,false,61148⟩]⟩,
   ⟨.face 57,[⟨480,5757,6,false,false,61148⟩]⟩]

theorem match120 : passed cols frame113 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 467 14) :=
  (batch columns_checked frame113_checked match120).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨62066,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61143,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,3,5,4]⟩,⟨61144,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 35,[⟨481,5758,6,true,true,61149⟩]⟩,
   ⟨.face 53,[⟨482,5761,4,false,false,227⟩]⟩]

theorem match121 : passed cols frame114 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 481 2) :=
  (batch columns_checked frame114_checked match121).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62308,![0,1,2,4,5,3]⟩,⟨61160,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 16,[⟨483,5764,6,false,false,61166⟩]⟩,
   ⟨.face 18,[⟨484,5767,6,false,false,61166⟩]⟩,
   ⟨.face 19,[⟨485,5770,0,true,true,109⟩]⟩,
   ⟨.face 34,[⟨486,5773,6,false,false,61166⟩]⟩,
   ⟨.face 50,[⟨487,5774,0,false,true,685⟩,⟨488,5775,0,true,true,301⟩,⟨489,5776,6,false,false,61166⟩]⟩,
   ⟨.face 53,[⟨490,5779,0,true,true,313⟩]⟩,
   ⟨.face 54,[⟨491,5782,6,false,false,61166⟩]⟩]

theorem match122 : passed cols frame115 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 483 9) :=
  (batch columns_checked frame115_checked match122).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62309,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61182,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62314,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62316,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61181,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 17,[⟨492,5787,6,false,false,61182⟩]⟩,
   ⟨.face 34,[⟨493,5788,3,true,true,208⟩,⟨494,5789,6,false,false,61182⟩]⟩,
   ⟨.face 35,[⟨495,5790,3,true,true,214⟩]⟩]

theorem match123 : passed cols frame116 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 492 4) :=
  (batch columns_checked frame116_checked match123).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62321,![0,1,2,3,4,5]⟩,⟨61196,![0,1,2,3,4,5]⟩]
        else ![⟨62076,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61195,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 11,[⟨496,5791,4,false,true,455⟩,⟨497,5792,6,false,false,61196⟩]⟩,
   ⟨.face 13,[⟨498,5793,4,false,true,467⟩,⟨499,5794,6,false,false,61196⟩]⟩,
   ⟨.face 15,[⟨500,5795,6,false,false,61196⟩]⟩,
   ⟨.face 63,[⟨501,5798,4,true,true,287⟩]⟩]

theorem match124 : passed cols frame117 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 496 6) :=
  (batch columns_checked frame117_checked match124).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,2,5,6,11],
   fun i b => (if b then ![⟨62077,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61200,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,3,4,5,2]⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,3,5,4]⟩,⟨62322,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61199,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 37,[⟨502,5803,6,true,true,61199⟩]⟩,
   ⟨.face 57,[⟨503,5807,4,false,false,279022⟩]⟩]

theorem match125 : passed cols frame118 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 502 2) :=
  (batch columns_checked frame118_checked match125).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨62082,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62323,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61216,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61215,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 27,[⟨504,5808,5,false,false,168⟩,⟨505,5809,6,true,true,61215⟩]⟩,
   ⟨.face 29,[⟨506,5812,6,true,true,61215⟩]⟩,
   ⟨.face 51,[⟨507,5815,6,true,true,61215⟩]⟩,
   ⟨.face 56,[⟨508,5818,5,false,false,150⟩]⟩]

theorem match126 : passed cols frame119 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 504 5) :=
  (batch columns_checked frame119_checked match126).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61143,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61218,![0,1,2,3,4,5]⟩]
        else ![⟨62083,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62321,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61217,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 43,[⟨509,5819,4,false,true,647⟩,⟨510,5820,6,false,false,61218⟩]⟩,
   ⟨.face 63,[⟨511,5823,4,true,true,287⟩]⟩]

theorem match127 : passed cols frame120 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 509 3) :=
  (batch columns_checked frame120_checked match127).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover104, ``cover105, ``cover107, ``cover108, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover117, ``cover118, ``cover119, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame121 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨62084,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61220,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62316,![0,1,3,4,5,2]⟩,⟨62322,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61219,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 17,[⟨512,5826,6,true,true,61219⟩]⟩,
   ⟨.face 19,[⟨513,5829,6,true,true,61219⟩]⟩,
   ⟨.face 25,[⟨514,5832,6,true,true,61219⟩]⟩,
   ⟨.face 41,[⟨515,5835,3,false,false,202⟩]⟩,
   ⟨.face 43,[⟨516,5838,3,false,false,214⟩]⟩,
   ⟨.face 48,[⟨517,5841,3,false,false,292⟩]⟩,
   ⟨.face 50,[⟨518,5844,3,false,false,304⟩]⟩,
   ⟨.face 51,[⟨519,5845,3,false,false,310⟩,⟨520,5846,3,true,false,694⟩,⟨521,5847,6,true,true,61219⟩]⟩,
   ⟨.face 53,[⟨522,5850,6,true,true,61219⟩]⟩,
   ⟨.face 55,[⟨523,5855,2,false,true,283917⟩,⟨524,5856,3,false,false,334⟩]⟩,
   ⟨.face 56,[⟨525,5859,3,false,false,292⟩]⟩,
   ⟨.face 58,[⟨526,5862,3,false,false,304⟩]⟩,
   ⟨.face 61,[⟨527,5865,3,false,false,322⟩]⟩]

theorem match128 : passed cols frame121 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 512 16) :=
  (batch columns_checked frame121_checked match128).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,2,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61151,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61222,![0,1,2,3,4,5]⟩,⟨61224,![0,1,2,3,4,5]⟩]
        else ![⟨62085,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61152,![0,1,3,4,5,2]⟩,⟨62317,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62323,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61221,![0,1,2,3,4,5]⟩,⟨61223,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 28,[⟨528,5868,6,false,false,61224⟩]⟩,
   ⟨.face 56,[⟨529,5872,5,true,true,284532⟩]⟩]

theorem match129 : passed cols frame122 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 528 2) :=
  (batch columns_checked frame122_checked match129).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,3,4,5,2]⟩,⟨62320,![0,1,3,4,5,2]⟩,⟨61201,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61221,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61230,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61160,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61202,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61222,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61229,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 58,[⟨530,5873,6,false,false,61230⟩]⟩,
   ⟨.face 63,[⟨531,5876,0,true,true,373⟩]⟩]

theorem match130 : passed cols frame123 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 530 2) :=
  (batch columns_checked frame123_checked match130).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62291,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61246,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62334,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61245,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 4,[⟨532,5877,6,false,false,61246⟩]⟩,
   ⟨.face 12,[⟨533,5880,6,false,false,61246⟩]⟩,
   ⟨.face 13,[⟨534,5883,6,false,false,61246⟩]⟩,
   ⟨.face 20,[⟨535,5886,6,false,false,61246⟩]⟩,
   ⟨.face 21,[⟨536,5889,6,false,false,61246⟩]⟩,
   ⟨.face 28,[⟨537,5894,6,false,false,61246⟩]⟩,
   ⟨.face 39,[⟨538,5897,6,false,false,61246⟩]⟩]

theorem match131 : passed cols frame124 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 532 7) :=
  (batch columns_checked frame124_checked match131).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62357,![0,1,2,3,4,5]⟩,⟨61280,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62352,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61279,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 0,[⟨539,5898,6,false,false,61280⟩]⟩,
   ⟨.face 1,[⟨540,5899,2,true,true,9⟩,⟨541,5900,6,false,false,61280⟩]⟩,
   ⟨.face 16,[⟨542,5901,6,false,false,61280⟩]⟩,
   ⟨.face 24,[⟨543,5902,6,false,false,61280⟩]⟩,
   ⟨.face 25,[⟨544,5903,6,false,false,61280⟩]⟩,
   ⟨.face 52,[⟨545,5906,6,false,false,61280⟩]⟩,
   ⟨.face 60,[⟨546,5909,6,true,true,61279⟩]⟩]

theorem match132 : passed cols frame125 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 539 8) :=
  (batch columns_checked frame125_checked match132).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61291,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61296,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61292,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62361,![0,1,2,3,4,5]⟩,⟨61295,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 16,[⟨547,5910,0,true,false,481⟩,⟨548,5911,6,true,true,61295⟩]⟩,
   ⟨.face 18,[⟨549,5912,0,true,false,493⟩,⟨550,5913,6,true,true,61295⟩]⟩,
   ⟨.face 22,[⟨551,5914,6,true,true,61295⟩]⟩,
   ⟨.face 49,[⟨552,5917,6,false,false,61296⟩]⟩,
   ⟨.face 51,[⟨553,5920,6,false,false,61296⟩]⟩]

theorem match133 : passed cols frame126 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 547 7) :=
  (batch columns_checked frame126_checked match133).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62304,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62339,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61322,![0,1,2,3,4,5]⟩]
        else ![⟨62113,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61321,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 20,[⟨554,5923,6,false,false,61322⟩]⟩,
   ⟨.face 52,[⟨555,5926,6,false,false,61322⟩]⟩]

theorem match134 : passed cols frame127 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 554 2) :=
  (batch columns_checked frame127_checked match134).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨62114,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62305,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62355,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61317,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61324,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61318,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61323,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 49,[⟨556,5929,6,true,true,61323⟩]⟩,
   ⟨.face 52,[⟨557,5932,6,true,true,61323⟩]⟩]

theorem match135 : passed cols frame128 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 556 2) :=
  (batch columns_checked frame128_checked match135).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨62116,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61330,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,3,4,5,2]⟩,⟨62357,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62366,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62368,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61329,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 21,[⟨558,5935,6,false,false,61330⟩]⟩,
   ⟨.face 37,[⟨559,5938,6,false,false,61330⟩]⟩,
   ⟨.face 51,[⟨560,5941,6,false,false,61330⟩]⟩,
   ⟨.face 55,[⟨561,5944,6,false,false,61330⟩]⟩,
   ⟨.face 61,[⟨562,5947,6,false,false,61330⟩]⟩]

theorem match136 : passed cols frame129 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 558 5) :=
  (batch columns_checked frame129_checked match136).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62361,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61348,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61354,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62370,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61347,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61353,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 20,[⟨563,5950,0,true,false,505⟩]⟩,
   ⟨.face 21,[⟨564,5953,6,true,true,61353⟩]⟩,
   ⟨.face 48,[⟨565,5956,0,false,false,289⟩,⟨566,5957,6,false,false,61354⟩]⟩,
   ⟨.face 49,[⟨567,5960,6,true,true,61353⟩]⟩,
   ⟨.face 54,[⟨568,5963,6,true,true,61353⟩]⟩]

theorem match137 : passed cols frame130 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 563 6) :=
  (batch columns_checked frame130_checked match137).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62314,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62373,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61396,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62388,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61395,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 35,[⟨569,5968,6,false,false,61396⟩]⟩,
   ⟨.face 36,[⟨570,5969,6,false,false,61396⟩]⟩,
   ⟨.face 39,[⟨571,5972,6,false,false,61396⟩]⟩]

theorem match138 : passed cols frame131 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 569 3) :=
  (batch columns_checked frame131_checked match138).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,4,7,10,11],
   fun i b => (if b then ![⟨62132,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62392,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61414,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62346,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62377,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61413,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 49,[⟨572,5977,6,true,true,61413⟩]⟩]

theorem match139 : passed cols frame132 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 572 1) :=
  (batch columns_checked frame132_checked match139).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,4,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62319,![0,2,3,4,5,1]⟩,⟨62349,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62380,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62394,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61420,![0,1,2,3,4,5]⟩]
        else ![⟨62134,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62388,![0,1,3,4,5,2]⟩,⟨62392,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61419,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 53,[⟨573,5982,6,false,false,61420⟩]⟩]

theorem match140 : passed cols frame133 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 573 1) :=
  (batch columns_checked frame133_checked match140).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62400,![0,1,2,3,4,5]⟩,⟨61436,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61435,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 24,[⟨574,5983,2,false,true,531⟩]⟩]

theorem match141 : passed cols frame134 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 574 1) :=
  (batch columns_checked frame134_checked match141).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61292,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61450,![0,1,2,3,4,5]⟩,⟨61452,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61291,![0,2,3,4,5,1]⟩,⟨62378,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61449,![0,1,2,3,4,5]⟩,⟨61451,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 30,[⟨575,5984,6,true,true,61451⟩]⟩]

theorem match142 : passed cols frame135 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 575 1) :=
  (batch columns_checked frame135_checked match142).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,5,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61450,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61456,![0,1,2,3,4,5]⟩]
        else ![⟨62145,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62361,![0,2,3,4,5,1]⟩,⟨62380,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62399,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61449,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61455,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 52,[⟨576,5989,6,false,false,61456⟩]⟩]

theorem match143 : passed cols frame136 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 576 1) :=
  (batch columns_checked frame136_checked match143).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62323,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62387,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61472,![0,1,2,3,4,5]⟩]
        else ![⟨62152,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61471,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 13,[⟨577,5992,5,true,true,84⟩]⟩,
   ⟨.face 53,[⟨578,5995,5,false,true,516⟩,⟨579,5996,6,false,false,61472⟩]⟩,
   ⟨.face 60,[⟨580,5999,5,true,true,174⟩,⟨581,6000,6,true,true,61471⟩]⟩]

theorem match144 : passed cols frame137 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 577 5) :=
  (batch columns_checked frame137_checked match144).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨62153,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62324,![0,2,3,4,5,1]⟩,⟨61318,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62398,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61474,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61317,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61473,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 63,[⟨582,6003,4,false,false,287⟩]⟩]

theorem match145 : passed cols frame138 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 582 1) :=
  (batch columns_checked frame138_checked match145).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62388,![0,2,3,4,5,1]⟩,⟨62399,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61476,![0,1,2,3,4,5]⟩]
        else ![⟨62154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61475,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 36,[⟨583,6008,3,true,true,220⟩]⟩,
   ⟨.face 45,[⟨584,6011,3,true,true,226⟩]⟩,
   ⟨.face 47,[⟨585,6016,3,true,true,238⟩]⟩,
   ⟨.face 49,[⟨586,6019,6,false,false,61476⟩]⟩]

theorem match146 : passed cols frame139 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 583 4) :=
  (batch columns_checked frame139_checked match146).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62389,![0,2,3,4,5,1]⟩,⟨62400,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62404,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61478,![0,1,2,3,4,5]⟩]
        else ![⟨62155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62368,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61477,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 53,[⟨587,6022,2,false,false,297⟩]⟩,
   ⟨.face 56,[⟨588,6025,6,true,true,61477⟩]⟩]

theorem match147 : passed cols frame140 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 587 2) :=
  (batch columns_checked frame140_checked match147).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,7,8,10,11],
   fun i b => (if b then ![⟨62158,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62370,![0,2,3,4,5,1]⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62403,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61480,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61486,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61479,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61485,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 48,[⟨589,6030,6,true,true,61485⟩]⟩,
   ⟨.face 60,[⟨590,6034,3,false,false,357522⟩]⟩]

theorem match148 : passed cols frame141 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 589 2) :=
  (batch columns_checked frame141_checked match148).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62420,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61509,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,5,4]⟩,⟨61510,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 32,[⟨591,6035,6,false,false,61514⟩]⟩]

theorem match149 : passed cols frame142 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 591 1) :=
  (batch columns_checked frame142_checked match149).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,5,4]⟩,⟨62427,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61522,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 20,[⟨592,6038,0,true,false,505⟩]⟩]

theorem match150 : passed cols frame143 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 592 1) :=
  (batch columns_checked frame143_checked match150).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨62173,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62434,![0,1,2,3,5,4]⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨61543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 63,[⟨593,6045,1,false,false,368⟩]⟩]

theorem match151 : passed cols frame144 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 593 1) :=
  (batch columns_checked frame144_checked match151).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62409,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61547,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62440,![0,1,2,3,4,5]⟩,⟨61552,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61548,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 16,[⟨594,6046,6,false,false,61552⟩]⟩,
   ⟨.face 20,[⟨595,6047,0,false,true,505⟩,⟨596,6048,6,false,false,61552⟩]⟩,
   ⟨.face 22,[⟨597,6049,6,false,false,61552⟩]⟩]

theorem match152 : passed cols frame145 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 594 4) :=
  (batch columns_checked frame145_checked match152).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨62185,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 17,[⟨598,6050,5,false,false,108⟩,⟨599,6051,5,true,false,492⟩,⟨600,6052,6,true,true,61577⟩]⟩,
   ⟨.face 53,[⟨601,6055,5,false,false,132⟩]⟩]

theorem match153 : passed cols frame146 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 598 4) :=
  (batch columns_checked frame146_checked match153).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62450,![0,1,2,4,5,3]⟩,⟨61606,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 18,[⟨602,6058,6,false,false,61612⟩]⟩,
   ⟨.face 48,[⟨603,6059,0,false,true,673⟩,⟨604,6060,6,false,false,61612⟩]⟩,
   ⟨.face 53,[⟨605,6063,6,true,true,61611⟩]⟩,
   ⟨.face 56,[⟨606,6067,3,false,false,393086⟩,⟨607,6068,6,false,false,61612⟩]⟩,
   ⟨.face 58,[⟨608,6071,6,false,false,61612⟩]⟩]

theorem match154 : passed cols frame147 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 602 7) :=
  (batch columns_checked frame147_checked match154).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![2,3,8,10,11],
   fun i b => (if b then ![⟨62197,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62448,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61614,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62308,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62450,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61613,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 38,[⟨609,6078,6,false,false,61620⟩]⟩,
   ⟨.face 49,[⟨610,6082,0,true,true,395672⟩]⟩]

theorem match155 : passed cols frame148 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 609 2) :=
  (batch columns_checked frame148_checked match155).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62467,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61658,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62451,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61657,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 39,[⟨611,6085,6,true,true,61657⟩]⟩]

theorem match156 : passed cols frame149 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 611 1) :=
  (batch columns_checked frame149_checked match156).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,4,8,10,11],
   fun i b => (if b then ![⟨62210,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62319,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62430,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62462,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62473,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62475,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61689,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 55,[⟨612,6092,6,false,false,61690⟩]⟩]

theorem match157 : passed cols frame150 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 612 1) :=
  (batch columns_checked frame150_checked match157).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61696,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,4,5]⟩,⟨61695,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 0,[⟨613,6093,6,false,false,61696⟩]⟩,
   ⟨.face 54,[⟨614,6096,3,true,true,328⟩]⟩]

theorem match158 : passed cols frame151 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 613 2) :=
  (batch columns_checked frame151_checked match158).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame152 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨62215,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62478,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62481,![0,1,2,3,4,5]⟩,⟨61705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 63,[⟨615,6101,1,false,false,368⟩]⟩]

theorem match159 : passed cols frame152 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 615 1) :=
  (batch columns_checked frame152_checked match159).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![2,5,6,10,11],
   fun i b => (if b then ![⟨62217,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61710,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62322,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62438,![0,2,3,4,5,1]⟩,⟨62456,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,4,5,3]⟩,⟨62480,![0,1,2,4,5,3]⟩,⟨62481,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61709,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 49,[⟨616,6106,6,true,true,61709⟩]⟩,
   ⟨.face 63,[⟨617,6112,1,false,false,422178⟩]⟩]

theorem match160 : passed cols frame153 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 616 2) :=
  (batch columns_checked frame153_checked match160).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61548,![0,2,3,4,5,1]⟩,⟨62457,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61712,![0,1,2,3,4,5]⟩,⟨61714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61547,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61711,![0,1,2,3,4,5]⟩,⟨61713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 28,[⟨618,6113,6,false,false,61714⟩]⟩,
   ⟨.face 30,[⟨619,6114,6,false,false,61714⟩]⟩]

theorem match161 : passed cols frame154 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 618 2) :=
  (batch columns_checked frame154_checked match161).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨62226,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62482,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62466,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 25,[⟨620,6115,5,false,false,156⟩,⟨621,6116,6,true,true,61735⟩]⟩]

theorem match162 : passed cols frame155 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 620 2) :=
  (batch columns_checked frame155_checked match162).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨62228,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62484,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61740,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62467,![0,2,3,4,5,1]⟩,⟨62477,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61739,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 49,[⟨622,6117,6,true,true,61739⟩]⟩,
   ⟨.face 55,[⟨623,6120,3,false,false,334⟩]⟩]

theorem match163 : passed cols frame156 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 622 2) :=
  (batch columns_checked frame156_checked match163).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,6,8,10,11],
   fun i b => (if b then ![⟨62231,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61746,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62325,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62448,![0,2,3,4,5,1]⟩,⟨62470,![0,2,3,4,5,1]⟩,⟨62480,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62484,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62485,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61745,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 49,[⟨624,6125,6,true,true,61745⟩]⟩,
   ⟨.face 63,[⟨625,6129,1,false,false,432550⟩]⟩]

theorem match164 : passed cols frame157 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 624 2) :=
  (batch columns_checked frame157_checked match164).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨60845,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61590,![0,2,3,4,5,1]⟩,⟨61666,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62485,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61748,![0,1,2,3,4,5]⟩]
        else ![⟨60846,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61589,![0,2,3,4,5,1]⟩,⟨61665,![0,2,3,4,5,1]⟩,⟨62481,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61747,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 56,[⟨626,6133,0,false,false,433166⟩,⟨627,6134,6,false,false,61748⟩]⟩,
   ⟨.face 63,[⟨628,6137,1,true,true,368⟩]⟩]

theorem match165 : passed cols frame158 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 626 3) :=
  (batch columns_checked frame158_checked match165).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61606,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61712,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61749,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61758,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,2,3,4,5,1]⟩,⟨62474,![0,2,3,4,5,1]⟩,⟨61711,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨61750,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61757,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 56,[⟨629,6138,6,true,true,61757⟩]⟩]

theorem match166 : passed cols frame159 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 629 1) :=
  (batch columns_checked frame159_checked match166).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61796,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62334,![1,2,3,4,5,0]⟩,⟨62415,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61795,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 6,[⟨630,6139,6,true,true,61795⟩]⟩]

theorem match167 : passed cols frame160 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 630 1) :=
  (batch columns_checked frame160_checked match167).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62337,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61799,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61804,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62487,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,1,2,3,5,4]⟩,⟨61800,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61803,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 34,[⟨631,6140,6,false,false,61804⟩]⟩]

theorem match168 : passed cols frame161 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 631 1) :=
  (batch columns_checked frame161_checked match168).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62420,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61763,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61805,![0,1,2,3,5,4]⟩,⟨61809,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61814,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61764,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61806,![0,1,2,3,5,4]⟩,⟨61810,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61813,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 36,[⟨632,6141,6,true,true,61813⟩]⟩]

theorem match169 : passed cols frame162 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 632 1) :=
  (batch columns_checked frame162_checked match169).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62504,![0,1,2,3,5,4]⟩,⟨62505,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 0,[⟨633,6142,0,true,true,1⟩]⟩,
   ⟨.face 2,[⟨634,6143,0,true,true,13⟩]⟩,
   ⟨.face 4,[⟨635,6144,0,true,true,25⟩]⟩,
   ⟨.face 6,[⟨636,6145,0,true,true,37⟩]⟩,
   ⟨.face 32,[⟨637,6146,0,true,true,193⟩]⟩,
   ⟨.face 34,[⟨638,6147,0,true,true,205⟩]⟩,
   ⟨.face 36,[⟨639,6148,0,true,true,217⟩]⟩]

theorem match170 : passed cols frame163 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 633 7) :=
  (batch columns_checked frame163_checked match170).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨62247,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62352,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62486,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62508,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62510,![0,1,2,3,4,5]⟩,⟨61849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 63,[⟨640,6153,2,false,false,357⟩]⟩]

theorem match171 : passed cols frame164 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 640 1) :=
  (batch columns_checked frame164_checked match171).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![3,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62511,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61858,![0,1,2,3,4,5]⟩,⟨61860,![0,1,2,3,4,5]⟩]
        else ![⟨62249,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62434,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61857,![0,1,2,3,4,5]⟩,⟨61859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 20,[⟨641,6156,6,false,false,61860⟩]⟩]

theorem match172 : passed cols frame165 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 641 1) :=
  (batch columns_checked frame165_checked match172).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![3,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61869,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61874,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61870,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62514,![0,1,2,3,4,5]⟩,⟨61873,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 19,[⟨642,6157,6,true,true,61873⟩]⟩,
   ⟨.face 20,[⟨643,6158,6,true,true,61873⟩]⟩,
   ⟨.face 51,[⟨644,6161,0,false,false,301⟩]⟩]

theorem match173 : passed cols frame166 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 642 3) :=
  (batch columns_checked frame166_checked match173).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62363,![1,2,3,4,5,0]⟩,⟨62444,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62498,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61900,![0,1,2,3,4,5]⟩]
        else ![⟨62259,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 20,[⟨645,6166,6,false,false,61900⟩]⟩,
   ⟨.face 21,[⟨646,6169,6,false,false,61900⟩]⟩,
   ⟨.face 63,[⟨647,6172,5,true,true,192⟩]⟩]

theorem match174 : passed cols frame167 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 645 3) :=
  (batch columns_checked frame167_checked match174).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨60947,![1,2,3,4,5,0]⟩,⟨62366,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61800,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61904,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61910,![0,1,2,3,4,5]⟩]
        else ![⟨60948,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61799,![0,2,3,4,5,1]⟩,⟨62510,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61903,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61909,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 17,[⟨648,6177,2,true,true,105⟩]⟩]

theorem match175 : passed cols frame168 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 648 1) :=
  (batch columns_checked frame168_checked match175).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![4,5,7,10,11],
   fun i b => (if b then ![⟨62269,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62377,![1,2,3,4,5,0]⟩,⟨62459,![1,2,3,4,5,0]⟩,⟨62494,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62525,![0,1,2,4,5,3]⟩,⟨62526,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 55,[⟨649,6184,6,false,false,61966⟩]⟩]

theorem match176 : passed cols frame169 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 649 1) :=
  (batch columns_checked frame169_checked match176).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62383,![1,2,3,4,5,0]⟩,⟨62465,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61982,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62528,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61981,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 38,[⟨650,6185,3,true,true,232⟩]⟩,
   ⟨.face 47,[⟨651,6186,6,false,false,61982⟩]⟩,
   ⟨.face 50,[⟨652,6191,6,false,false,61982⟩]⟩]

theorem match177 : passed cols frame170 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 650 3) :=
  (batch columns_checked frame170_checked match177).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61805,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61942,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61991,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62469,![1,2,3,4,5,0]⟩,⟨61806,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61941,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61992,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 44,[⟨653,6192,1,true,true,266⟩]⟩,
   ⟨.face 47,[⟨654,6193,6,false,false,61996⟩]⟩]

theorem match178 : passed cols frame171 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 653 2) :=
  (batch columns_checked frame171_checked match178).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62395,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,3,4,5]⟩,⟨62018,![0,1,2,3,4,5]⟩]
        else ![⟨62277,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62508,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62017,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 63,[⟨655,6196,2,true,true,357⟩]⟩]

theorem match179 : passed cols frame172 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 655 1) :=
  (batch columns_checked frame172_checked match179).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨62288,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62050,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62403,![1,2,3,4,5,0]⟩,⟨62484,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62528,![1,2,3,4,5,0]⟩,⟨62531,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 39,[⟨656,6199,6,true,true,62049⟩]⟩,
   ⟨.face 51,[⟨657,6202,6,true,true,62049⟩]⟩,
   ⟨.face 53,[⟨658,6205,6,true,true,62049⟩]⟩]

theorem match180 : passed cols frame173 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 656 3) :=
  (batch columns_checked frame173_checked match180).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨61091,![1,2,3,4,5,0]⟩,⟨62404,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61903,![1,2,3,4,5,0]⟩,⟨61983,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨61092,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61904,![1,2,3,4,5,0]⟩,⟨61984,![1,2,3,4,5,0]⟩,⟨62532,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 62,[⟨659,6207,0,false,false,522154⟩]⟩]

theorem match181 : passed cols frame174 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 659 1) :=
  (batch columns_checked frame174_checked match181).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨61099,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62485,![1,2,3,4,5,0]⟩,⟨61911,![1,2,3,4,5,0]⟩,⟨61991,![1,2,3,4,5,0]⟩,⟨62023,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62054,![0,1,2,3,4,5]⟩]
        else ![⟨61100,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61912,![1,2,3,4,5,0]⟩,⟨61992,![1,2,3,4,5,0]⟩,⟨62024,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62053,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 60,[⟨660,6209,0,true,true,522792⟩]⟩,
   ⟨.face 62,[⟨661,6212,6,true,true,62053⟩]⟩]

theorem match182 : passed cols frame175 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 660 2) :=
  (batch columns_checked frame175_checked match182).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section SumComplete1697
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1697_00
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1697_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1697
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

theorem packet0_covered : Covers packet0 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover0 (Covers.append cover1 cover2)) (Covers.append cover3 (Covers.append cover4 cover5))) (Covers.append (Covers.append cover6 (Covers.append cover7 cover8)) (Covers.append cover9 (Covers.append cover10 cover11)))) (Covers.append (Covers.append (Covers.append cover12 (Covers.append cover13 cover14)) (Covers.append cover15 (Covers.append cover16 cover17))) (Covers.append (Covers.append cover18 (Covers.append cover19 cover20)) (Covers.append cover21 (Covers.append cover22 cover23)))))

theorem packet1_covered : Covers packet1 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover24 (Covers.append cover25 cover26)) (Covers.append cover27 (Covers.append cover28 cover29))) (Covers.append (Covers.append cover30 (Covers.append cover31 cover32)) (Covers.append cover33 (Covers.append cover34 cover35)))) (Covers.append (Covers.append (Covers.append cover36 (Covers.append cover37 cover38)) (Covers.append cover39 (Covers.append cover40 cover41))) (Covers.append (Covers.append cover42 (Covers.append cover43 cover44)) (Covers.append cover45 (Covers.append cover46 cover47)))))

theorem packet2_covered : Covers packet2 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover48 (Covers.append cover49 cover50)) (Covers.append cover51 (Covers.append cover52 cover53))) (Covers.append (Covers.append cover54 (Covers.append cover55 cover56)) (Covers.append cover57 (Covers.append cover58 cover59)))) (Covers.append (Covers.append (Covers.append cover60 (Covers.append cover61 cover62)) (Covers.append cover63 (Covers.append cover64 cover65))) (Covers.append (Covers.append cover66 (Covers.append cover67 cover68)) (Covers.append cover69 (Covers.append cover70 cover71)))))

theorem packet3_covered : Covers packet3 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover72 (Covers.append cover73 cover74)) (Covers.append cover75 (Covers.append cover76 cover77))) (Covers.append (Covers.append cover78 (Covers.append cover79 cover80)) (Covers.append cover81 (Covers.append cover82 cover83)))) (Covers.append (Covers.append (Covers.append cover84 (Covers.append cover85 cover86)) (Covers.append cover87 (Covers.append cover88 cover89))) (Covers.append (Covers.append cover90 (Covers.append cover91 cover92)) (Covers.append cover93 (Covers.append cover94 cover95)))))

theorem packet4_covered : Covers packet4 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover96 (Covers.append cover97 cover98)) (Covers.append cover99 (Covers.append cover100 cover101))) (Covers.append (Covers.append cover102 (Covers.append cover103 cover104)) (Covers.append cover105 (Covers.append cover106 cover107)))) (Covers.append (Covers.append (Covers.append cover108 (Covers.append cover109 cover110)) (Covers.append cover111 (Covers.append cover112 cover113))) (Covers.append (Covers.append cover114 (Covers.append cover115 cover116)) (Covers.append cover117 (Covers.append cover118 cover119)))))

theorem packet5_covered : Covers packet5 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover120 (Covers.append cover121 cover122)) (Covers.append cover123 (Covers.append cover124 cover125))) (Covers.append (Covers.append cover126 (Covers.append cover127 cover128)) (Covers.append cover129 (Covers.append cover130 cover131)))) (Covers.append (Covers.append (Covers.append cover132 (Covers.append cover133 cover134)) (Covers.append cover135 (Covers.append cover136 cover137))) (Covers.append (Covers.append cover138 (Covers.append cover139 cover140)) (Covers.append cover141 (Covers.append cover142 cover143)))))

theorem packet6_covered : Covers packet6 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover144 (Covers.append cover145 cover146)) (Covers.append cover147 (Covers.append cover148 cover149))) (Covers.append (Covers.append cover150 (Covers.append cover151 cover152)) (Covers.append cover153 (Covers.append cover154 cover155)))) (Covers.append (Covers.append (Covers.append cover156 (Covers.append cover157 cover158)) (Covers.append cover159 (Covers.append cover160 cover161))) (Covers.append (Covers.append cover162 (Covers.append cover163 cover164)) (Covers.append cover165 (Covers.append cover166 cover167)))))

theorem packet7_covered : Covers packet7 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover168 cover169) (Covers.append cover170 cover171)) (Covers.append (Covers.append cover172 cover173) (Covers.append cover174 cover175))) (Covers.append (Covers.append (Covers.append cover176 cover177) (Covers.append cover178 cover179)) (Covers.append (Covers.append cover180 cover181) (Covers.append cover182 cover183))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered packet7_covered)))

theorem complete : Covers (List.range 663) :=
  ordered_covered.transport partition

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ordered_covered, ``complete] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1697

-- cert31 section MultiArith1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1697

/-! Interpret the four determinant blocks of the point 1697 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1697 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1697.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1697.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1697.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1697.bindings base B r
  have low' : Trace414.Low (MinorProducts1697.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1697.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1697.truth base B r,MinorProducts1697.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1697.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1697.sound prod
    (SumBatch1697.all SumBatch1697.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section MultiEnd1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1697

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1697
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x7a3c62110,0x580c02010) :=
  required_of_arithmetic arithmetic_sound

open Lean Elab Command in
run_cmd do
  for decl in #[``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1697

-- cert31 section Point1697Section
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1697Keys
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1697

/-! Qualitative permanence for all 6 signed applications of point 1697.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1697Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1697Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1697.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem six :
    keys.length = 6 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    (∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l) ∧
    ∀ A : Interaction, (∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) →
      Maths.LotkaVolterra.QualitativelyPermanent A :=
  ⟨checked.1,checked.2,distinct_orbits.2.2.1,orbit_unique,end_to_end⟩

theorem cohort_resolved : Extra.Resolves cohort :=
  fun k hk => resolved k (cohort_in k hk)

theorem cohort_end_to_end (A : Interaction)
    (member : ∃ k ∈ cohort, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,h⟩ := member
  exact end_to_end A ⟨k,cohort_in k hk,h⟩

theorem host_end_to_end (A : Interaction)
    (member : ∃ σ, Realizes host.1 host.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  cohort_end_to_end A ⟨host,host_in,member⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``six, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1697Section

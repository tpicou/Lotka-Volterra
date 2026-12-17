import Maths.SixSpeciesClassification.Hybrid.NestedRefute626
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
import Maths.SixSpeciesClassification.Hybrid.LastThreeConnective
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

-- cert29 section MultiRefute626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 626 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section MultiPrefix626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4528
def cramer : Clauses := (raw.drop 4528).take 248
def walls : Clauses := (raw.drop 4776).take 138
def columns : Clauses := (raw.drop 4914).take 219
def incidence : Clauses := (raw.drop 5133).take 2236
def gains : Clauses := (raw.drop 7369).take 877
def ordered : Clauses := (raw.drop 8246).take 261
def connected : Clauses := (raw.drop 8507).take 1362
def saturation : Clauses := (raw.drop 9869).take 109
def portfolios : Clauses := raw.drop 9978
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9979 ∧
    weak.length = 4528 ∧
    cramer.length = 248 ∧
    walls.length = 138 ∧
    columns.length = 219 ∧
    incidence.length = 2236 ∧
    gains.length = 877 ∧
    ordered.length = 261 ∧
    connected.length = 1362 ∧
    saturation.length = 109 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9979 := by decide +kernel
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
  refine join 4528 h0 ?_
  refine join 248 h1 ?_
  rw [List.drop_drop]
  refine join 138 h2 ?_
  rw [List.drop_drop]
  refine join 219 h3 ?_
  rw [List.drop_drop]
  refine join 2236 h4 ?_
  rw [List.drop_drop]
  refine join 877 h5 ?_
  rw [List.drop_drop]
  refine join 261 h6 ?_
  rw [List.drop_drop]
  refine join 1362 h7 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section MultiGraph626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/626.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section MultiPortfolio626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 626 excludes subsets of the given
9-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio626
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioNestedResident.group .p626))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioNestedResident.key .p626) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioNestedResident.not_saturated .p626 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioNestedResident.key .p626) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioNestedResident.key .p626) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio626

-- cert29 section MultiTrace626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph626

/-! One group of 9 faces at point 626. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62479,490432,538315,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1622,2882,4142,1642,2902,4162,23322,24582,23362,24622,23482,24742,2082,3342,4602,41142,43662,51222,23522,24782,52502,2122,
    3382,4642,41182,43702,51262,53782,2142,3402,4662,41202,43722,51282,53802,2182,3442,4702,41242,43762,51322,53842,23642,24902,
    52622,55142,56402,58922,2242,3502,4762,41302,43822,51382,53902,61462,41322,43842,51402,53922,61482,2462,3722,4982,41522,44042,
    51602,54122,61682,363,1623,2883,4143,5403,6663,7923,9183,10443,11703,12963,14223,15483,16743,18003,19263,20523,21783,24303,
    341824,341825,341826,262444,262445,262446,183064,183065,183066,103684,103685,103686,24304,24305,24308,25563,26823,28083,29343,30603,31863,33123,
    34383,35643,36903,38163,39423,40683,41943,43203,44463,45723,46983,48243,49503,50763,52023,53283,54543,55803,57063,58323,59583,60843,
    62103,63363,64623,65883,67143,68403,69663,70923,72183,73443,74703,75963,77223,78483,369,383,1643,2903,4163,5423,6683,7943,
    9203,10463,11723,12983,14243,15503,16763,18023,19283,20543,21803,23063,25583,26843,28103,29363,30623,31883,33143,34403,35663,36923,
    38183,39443,40703,41963,43223,44483,45743,47003,48263,49523,50783,52043,53303,54563,55823,57083,58343,59603,60863,62123,379644,379645,
    379646,300264,300265,300266,220884,220885,220886,141504,141505,141506,62124,62125,62126,62127,62128,63383,64643,65903,67163,68423,69683,70943,
    72203,73463,74723,75983,77243,78503,389,823,2083,3343,4603,5863,7123,8383,9643,10903,12163,13423,14683,15943,17203,18463,
    19723,20983,22243,23503,24763,26023,27283,28543,29803,31063,32323,33583,34843,36103,37363,38623,39883,41143,42403,43663,44923,46183,
    47443,48703,49963,51223,53743,55003,372524,372525,372526,293144,293145,293146,213764,213765,213766,134384,134385,134386,55004,55005,55008,56263,
    373784,373785,373786,294404,294405,294406,215024,215025,215026,135644,135645,135646,56264,56265,56266,56267,57523,58783,376304,376305,376306,296924,
    296925,296926,217544,217545,217546,138164,138165,138166,58784,58785,58787,60043,61303,62563,63823,65083,66343,67603,68863,70123,71383,72643,
    73903,75163,76423,77683,78943,829,863,2123,3383,4643,5903,7163,8423,9683,10943,12203,13463,14723,15983,17243,18503,19763,
    21023,22283,23543,24803,26063,27323,28583,29843,31103,32363,33623,34883,36143,37403,38663,39923,41183,42443,43703,44963,46223,47483,
    48743,50003,51263,52523,53783,56303,57563,376344,376345,376346,296964,296965,296966,217584,217585,217586,138204,138205,138206,58824,58825,58827,
    60083,61343,62603,63863,65123,66383,67643,68903,70163,71423,72683,73943,75203,76463,77723,78983,869,883,2143,3403,4663,5923,
    7183,8443,9703,10963,12223,13483,14743,16003,17263,18523,19783,21043,22303,23563,341084,341085,341086,261704,261705,261706,182324,182325,
    182326,102944,24823,26083,27343,28603,29863,31123,32383,33643,34903,36163,37423,38683,39943,41203,42463,43723,44983,46243,47503,48763,
    50023,51283,52543,53803,55063,57583,58843,376364,376365,376366,296984,296985,296986,217604,217605,217606,138224,138225,138226,58844,60103,61363,
    62623,63883,381404,381405,381406,302024,302025,302026,222644,222645,222646,143264,143265,143266,63884,65143,66403,67663,68923,70183,71443,72703,
    73963,75223,76483,394004,394005,394006,314624,314625,314626,235244,235245,235246,155864,155865,155866,76484,77743,79003,889,923,2183,3443,
    4703,5963,7223,8483,9743,11003,12263,13523,14783,16043,17303,18563,19823,21083,22343,23603,341124,341125,341126,261744,261745,261746,
    182364,182365,182366,102984,102985,102986,23604,24863,26123,27383,28643,29903,31163,32423,33683,34943,36203,37463,38723,39983,41243,42503,
    43763,45023,46283,47543,48803,50063,51323,52583,53843,55103,56363,57623,60143,61403,62663,63923,381444,381445,381446,302064,302065,302066,
    222684,222685,222686,143304,143305,143306,63924,63926,63928,65183,66443,67703,68963,70223,71483,72743,74003,75263,76523,77783,79043,929,
    983,2243,3503,4763,6023,7283,8543,9803,11063,12323,13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,
    28703,29963,31223,32483,33743,35003,36263,37523,38783,40043,41303,42563,43823,45083,46343,47603,48863,50123,51383,370164,370165,370166,
    290784,290785,290786,211404,211405,211406,132024,132025,132026,52644,52645,52646,52647,52648,53903,55163,56423,57683,58943,60203,61463,63983,
    65243,66503,67763,69023,70283,71543,72803,74063,75323,76583,77843,79103,989,1003,2263,3523,4783,6043,7303,8563,9823,11083,
    12343,13603,14863,16123,17383,18643,19903,21163,22423,23683,24943,26203,27463,28723,29983,31243,32503,33763,35023,36283,37543,38803,
    40063,41323,42583,43843,45103,46363,47623,48883,50143,51403,52663,53923,55183,56443,57703,58963,60223,61483,380264,380265,380266,300884,
    300885,300886,221504,221505,221506,142124,142125,142126,62744,62746,62747,65263,66523,67783,69043,70303,71563,72823,74083,75343,76603,77863,
    79123,1009,1203,2463,3723,4983,6243,7503,8763,10023,11283,12543,13803,15063,16323,17583,18843,20103,21363,22623,23883,341404,
    341405,341406,262024,262025,262026,182644,182645,182646,103264,25143,26403,27663,28923,30183,31443,32703,33963,35223,36483,37743,39003,40263,
    41523,42783,44043,45303,46563,47823,49083,50343,51603,52863,54123,55383,56643,57903,59163,60423,61683,62943,64203,381724,381725,381726,
    302344,302345,302346,222964,222965,222966,143584,143585,143586,64204,65463,66723,67983,69243,70503,71763,73023,74283,75543,78063,79323,1209,
    33,2553,3813,5073,6333,7593,8853,10113,11373,12633,13893,15153,16413,17673,18933,20193,21453,22713,23973,25233,26493,27753,
    29013,30273,31533,32793,34053,35313,36573,37833,39093,40353,41613,42873,44133,45393,46653,47913,49173,50433,51693,52953,54213,55473,
    56733,57993,59253,60513,61773,63033,64293,65553,66813,68073,69333,70593,71853,73113,74373,75633,76893,78153,39,53,1313,3833,
    5093,6353,7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,29033,30293,31553,
    32813,34073,35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,56753,58013,59273,
    60533,61793,63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,73,1333,2593,5113,6373,7633,
    8893,10153,11413,12673,13933,15193,16453,17713,18973,20233,21493,22753,24013,25273,26533,27793,29053,30313,31573,32833,34093,35353,
    36613,37873,39133,40393,41653,42913,44173,45433,46693,47953,49213,50473,51733,52993,54253,55513,56773,58033,59293,60553,61813,63073,
    64333,65593,66853,68113,69373,70633,71893,73153,74413,75673,76933,78193,79,653,1913,3173,4433,5693,6953,8213,9473,10733,
    11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,33413,34673,35933,37193,38453,
    39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,62393,63653,64913,66173,67433,
    68693,69953,71213,72473,73733,74993,76253,77513,78773,659,693,1953,3213,4473,5733,6993,8253,9513,10773,12033,13293,14553,
    15813,17073,18333,19593,20853,22113,23373,24633,25893,27153,28413,29673,30933,32193,33453,34713,35973,37233,38493,39753,41013,42273,
    44793,46053,47313,48573,49833,51093,52353,53613,54873,56133,57393,58653,59913,61173,62433,63693,64953,66213,67473,68733,69993,71253,
    72513,73773,75033,76293,77553,78813,699,813,2073,3333,4593,5853,7113,8373,9633,10893,12153,13413,14673,15933,17193,18453,
    19713,20973,22233,23493,24753,26013,27273,28533,29793,31053,32313,33573,34833,36093,37353,38613,39873,41133,42393,43653,44913,46173,
    47433,48693,49953,52473,53733,54993,56253,57513,58773,60033,61293,62553,63813,65073,66333,67593,68853,70113,71373,72633,73893,75153,
    76413,77673,78933,819,853,2113,3373,4633,5893,7153,8413,9673,10933,12193,13453,14713,15973,17233,18493,19753,21013,22273,
    23533,24793,26053,27313,28573,29833,31093,32353,33613,34873,36133,37393,38653,39913,41173,42433,43693,44953,46213,47473,48733,49993,
    51253,52513,55033,56293,57553,58813,60073,61333,62593,63853,65113,66373,67633,68893,70153,71413,72673,73933,75193,76453,77713,78973,
    859,973,2233,3493,4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,23653,24913,26173,
    27433,28693,29953,31213,32473,33733,34993,36253,37513,38773,40033,41293,42553,43813,45073,46333,47593,48853,50113,51373,52633,53893,
    55153,56413,57673,58933,60193,62713,63973,65233,66493,67753,69013,70273,71533,72793,74053,75313,76573,77833,79093,979 ]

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

theorem portfolio_checked : MultiPortfolio626.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x6eb928420,0x63828000) t arithmetic) :
    WallInput.Required (0x6eb928420,0x63828000) :=
  MultiPortfolio626.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section MultiCramer626
-- Generated by generate.py from the portfolio core at 626 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary626
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x6eb928420,0x63828000)

private def page (p : Nat) : Nat :=
  if p < 15 then
    if p < 7 then
      if p < 3 then
        if p < 1 then
          0x92abc2490509923c314895788c91d442eb1b91cca04825e7915d0f47b656805df836b73f92a32d48fc7492339c488ce391c40b481d5291547a47adc190e4e9473e30929a9848f3df922b0748844e91bb764814bd914be547a52c90dc5447359b92920348eb4a922272487bb98c781542d15c91b2e1480c28914350479c97804439369d8090642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c480393913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
        else
          if p < 2 then
            0x924e0448a74b92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda48962191cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd4736449292ac48ebf392231b487c6291b38a480cd19143f9479d409064d746be1e8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c8c2ad842841f86807b3cd9c2
          else
            0x92ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e2915f0a47b85192c6d349201a92be3e491785924ead48a7f48ca45042fd9792b5a9490ef0924618489f5f8c9bbb42f50291d687482fce92a47f48fdc69234ee488e3591c55d481ea49155cc47af13929bea48f531922c594885a091bcc848160f914d3747a67e92c62a491f7192bd954916dc
      else
        if p < 5 then
          if p < 4 then
            0x923452488d998c89f542e33c90e59f473ee6929b4e48f495922bbd4885048c816042daa790dd0a4736519292b948ec00922328487c6f91b397480cde914406479d4d90d475472dbc9064e446be2b8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef8ca64b42ff9292b7a44910eb92481348a15a8c9db642f6fd91d8824831c992c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d9483120
          else
            0x924625489f6c91d694482fdb8c2c3742857e8681da3cdb2192ad21490668923d904896d78c933342ec7a91cdff482746915e6e47b7b5805f5736b89e92a48c48fdd39234fb488e4291c56a481eb19155d947af2090e648473f8f929bf748f53e922c664885ad91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a7588ca3b442fcfb92b50d490e5492457c489ec38c9b1f42f46692ac784905bf923ce748962e91cd5648269d915dc547b70c92a3e348fd2a
        else
          if p < 6 then
            0x9250b548a9fc92b7b14910f892482048a16791d88f4831d68c2e324287798683d53cdd1c92c83249217992bf9d4918e492500c48a9538ca5af42fef692b70849104f92477748a0be8c9d1a42f66192ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa8ca50642fe4d92b65f490fa69246ce48a0158c9c7142f5b892adca490711923e3948978091cea84827ef915f1747b85e92c6e049202792be4b491792924eba48a80192b5b6490efd
          else
            0x8c9c7e42f5c592add749071e923e4648978d91ceb54827fc915f2447b86b92c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7991d6a1482fe892ad2e490675923d9d4896e491ce0c482753915e7b47b7c292a49948fde0923508488e4f91c577481ebe9155e647af2d90e655473f9c929c0448f54b922c734885ba91bce2481629914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d
    else
      if p < 11 then
        if p < 9 then
          if p < 8 then
            0x92ade449072b923e5348979a91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa0992b7be49110592482d48a17491d89c4831e392c83f49218692bfaa4918f192501948a9608ca5bc42ff0392b71549105c92478448a0cb8c9d2742f66e92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b78ca51342fe5a92b66c490fb39246db48a022
          else
            0x9250dc48aa2392b7d849111f92484748a18e91d8b64831fd92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa168ca67242ffb992b7cb49111292483a48a1818c9ddd42f72491d8a94831f092c84c49219392bfb74918fe92502648a96d92b72249106992479148a0d891d80048314792ae8d4907d4923efc48984391cf6b4828b2915fda47b92192c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e
        else
          if p < 10 then
            0x90dd0b473652906d7a46c6c19292ba48ec01922329487c708c78cc42d21391b398480cdf914407479d4e9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc8ca72843006f92c90249224992c06d4919b4
          else
            0x91d695482fdc8c2c3842857f8681db3cdb2292a48d48fdd49234fc488e438c8a9f42e3e691c56b481eb29155da47af218056c336b00a929bf848f53f922c674885ae8c820a42db5191bcd648161d914d4547a68c906e2346c76a92c638491f7f92bda34916ea924e1248a75992b50e490e5592457d489ec492ac794905c0923ce848962f8c928b42ebd291cd5748269e915dc647b70d92a3e448fd2b923453488d9a91c4c2481e0991553147ae7890e5a0473ee7929b4f48f496922bbe488505
      else
        if p < 13 then
          if p < 12 then
            0x92477848a0bf91d7e748312e8c2d8a4286d186832d3cdc7492ae744907bb923ee348982a8c948642edcd91cf52482899915fc147b9088060aa36b9f192c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a01692adcb490712923e3a4897818c93dd42ed2491cea94827f0915f1847b85f92a53648fe7d9235a5488eec91c614481f5b91568347afca90e6f247403992c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe924626489f6d8c9bc942f510
          else
            0x92b5c4490f0b924633489f7a8c9bd642f51d91d6a2482fe992a49a48fde1923509488e5091c578481ebf9155e747af2e929c0548f54c922c744885bb91bce348162a914d5247a699906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b91d8904831d78c2e3342877a8683d63cdd1d92c83349217a92bf9e4918e592500d48a95492b709491050
        else
          if p < 14 then
            0x92b7bf49110692482e48a1758c9dd142f71891d89d4831e492c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b92ae814907c8923ef048983791cf5f4828a6915fce47b91592c7974920de92bf02491849924f7148a8b892b66d490fb49246dc48a02392add849071f923e4748978e91ceb64827fd915f2547b86c92a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f8ca46b42fdb2
          else
            0x92c99f4922e692c10a491a5192517948aac08ca71c43006392c84d49219492bfb84918ff92502748a96e8ca5ca42ff1192b72349106a92479248a0d98c9d3542f67c91d80148314892c7a44920eb92bf0f491856924f7e48a8c58ca52142fe6892b67a490fc19246e948a0308c9c8c42f5d391d75848309f92a55048fe979235bf488f0691c62e481f7591569d47afe492ca3b49238292c9924922d992c0fd491a4492516c48aab392c8e949223092c05449199b9250c348aa0a8ca66642ffad
  else
    if p < 23 then
      if p < 19 then
        if p < 17 then
          if p < 16 then
            0x92519348aada92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c8c9df842f73f91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd92c90349224a92c06e4919b59250dd48aa248ca68042ffc792b7d949112092484848a18f8c9deb42f73291d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f
          else
            0x92a54448fe8b9235b3488efa8c8b5642e49d90e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b92ad30490677923d9f4896e68c934242ec8991ce0e482755915e7d47b7c492a49b48fde292350a488e5191c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b
        else
          if p < 18 then
            0x9246ea48a03192ade649072d923e5548979c8c93f842ed3f91cec448280b915f3347b87a92a55148fe989235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c8ea49223192c05549199c9250c448aa0b92b7c049110792482f48a17692c84149218892bfac4918f392501b48a9628ca5be42ff0592b71749105e92478648a0cd8c9d2942f67092ae824907c9923ef148983891cf604828a7915fcf47b91692c7984920df92add9490720923e4848978f
          else
            0x92c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a1838c9ddf42f72691d8ab4831f28c2e4e4287958683f13cdd3892c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d8024831498c2da54286ec8683483cdc8f92ae8f4907d6923efe4898458c94a142ede891cf6d4828b4915fdc47b9238060c536ba0c92c7a54920ec92bf10491857924f7f48a8c692b67b490fc2
      else
        if p < 21 then
          if p < 20 then
            0x92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c8c2e684287af86840b3cdd5292ca5649239d92c9ad4922f492c90449224b92c06f4919b69250de48aa2592b7da49112192484948a19092c85b4921a292bfc649190d92503548a97c8ca5d842ff1f92b7314910789247a048a0e78c9d4342f68a92ae9c4907e3923f0b48985291cf7a4828c1915fe947b93092ca49492390
          else
            0x8c9de042f72791d8ac4831f392c84f49219692bfba49190192502948a97092b72549106c92479448a0db91d80348314a92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a03292ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f0891c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b
        else
          if p < 22 then
            0x9250ec48aa3392b7e849112f92485748a19e91d8c648320d92ca5749239e92c9ae4922f592c90549224c92c0704919b79250df48aa2692b7db49112292484a48a19192c85c4921a392bfc749190e92503648a97d8ca5d942ff2092b7324910799247a148a0e88c9d4442f68b92ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac292c8f849223f92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a184
          else
            0x92c11a491a6192518948aad092c90649224d92c0714919b89250e048aa278ca68342ffca92b7dc49112392484b48a1928c9dee42f73591d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae992ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c91249225992c07d4919c4
    else
      if p < 27 then
        if p < 25 then
          if p < 24 then
            0x9251a448aaeb92ca664923ad92c9bd49230492c128491a6f92519748aade8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa348ca69042ffd792b7e949113092485848a19f8c9dfb42f74291d8c748320e92ca5849239f92c9af4922f6
          else
            0x8c893f4272f5866f5142036485ffc04193d33be9767fe5d27a3b7542d9f18c11198ba1883c50728b31f785879a363684308c27865e278b98f385ee964113183b68bb7f651779baba8a4a40849fe32fa47042593686559241e9a585e6018b20cd8576707fcc137a21b68ab13c3b60267407c8409af229f17e3a810434d6a72f2c4a6d7e4992ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c
        else
          if p < 26 then
            0x85102a7411138a4af63af9e08c2e258683c88ca5a242f6548c2d7c3cdc668c24e7867a8a420e9d3c644080609c42fe408c9c6442861a427d853cd3288bb4ad860a5036b93a3cdb148c1b008670a34204b63c5a598056b5426bb23cc1558ba2da85f87d42fcee8c2b813cda6b427c333cd1d68bb35b8608fe805ea142739e866ffa8baac63c59b07fe67b3095658c11c23cc0ac41fb7836372d7a33898c092d865ed03c4886369e297f65c03014aa354f7642f3b0427b8a3cd12d420bf93c619c
          else
            0x3cdb2e8c23af8679523c630836b8ab4274618670bd8bab893c5a733640857a3ce18c12853cc16f41fc3b85f8977fdea98c9dc38c9485427e3b867a97420eaa860b0642ed238c244b8bb4ba3c63a442fda442f50f8679458bb4118609b48c8a9e4274548670b04204c386011f8b3beb85918e36407830961b42db508c12783cc1628ba2e73c51d1418c9d3be2407a343f427c4086789c420caf86090b4194898590e58b32ad8c78cb8c093a3cb8248b99a93c4893857fbb7fd55e7a2b014113ce
      else
        if p < 29 then
          if p < 28 then
            0x3cd1e4420cb03c62538c1a653cc94f8baad43c59be41948a3bea2d363fd030957342daa88b32ae858851411c642a72f08c093b865ede8b99aa85ef4d3b697235bf153014b88a4af784a09a42ffd38c9df74287ad8684098ca67f42f7318c2e598ca71b8683ef42ff108c9d344286ea8683468c250e867ab1420ec43c64678060c38ca52042f5d28c2cfa3cdbe4427dac3cd34f8bb4d4860a778ca6654287868683e2427e48867aa48bb5703c645a8c24583cd342420e0e42fdb18c9bd58c2c44
          else
            0x4287873cdd2a42ff048c2d973cdc81427e493cd3ec8bb571860b148060b78ca51442f5c68c24598679fc420e0f3c63b242750b8671678bac337fe7e83096d28c2c458681e84274623cca0586012d8056d08c128686682941fc3c3c51df35c86042f662427e3c3cd3df420eab3c644e8ca5078c9c728c244c8679ef8bb4bb860a5e8c8b484274fe42056d8601c94195dc3beb7f7fe7db7a3d7e3cc9f84204c43c5a678c127986681c8ba2e885f88b8ac3c6851969301df642fcfc42f467427c41
        else
          if p < 30 then
            0x8bb57f860b228ca5228c9c8d427dae3cd351420e1d3c63c08c8b634275198671754205888601e48b3cb08592533096e042ffae42f719427e4a867aa6420eb9860b158c93eb4195ea8ca46c8c9bd7427cf83cd29b420d673c630a42e3f44274638670bf4204d286012e3beae436408730962a8c82188b33658589088ac3d43b72be4287ae3cdd514300708c2e5a8683fd42ff1e8c9d424286f8427e633cd4068bb58b860b2e36ba183cdc8e8c2cfb86829e8c1bd18671744205873c5b2a8ca70f
          else
            0x8ca74742ffd88c9dfc4287b24300803cdd548ca72c8c2e5d8684008ca5da42f68c8c2db43cdc9e427e663cd4098bb58e860b3143008c42ffd68c2e693cdd538ca68242f7348c251e3cd408420ed48ca71e8c2e4f8683f242ff138c9d378c2da63cdc908c2511867ab43c646a36ba0d8ca52342f5d5427daf3cd3528bb4d7860a7a42751a8671768bac423c5b2c36413e42f7408ca6818c9dec42edf58c251d8bb58c3c647642ff1242f67d867ab3

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62478 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62478 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary626

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary626 (table)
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

theorem cramer_checked : cramer.length = 248 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section WallGroup626
-- Generated by generate.py from 626 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer626

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup626
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary626 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4777 through 4805.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,5],true,4), ⟨60504,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60504,false)]⟩,
   ⟨2,[(835,false),(60504,false)]⟩,
   ⟨3,[(836,false),(60504,false)]⟩,
   ⟨4,[(837,false),(60504,false)]⟩,
   ⟨5,[(838,false),(60504,false)]⟩,
   ⟨6,[(839,false),(60504,false)]⟩,
   ⟨7,[(840,false),(60504,false)]⟩,
   ⟨8,[(841,false),(60504,false)]⟩,
   ⟨9,[(842,false),(60504,false)]⟩,
   ⟨10,[(843,false),(60504,false)]⟩,
   ⟨11,[(844,false),(60504,false)]⟩,
   ⟨12,[(845,false),(60504,false)]⟩,
   ⟨13,[(846,false),(60504,false)]⟩,
   ⟨14,[(847,false),(60504,false)]⟩,
   ⟨15,[(848,false),(60504,false)]⟩,
   ⟨32,[(865,false),(60504,false)]⟩,
   ⟨33,[(866,false),(60504,false)]⟩,
   ⟨34,[(867,false),(60504,false)]⟩,
   ⟨35,[(868,false),(60504,false)]⟩,
   ⟨36,[(869,false),(60504,false)]⟩,
   ⟨37,[(870,false),(60504,false)]⟩,
   ⟨38,[(871,false),(60504,false)]⟩,
   ⟨40,[(873,false),(60504,false)]⟩,
   ⟨41,[(874,false),(60504,false)]⟩,
   ⟨42,[(875,false),(60504,false)]⟩,
   ⟨43,[(876,false),(60504,false)]⟩,
   ⟨44,[(877,false),(60504,false)]⟩,
   ⟨45,[(878,false),(60504,false)]⟩,
   ⟨46,[(879,false),(60504,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4806 through 4810.
def bundle1 : Bundle :=
  ⟨(![0,1,2,5,11],true,4), ⟨60542,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62076,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨40,[(873,false),(60542,false),(62076,false)]⟩,
   ⟨41,[(874,false),(60542,false),(62076,false)]⟩,
   ⟨42,[(875,false),(60542,false),(62076,false)]⟩,
   ⟨44,[(877,false),(60542,false),(62076,false)]⟩,
   ⟨46,[(879,false),(60542,false),(62076,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4811 through 4831.
def bundle2 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60582,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨2,[(835,false),(60582,false)]⟩,
   ⟨3,[(836,false),(60582,false)]⟩,
   ⟨10,[(843,false),(60582,false)]⟩,
   ⟨11,[(844,false),(60582,false)]⟩,
   ⟨16,[(849,false),(60582,false)]⟩,
   ⟨17,[(850,false),(60582,false)]⟩,
   ⟨18,[(851,false),(60582,false)]⟩,
   ⟨19,[(852,false),(60582,false)]⟩,
   ⟨26,[(859,false),(60582,false)]⟩,
   ⟨27,[(860,false),(60582,false)]⟩,
   ⟨34,[(867,false),(60582,false)]⟩,
   ⟨35,[(868,false),(60582,false)]⟩,
   ⟨42,[(875,false),(60582,false)]⟩,
   ⟨43,[(876,false),(60582,false)]⟩,
   ⟨48,[(881,false),(60582,false)]⟩,
   ⟨49,[(882,false),(60582,false)]⟩,
   ⟨50,[(883,false),(60582,false)]⟩,
   ⟨51,[(884,false),(60582,false)]⟩,
   ⟨56,[(889,false),(60582,false)]⟩,
   ⟨58,[(891,false),(60582,false)]⟩,
   ⟨59,[(892,false),(60582,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4832 through 4854.
def bundle3 : Bundle :=
  ⟨(![0,1,3,10,11],true,2), ⟨60632,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨1,[(834,false),(60632,false)]⟩,
   ⟨8,[(841,false),(60632,false)]⟩,
   ⟨9,[(842,false),(60632,false)]⟩,
   ⟨10,[(843,false),(60632,false)]⟩,
   ⟨11,[(844,false),(60632,false)]⟩,
   ⟨18,[(851,false),(60632,false)]⟩,
   ⟨19,[(852,false),(60632,false)]⟩,
   ⟨24,[(857,false),(60632,false)]⟩,
   ⟨25,[(858,false),(60632,false)]⟩,
   ⟨26,[(859,false),(60632,false)]⟩,
   ⟨27,[(860,false),(60632,false)]⟩,
   ⟨32,[(865,false),(60632,false)]⟩,
   ⟨33,[(866,false),(60632,false)]⟩,
   ⟨40,[(873,false),(60632,false)]⟩,
   ⟨41,[(874,false),(60632,false)]⟩,
   ⟨42,[(875,false),(60632,false)]⟩,
   ⟨43,[(876,false),(60632,false)]⟩,
   ⟨49,[(882,false),(60632,false)]⟩,
   ⟨50,[(883,false),(60632,false)]⟩,
   ⟨51,[(884,false),(60632,false)]⟩,
   ⟨56,[(889,false),(60632,false)]⟩,
   ⟨57,[(890,false),(60632,false)]⟩,
   ⟨58,[(891,false),(60632,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4855 through 4861.
def bundle4 : Bundle :=
  ⟨(![0,1,4,5,8],false,3), ⟨60633,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62074,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨7,[(840,false),(60633,false)]⟩,
   ⟨22,[(855,false),(60633,false)]⟩,
   ⟨36,[(869,false),(60633,false)]⟩,
   ⟨38,[(871,false),(60633,false)]⟩,
   ⟨52,[(885,false),(60633,false)]⟩,
   ⟨53,[(886,false),(60633,false)]⟩,
   ⟨54,[(887,false),(60633,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4862 through 4872.
def bundle5 : Bundle :=
  ⟨(![0,1,5,8,9],true,4), ⟨60674,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨1,[(834,false),(60674,false)]⟩,
   ⟨7,[(840,false),(60674,false)]⟩,
   ⟨9,[(842,false),(60674,false)]⟩,
   ⟨13,[(846,false),(60674,false)]⟩,
   ⟨32,[(865,false),(60674,false)]⟩,
   ⟨33,[(866,false),(60674,false)]⟩,
   ⟨40,[(873,false),(60674,false)]⟩,
   ⟨41,[(874,false),(60674,false)]⟩,
   ⟨43,[(876,false),(60674,false)]⟩,
   ⟨44,[(877,false),(60674,false)]⟩,
   ⟨46,[(879,false),(60674,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4873 through 4874.
def bundle6 : Bundle :=
  ⟨(![0,1,5,9,11],true,4), ⟨60682,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,3,4,5,2]⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨44,[(877,false),(60682,false),(62135,false)]⟩,
   ⟨46,[(879,false),(60682,false),(62135,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4875 through 4878.
def bundle7 : Bundle :=
  ⟨(![0,2,3,5,10],true,1), ⟨60748,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60746,![0,1,2,3,4,5]⟩]⟩

def rows7 : List Row :=
  [⟨48,[(881,false),(60748,false),(60746,true)]⟩,
   ⟨49,[(882,false),(60748,false),(60746,true)]⟩,
   ⟨56,[(889,false),(60748,false),(60746,true)]⟩,
   ⟨60,[(893,false),(60748,false),(60746,true)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4879 through 4879.
def bundle8 : Bundle :=
  ⟨(![0,2,5,9,10],false,1), ⟨60845,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,3,4,5]⟩]⟩

def rows8 : List Row :=
  [⟨56,[(889,false),(60845,false),(60843,true)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4880 through 4880.
def bundle9 : Bundle :=
  ⟨(![0,2,5,10,11],false,1), ⟨60849,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62091,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60746,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,3,4,5,2]⟩,⟨62188,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨60837,![0,1,2,4,5,3]⟩,⟨60843,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨57,[(890,false),(60849,false),(62091,false),(60746,true),(60837,true),(60843,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4881 through 4881.
def bundle10 : Bundle :=
  ⟨(![0,3,5,8,10],true,1), ⟨60950,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60948,![0,1,2,3,4,5]⟩]⟩

def rows10 : List Row :=
  [⟨52,[(885,false),(60950,false),(60948,true)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4882 through 4890.
def bundle11 : Bundle :=
  ⟨(![0,3,7,10,11],false,2), ⟨60993,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨10,[(843,false),(60993,false)]⟩,
   ⟨11,[(844,false),(60993,false)]⟩,
   ⟨18,[(851,false),(60993,false)]⟩,
   ⟨26,[(859,false),(60993,false)]⟩,
   ⟨42,[(875,false),(60993,false)]⟩,
   ⟨43,[(876,false),(60993,false)]⟩,
   ⟨50,[(883,false),(60993,false)]⟩,
   ⟨51,[(884,false),(60993,false)]⟩,
   ⟨58,[(891,false),(60993,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4891 through 4891.
def bundle12 : Bundle :=
  ⟨(![0,4,5,8,11],false,3), ⟨61017,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62133,![0,2,3,4,5,1]⟩,⟨62185,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨54,[(887,false),(61017,false),(62215,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4892 through 4892.
def bundle13 : Bundle :=
  ⟨(![0,5,7,8,11],false,3), ⟨61073,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62144,![0,2,3,4,5,1]⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62243,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨54,[(887,false),(61073,false),(62232,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4893 through 4893.
def bundle14 : Bundle :=
  ⟨(![0,5,8,9,10],true,1), ⟨61084,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61082,![0,1,2,3,4,5]⟩]⟩

def rows14 : List Row :=
  [⟨56,[(889,false),(61084,false),(61082,true)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4894 through 4894.
def bundle15 : Bundle :=
  ⟨(![0,6,8,9,11],false,4), ⟨61107,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62156,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨46,[(879,false),(61107,false),(62256,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4895 through 4896.
def bundle16 : Bundle :=
  ⟨(![1,2,3,4,10],true,0), ⟨61134,![0,1,2,3,4,5]⟩,
   ![⟨62060,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,3,4,5]⟩]⟩

def rows16 : List Row :=
  [⟨46,[(879,false),(61134,false),(62060,false),(61132,true)]⟩,
   ⟨60,[(893,false),(61134,false),(62060,false),(61132,true)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4897 through 4898.
def bundle17 : Bundle :=
  ⟨(![1,2,3,4,11],true,0), ⟨61136,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨46,[(879,false),(61136,false),(61131,true)]⟩,
   ⟨60,[(893,false),(61136,false),(61131,true)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4899 through 4900.
def bundle18 : Bundle :=
  ⟨(![1,2,3,5,6],true,4), ⟨61138,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨44,[(877,false),(61138,false)]⟩,
   ⟨46,[(879,false),(61138,false)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4901 through 4903.
def bundle19 : Bundle :=
  ⟨(![1,2,5,6,9],true,4), ⟨61224,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨15,[(848,false),(61224,false)]⟩,
   ⟨34,[(867,false),(61224,false)]⟩,
   ⟨44,[(877,false),(61224,false)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4904 through 4906.
def bundle20 : Bundle :=
  ⟨(![1,4,5,6,8],true,3), ⟨61414,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62296,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨4,[(837,false),(61414,false)]⟩,
   ⟨5,[(838,false),(61414,false)]⟩,
   ⟨6,[(839,false),(61414,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4907 through 4907.
def bundle21 : Bundle :=
  ⟨(![1,5,6,8,9],true,4), ⟨61472,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows21 : List Row :=
  [⟨46,[(879,false),(61472,false)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

-- Optional core positions 4908 through 4911.
def bundle22 : Bundle :=
  ⟨(![2,3,5,6,10],false,1), ⟨61585,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61583,![0,1,2,3,4,5]⟩]⟩

def rows22 : List Row :=
  [⟨49,[(882,false),(61585,false),(61583,true)]⟩,
   ⟨53,[(886,false),(61585,false),(61583,true)]⟩,
   ⟨57,[(890,false),(61585,false),(61583,true)]⟩,
   ⟨60,[(893,false),(61585,false),(61583,true)]⟩]

theorem verified22 : checked key table bundle22 = true := by decide +kernel

theorem accepts22 : rows22.all (accepts bundle22) = true := by decide +kernel

theorem decoded22 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows22, Satisfied v w :=
  group diag fit bound active verified22 accepts22

-- Optional core positions 4912 through 4912.
def bundle23 : Bundle :=
  ⟨(![2,3,5,10,11],true,1), ⟨61594,![0,1,2,3,4,5]⟩,
   ![⟨60745,![1,2,3,4,5,0]⟩,⟨62281,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨60746,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨61584,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows23 : List Row :=
  [⟨57,[(890,false),(61594,false),(62281,false),(60745,true),(61584,true)]⟩]

theorem verified23 : checked key table bundle23 = true := by decide +kernel

theorem accepts23 : rows23.all (accepts bundle23) = true := by decide +kernel

theorem decoded23 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows23, Satisfied v w :=
  group diag fit bound active verified23 accepts23

-- Optional core positions 4913 through 4913.
def bundle24 : Bundle :=
  ⟨(![2,3,6,10,11],false,1), ⟨61615,![0,1,2,3,4,5]⟩,
   ![⟨60754,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,1,3,4,5,2]⟩],
   ![⟨60753,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,3,4,5,2]⟩,⟨61583,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨61603,![0,1,2,4,5,3]⟩,⟨61609,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows24 : List Row :=
  [⟨49,[(882,false),(61615,false),(60754,true),(61584,true),(61603,true),(61609,true)]⟩]

theorem verified24 : checked key table bundle24 = true := by decide +kernel

theorem accepts24 : rows24.all (accepts bundle24) = true := by decide +kernel

theorem decoded24 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows24, Satisfied v w :=
  group diag fit bound active verified24 accepts24

-- Optional core positions 4914 through 4914.
def bundle25 : Bundle :=
  ⟨(![2,5,6,9,10],false,1), ⟨61735,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩]⟩

def rows25 : List Row :=
  [⟨49,[(882,false),(61735,false),(61733,true)]⟩]

theorem verified25 : checked key table bundle25 = true := by decide +kernel

theorem accepts25 : rows25.all (accepts bundle25) = true := by decide +kernel

theorem decoded25 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows25, Satisfied v w :=
  group diag fit bound active verified25 accepts25

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17, ``decoded18, ``decoded19, ``decoded20, ``decoded21, ``decoded22, ``decoded23, ``decoded24, ``decoded25] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup626

-- cert29 section WallGroups626
-- Generated by generate.py from 626 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup626

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup626
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary626 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17) ++ rows18) ++ rows19) ++ rows20) ++ rows21) ++ rows22) ++ rows23) ++ rows24) ++ rows25)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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
    (decoded15 diag fit bound active))
    (decoded16 diag fit bound active))
    (decoded17 diag fit bound active))
    (decoded18 diag fit bound active))
    (decoded19 diag fit bound active))
    (decoded20 diag fit bound active))
    (decoded21 diag fit bound active))
    (decoded22 diag fit bound active))
    (decoded23 diag fit bound active))
    (decoded24 diag fit bound active))
    (decoded25 diag fit bound active))

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary626.free] at h
  exact active s h

theorem rows_length : rows.length = 138 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup626

-- cert29 section MinorProducts626
-- Generated by generate.py from 626 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,523 product atoms used by the optional
point-626 core. A second packed table selects 1,536 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts626
open Maths.Counterexample
open MinorDictionary626 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 95556 then
    if x < 81940 then
      if x < 67748 then
        if x < 65285 then
          0xf2d2ec560fef70000ec550fef4f29af28b0fadff27b00000fabb0000f2a50fab80000f2b60faaaf26e00000faa9f27cf2a40faa70000ece00fa17f26becdf0fa14f29aec730fa130000ec740fa10f26aecdc0f9ca0000ecdb0f9c9f27aecab0f9c60000ecac0f9c5f26cecb40f82e0000ecb30f82df26cec7e0f72a0000ec7d0f7290000ec640f726f27bec630f725f26bec7c0f6fe0000ec7b0f6fd0000f27b0f4fef26e00000f4fdf27cec560f4e30000ec550f4e0f26bec650f4d60000ec660f4d50000ec570f463f26cec580f460
        else
          0xf26cedb1107d20000edb2107d10000ed6b107cef27bed6c107cdf2d1eca4107ca0000eca3107c90000ed9b107baf26ded9c107b9f26bedab1074a0000edac10749f26beda31066a0000eda4106690000eda11063ff26beda21063c0000ed4910397f27aed4a103940000ec7a10387f2d1ec7910384f2d20000102ef0000f285102ecf26bed6e101860000ed6d101850000ed4a1003ff26bed491003c0000ed4a10032f269ed4910031f2d1ec580ff1e0000ec570ff1d0000ed3a0ff1af26ded390ff19000000000ff06f26ef2d10ff05
      else
        if x < 71501 then
          0xee961170ff26cee951170cf27bee401170b0000ee3f117080000ed2e11707f2d1ed2d117040000f2cc1149bf2d10000114980000ee5e11332f26dee5d11331f2d20000111730000f2be11170f26bee59110b60000ee5a110b50000ed96110b2f29aed95110b1f26aee59110ae0000ee5a110adf27aee04110aa0000ee03110a9f27cedfa10f9f0000edf910f9cf26bee1310c0e0000ee1410c0d0000ed6010c0af29aed5f10c09f26aee1310c060000ee1410c050000f2a11093ef2d200001093df2d2ecaa108a70000eca9108a4
        else
          0xf0d913f2af269f0da13f29f26ef08c13975f2d2eef5139730000eef6139700000ed6b1396ff33ded6c1396c0000f08b13956f26df08c13955f269f09913953f269f09a139510000f09a139500000f08f1375ff26bf0901375c0000f08f1375bf26af09013758f26e0000135f70000f3ac135f4f2d20000135f30000f347135f0f2d1f346135ce00000000135cd0000f03e1337af269f03d133790000ef3d1220ef269ef3e1220d0000eecc119eaf26deecb119e90000f33c1189af26e0000118990000ee9a1174ef269ee991174d
    else
      if x < 91530 then
        if x < 91310 then
          0x1d9f26c164ad00880000164aa0208f26b164a9009f0000164a6021ff26a164a5004100001647a01c1f26c16479007000001647601f0f26b16475001100001642e0191f26c1642d01850000164230005f26c1642001900000163ef0010f26b163ecf269f259163530000f25a16350f26bf1f0156b20000f1ef156b10000f0e1156aef29af0e2156adf269f13a147b30000f139147b0f269f136147030000f13514700f269f134146cf0000f133146ccf26bf126144d20000f125144d1f269f126144c3f26ef3ca140170000000014014
        else
          0x2d3f26a16589010100001657a0281f26c16579013000001657602b0f26b1657500f50000165660275f26c16565012400001656202a4f26b1656100d70000165360257f26c16535012df2691653202ad000016531025100001652f00d100001652e0251f26c1652d00d1f26c1652c00e80000165120268f26b1651100ff00001650e027ff26a1650d00dc0000164fe025cf26b164fd00f30000164fa0273f26a164f902500000164ef00d00000164ee0250f26b164ed00d0f26b164ec00c40000164e20244f26b164e100590000164ae
      else
        if x < 95169 then
          0x13c00001721602bcf27817215015300001721202d3f2761721101240000171f202a4f278171f102a20000171c70122f274171c401e200001708701e2f274170850062f27417084009c000016696021cf26e16695005400001664e01d4f26e1664d01ce00001664b004ef26e1664801bc000016637003cf26e1663401a400001661f0024f26e1661c018c000016607000cf26e1660401b80000165d70038f26d165d401b20000165d30032f26d165d0010d000016592028df26c16591013c00001658e02bcf26b1658d015300001658a
        else
          0x186f27c1754300060000175400197f27b174ef00170000174ec0191f27b174eb00110000174e80185f27b174e300050000174e002bcf27917497013c00001749402d3f27717493015300001749002a4f279174730124f2791747202a4000017471012400001747002a20000174470122f27517444012100001744202a1f27117441025cf2791741700dc0000174140273f2771741300f30000174100244f279173f300c4f279173f202440000173f100c40000173f000c20000173c60242f275173c500c10000173c20241f271173c1
  else
    if x < 110801 then
      if x < 98510 then
        if x < 97285 then
          0x31000017c0201b1f27e17c010190000017bcf0010f26b17bcc0184000017bc30004f26b17bc001f2f27c175b700720000175b40251f27b175b300d10000175b001ecf27c175af006c0000175ac024bf27b175ab00cb0000175a801e6f27c175a700660000175a40245f27b175a300c50000175a00042f27c1757a01c2000017579003cf27c1757601bc00001757501b6f27c1757300360000175700198f27c1754f001800001754c0192f27c1754b0012f27c1754a01920000175490012000017548018cf27c17547000c000017544
        else
          0x192f27c180cd01f2000017e9b0072f27b17e9801f0000017e970070f26c17e940066000017e8601e6f27b17e850064f26c17e800281f28317d8f0101f28317d8e0281000017d8d0101000017d8c0275f28317d8300f5000017d800251f28317d3b00d1000017d3802b0000017d370130f26b17d340244000017cc300c4f26b17cc00041f28317c8e01c1000017c8d003bf28317c8a01bb000017c890091000017c860211f27e17c8501b5f28317c830035f28317c8201b5000017c810035000017c80003d000017c0601bdf27e17c05
      else
        if x < 100806 then
          0x1ecf28b189c5006cf28b189c401e60000189c300660000189c201e6f28b189c10066f28b189c0018c00001890f000cf28b1890c024bf27b1890b00cb00001890800980000188e60218f286188e500680000188c601e8f286188c5000bf27b18846018b0000188450275ec6f1828300f5ec701828000d1ec6f1824e00ff000018236027ff2821823500f300001822a0273f28218229027df2801822700fd0000182240271f2801822300f1000018220024f00001821700cff282182140241f2801820300c100001820000120000180ce
        else
          0x12200001b0ce02a2f2971b0cd02a4f2781b0c3012400001b0c00275f2831b07300f500001b070021200001afd70092f2971afd40211f2921afd3009100001afd00035f2831af3201b500001af3100fbf28b18cee027b000018ced012a000018cea02aaf28a18ce900cbf28b18c8e02aa000018c8b012af26e18c8800c5f28b18c8602a4000018c830124f26e18c80021c000018a07009cf28b18a040216000018a030096f28b18a0000720000189ce01f2f28b189cd01220000189ca02a2f286189c901ec0000189c7006c0000189c6
    else
      if x < 112791 then
        if x < 112151 then
          0x152ec8f1b61402a300001b5f30123f2991b5f00122ec901b5e602a1f2941b5e3012100001b5e0021600001b4f30096f28b1b4f002d200001b3970152f2981b394015100001b39202d1f2931b39102a400001b343012400001b34202a4f2791b3410124f2791b34000f200001b3160272f2981b31500f100001b3120271f2931b31100c400001b2c20244f2791b2c1003cf28a1b1ba01bc00001b1b9003100001b1b601b1f2931b1b502d200001b117015200001b11602d2f2971b1150152f2971b1140130f2781b0d202b000001b0d1
        else
          0x28f29d1b894019c00001b88b001cf29d1b88802bc00001b6b3013cf29a1b6b002b600001b6af0136f29a1b6ac02b000001b6ab0130f29a1b6a802aa00001b6a7012af29a1b6a402a400001b6a30124f29a1b6a0026200001b69700e2f29a1b694025000001b68b00d0f29a1b688024a00001b68700caf29a1b68401f600001b66f0076f29a1b66c01f000001b66b0070f29a1b66801ea00001b667006af29a1b664019600001b64f0016f29a1b64c019000001b64b0010f29a1b648015300001b62202d3f2991b62102d2ec901b617
      else
        if x < 113882 then
          0x9600001bcd80275f29f1bcd700f500001bcd402d3f26b1bcd3015300001bcd0004ef2a01bc3e01ce00001bc3d00f3f29d1bc3a027300001bc390042f29a1baaa01c200001baa9003ff26b1baa601bf00001baa5003cf29a1baa201bc00001baa10039f26b1ba9e01b900001ba9d003100001ba9a01b1f29c1ba99010d00001ba1e028df29e1ba1d013c00001ba1a02bcf29d1ba1900ef00001b9de026ff29e1b9dd0145f29b1b9da02c500001b9d9026900001b9d700e9f29e1b9d400e800001b9960268f29d1b99501a800001b897
        else
          0xdcf2b21dda0025af2ae1dd6700da00001dd6402bcf2b11dba3013c00001dba0013af2ad1db6602ba00001db65007af2ad1da2601fa00001da250136f2a41c42e02b600001c42d02b600001bf2f0136f2a01bf2c025600001bf0f00d6f2a01bf0c00baf2a01bd2e0299f29f1bd2b011900001bd2802dff29d1bd27015f00001bd2400aef2a01bd12028df29f1bd0f010d00001bd0c02d3f29d1bd0b015300001bd0800a2f2a01bcf60281f29f1bcf3010100001bcf002dff26b1bcef015f00001bcec0216f2a01bcdb0096f2a01bcda

private def productPage1 (x : Nat) : Nat :=
  if x < 153506 then
    if x < 135469 then
      if x < 130496 then
        if x < 124990 then
          0x251f2b61e83d0130f29a1e83a02b000001e839006000001e81e01e0f2b71e81d01da00001e81b005af2b71e818005400001e81601d4f2b71e815004e00001e81201cef2b71e81101c200001e80b004200001e80a01c2f2b71e8090042f2b71e80801bc00001e807003cf2b71e80401b600001e803003600001e80201b6f2b71e8010036f2b71e800004700001e7ae01c7f2b61e7ad004100001e7aa01c1f2b61e7a90010f29a1e74a019000001e7490004f29a1e742018400001e74102baf2ae1dde7013a00001dde4025c00001dda3
        else
          0x96ecf11fd74015300001fd7202d3f2831fd7101f200001fba70072f2b61fba401f000001fba30070f29f1fba001ef00001fb9f006ff2831fb9c011500001fa3e0295f2ba1fa3d010900001fa3a0289f2ba1fa3900ff00001fa2e027ff2821fa2d010d00001f5aa028df2bd1f5a90115f2b81f51e029500001f51d0268f29d1f4f700e800001f4f401cd00001f4ab004df2bd1f4a802a300001eb630123f27c1eb60009600001e8860216f2b71e88500f500001e8820275f2b61e881007200001e84201f2f2b71e84100d100001e83e
      else
        if x < 130985 then
          0x295f2bc1ff3f011500001ff3c027df2bc1ff3700fd00001ff340271f2bc1ff3300f1f2bc1ff32027100001ff3100f100001ff30025000001ff0f00d0f2a01ff0c01ce00001fe2b004ef2b71fe2801c800001fe270048f2b71fe2401bdf2bc1fe23003d00001fe2001c200001fe1f004200001fe1e01c2f2b71fe1d0042f2b71fe1c01bc00001fe1b003cf2b71fe1801b1f2bc1fe17003100001fe14019200001fddb0012f2b71fdd8019000001fdd70010f2a01fdd4018600001fdc70006f2b71fdc4018400001fdc30004f2a01fdc0
        else
          0xae00002112a022ef2c52112900a200002111e0222f2c52111d015200002111a02d2f2c121119021600002111300960000211120216f2c5211110096f2c52111000720000210da01f2f2c5210d90130f2a4210d602b00000210d501220000210d202a2f2c1210d100b0000020ffe0230f2c120ffd00aa000020ffa022af2c120ff90098000020ff60218f2c120ff50092000020ff20212f2c120ff1022ef2c420c2b00ae000020c280230f2bf20aff00b0000020afc022af2bf20afb00aa000020af8010decf11ffaa028decf21ffa9
    else
      if x < 149539 then
        if x < 148150 then
          0x2eaf2d0242b501690000242b202e9f2cc242b1013c00002427202bcf2b224271028a000024237010a000024236028af2d024235010af2d024234028df2bd23fa3010d000023fa00273f29823b5300f3000023b50010df2c52141e02d300002141b0153f2c3214180101f2c52140a02df000021407015ff28a2140402d20000214030152f2c22140000f5f2c5213f602d30000213f30153f28a213f000fbf2b72133e027b00002133d027900002133b00f900002133a0279f28a2133900f9f28a2133800b400002112e0234f2c52112d
        else
          0x36f2d22482200360000248200192f2d22480b00120000248080186f2d224803000600002480000590000247fa01d9f2d1247f900470000247ee01c7f2d1247ed00410000247ea01c1f2d1247e900110000247ca0191f2d1247c901850000247c30005f2d1247c001690000247b202e9f2ce247b102d10000247a301510000247a202d1f2ce247a10151f2ce247a00130f2b32477202b00000247710122ed2a2476c009cf2c52468a021c00002468900910000246860211f2ce2468502b9f2cd245030139000024500016a0000242b6
      else
        if x < 153283 then
          0x2f26d256c0010100002567a0281f2dd25679013000002567602b0f2dc2567500d100002562e0251f2dd2562d024500002562300c5f2dd2562000e80000256120268f2dc2561100ff00002560e027ff2da2560d02440000255e300c4f2dc255e000a2f2d224896022200002489501010000248920281f2d124891008af2d224876020a00002487500e90000248720269f2d12487101daf2d22483b005a00002483801cef2d224833004e00002483001c2f2d22482b004200002482801bcf2d224827003c00002482401b6f2d224823
        else
          0x2220000257a1008af2de2578a020a0000257890072f2de2577201f200002577101ecf2de2576f006c00002576c02a800002576b0128f26d2576801daf2de2575b005a00002575801c8f2de25747004800002574401c2f2de25743004200002574001aaf2de2572b002a0000257280192f2de25713001200002571001d00000256df0050f26d256dc01ca0000256db004af26d256d801b80000256d70038f26d256d401b20000256d30032f26d256d001a00000256cf0020f26d256cc01880000256c70008f26d256c401820000256c3
  else
    if x < 175251 then
      if x < 160588 then
        if x < 157379 then
          0x1220000266c00101f2d826672028100002667100d000002666e0250f2e32666d0251f2d82661700d100002661401e2f274265830062000026580011fed4a25abc0170000025aba02f0f2de25ab90299f2d225a370119000025a34028a000025a33010af2de25a300281f2d225a170101000025a140272000025a1300f2f2de25a1000b4ed4a258b600a2ed4a258aa0222ed49258a90072ed4a2588a01f2ed4925889023af2de257bb00ba0000257b80228f2de257a700a8f2de257a602280000257a500a80000257a400a2f2de257a2
        else
          0x66ed4a272a202bcf2e42699b013c00002699802d3f2e226997015300002699402eaf27526993016a0000269900130f2e42698602b000002698502a4f2e426977012400002697402d2f275269730152000026970012ff2e22696602af0000269650268f2e42693300e8000026930027ff2e22692f00ff00002692c00d0f2e42690602500000269050242f275268c300c20000268c00072f2de2681601f200002681502b00000267070130f2e32670401240000266f602a4f2e3266f50152f274266f202d20000266f102a2f274266c3
      else
        if x < 172930 then
          0x271f2f42a38100d000002a34e0250f2dc2a34d00c400002a3420244f2dc2a3410192f2eb2a1db001200002a1d8019000002a1d70010f2dc2a1d400d0000028f4e0250f2d728f4d01c1f2f828f0f0041000028f0c003d000028e8601bdf2ee28e850031000028e8201b1f2ee28e8101c8f2eb2782f004800002782c00410000277ea01c1f2ea277e9001100002746a0191f2e62746902a4ed66274030124ed66274020124ed652740002aded52273e7012ded52273e6012ded51273e402a1ed51273e10251f2dd2734f00d100002734c
        else
          0xa200002ac920222f2fe2ac9100a2f2fe2ac9001f200002ac53007200002ac5201f2f2fe2ac510072f2fe2ac50006600002ac4601e6f2fe2ac450122f2862ac4202a200002ac410191f2e62aad3001100002aad001daf2fd2aa5b005a00002aa5801c8f2fd2aa47004800002aa4401c2f2fd2aa430042f2fd2aa42004200002aa400012f2fd2aa1201d000002a9df0050f2852a9dc01ca00002a9db004af2852a9d80281f2fa2a40f010100002a40c0251f2fa2a3bb00d100002a3b802b000002a3b70130f2dc2a3b400f100002a382
    else
      if x < 187831 then
        if x < 177144 then
          0x197f2ea2b3cf001700002b3cc00d1f2fe2af1e02b000002af1b0130f2de2af18024bf2fe2af1700cb00002af1402aa00002af13012af2de2af1002a8f2872af0f012800002af0c0119f2e72aef2029900002aef100e800002aeee0268f2fd2aeed00ff00002aeea027ff2fc2aee90107f2e72aec6028700002aec500d600002aec20256f2fd2aec10011f2e72acde019100002acdd001000002acda0190f2de2acd9024000002acbf00c0f2fe2acbc02e5f2fb2acbb016500002acb8022800002ac9700a8f2fe2ac94022200002ac93
        else
          0x7200002ddb402ddf3022dc9f015d00002dc9c02b0f2e42dc570130f2e42dc5602b000002dc55013000002dc54027200002dc1300f200002dc120272f2982dc1100f2f2982dc100250f2e42dbd700d000002dbd4001200002da620192f2fd2da610010f2e42da5e019000002da5d02b000002d9d7013000002d9d602b0f2e32d9d50130f2e32d9d4010100002d9860281f2f82d985009d00002d8de021df3012d8dd01b500002d8370035f2f82d83401b200002d8330032f2972d83000b4edab2b4b401d9f2ea2b3fb005900002b3f8
      else
        if x < 211864 then
          0x153000033b9602d3f32033b95016a000033b9202eaf2b033b910281000033ac30101000033ac20281f31333ac10101f31333ac0027f000033abf00ff000033abe027ff2e433abd00fff2e433abc02bcf320334a7013c0000334a402eaf2ae334a3016a0000334a000e90000306d60269f316306d501a800002f8970028f3102f894024000002eabf00c0f3072eabc029ff3062eabb011f00002eab800c4f3052e982024400002e981015dedc12e9260130ed652e8ee02b0ed662e8ed02ddf3032df1d0122ec902dee201f2f2fe2ddb7
        else
          0x140f2bf38f7202c0000038f71022af2bf38e7b00aa000038e780222f33538da30188000038cc70008f2be38cc4028d0000385ab010df334385a80268f315384f700e80000384f40109000037dba0289f32e37db900c4f31337d820244000037d81028900003739b0109f32a37398027ff3273585700ff000035854028a000035853010af32535850006000003489e01e0f3253489d005400003489601d4f32534895004200003488a01c2f32534889000af305347c6018a0000347c50136f32133c2e02b6000033c2d010df32133b98

private def productPage2 (x : Nat) : Nat :=
  if x < 325693 then
    if x < 255159 then
      if x < 248168 then
        if x < 242598 then
          0x2ea00003b3a3016af2cb3b3a000aa00003b272022af2cb3b271009200003b2620212f2cb3b261006200003b24201e2f2cb3b2410005f32f3b1c6018500003b1c5000200003b1c20182f2cb3b1c10165ee9a3a23c017000003a23a02f0f3373a23902d3edac3a2070153edab3a20402d200003a2030152f2c53a200004d00003997201cdf32639971023af337394bb00ba0000394b800a2f337394a202220000394a100b000003937e0230f2c13937d0119f323391f602990000391f500e8f335391f00084000038f760204f33638f75
        else
          0x240f33d3c93f00c000003c93c029ff33c3c93b011f00003c938004ef33d3c8b201ce00003c8b10042f33d3c8aa01c200003c8a90175eeb03c83e02f5eeaf3c83d02bcee443c80b013cee433c808028df3343c7cb010d00003c7c802eaed2a3c5b3016aed293c5b00130f3213c57602b000003c5750222f3373c49700a200003c4940072f3373c44201f200003c4410070f3213c43e01f000003c43d00e800003c0060268f3203c005022af2cf3bcf300aa00003bcf0010deeb03b5a4016af2cc3b5a202ea00003b5a100aeeeb03b3a6
      else
        if x < 251127 then
          0x78f3463d4f402a800003d4f30128f3453d4f001a400003d49f0024f3463d49c018c00003d487000cf3463d48400e800003d3b60268f3443d3b500ff00003d3b2027ff3423d3b100e200003d3ae0262f3443d3ad00f900003d3aa0279f3423d3a900dc00003d3a6025cf3443d3a500f300003d3a20273f3423d3a101f200003d0170072f33c3d014006df26c3d012011f00003cb3e029ff3403cb3d014e00003cb3a02cef33f3cb39016500003cb3602e5f33e3cb35019600003c9770016f33f3c974018a00003c96b000af33f3c968
        else
          0x17000003e4b400fbf3493dafe02d1f3463dafb015100003daf80263f3493dad700e300003dad40139f3463dad2024bf3493daaf00cb00003daac0121f3463daaa0245f3493daa700c500003daa40121f26e3daa2010df33d3da7e028d00003da7d0109f26e3da7a028900003da7900fbf33d3da5e027b00003da5d00f1f3463da5a027100003da5900f5f33d3da56027500003da5500f1f26e3da52027100003da5100c000003d8be0240f3493d8bd017000003d8ba02f0f3473d8b9021c00003d897009cf3493d89401f800003d4f7
    else
      if x < 282216 then
        if x < 261700 then
          0x13c00003fd9e02bcf3573fd9d015300003fd9a02d3f3563fd99012a00003fd8602aaf3573fd85012400003fd8202a4f3573fd8102a8eee83fd670128eee73fd640122eee83fd6202a2eee73fd61010deecc3fd32028deecb3fd3100dc00003fd2e025cf3573fd2d00f300003fd2a0273f3563fd2900cbeecb3fcc402a100003e6c30121f2713e6c000e200003e6a20262f3513e6a100f900003e69e0279f34f3e69d024100003e64300c1f2713e64002cef3503e4bf014e00003e4bc02e5f34e3e4bb016500003e4b802f0f34c3e4b7
        else
          0x279f37144e6700f9000044e6400d7000043f460257f36f43f450128f36d43f4202a8000043f41012d000043f3e02adf36843f3d0042f35e41d9a01c2000041d99027ff360411bb00ff0000411b80295f280411b701150000411b40271f280411a300f10000411a00241f2804118300c10000411800287000040d170107f36140d1400fb000040d0a027bf36140d090047000040c1601c7f36140c1501bb000040c0b003bf36140c080016f33f40b560196000040b550198f35a3fe4f001800003fe4c018cf35a3fe47000c00003fe44
      else
        if x < 286650 then
          0x2f0ef4745fb90153000045fa602d3f37445fa50169000045fa202e9f29445fa102a1000045f630121f29445f60006c000045e2a01ecf36945e290158000045d1e02d8f37345d1d02d1f29345d130151000045d10012a000045cca02aaf35145cc902a4000045cc70124f35145cc402a1f29345cc30121000045cc00278000045c9f00f8f37345c9c00ca000045c4a024af35145c4901bcf36845b3b003c000045b38027bf361459fb00fb0000459f800cbef4844e90012af34d44e8e02aa000044e8d0262f37344e6b00e2000044e68
        else
          0x2bcf3954de2b013c00004de2802b600004c72f0136f3924c72c010df3924c69a02d3f3914c697015300004c69402e9f2ab4c693016900004c69000fbf37d4c5b2027b00004c5b100f9f3514c5ae027900004c5ad013c00004bfa602bcf3914bfa5016900004bfa202e9f2a94bfa1013900004bf6202b9f2a94bf6102cef3904bd3f014e00004bd3c02f0f38c4bd3b017000004bd38029ff37b4843f011f00004843c02cef37a4843b014e00004843802a4f35747b630124000047b600165000045fbe02e5f37445fbd0170ef4845fba
  else
    if x < 375398 then
      if x < 355773 then
        if x < 347251 then
          0x151f2ca54c7000f9000054bda0279f37354bd900e3f046546480142f38d5464602c20000546450262f38d545b300e20000545b0027bf3a75367f00fb00005367c02d1f3a25367b01510000536780263f3a75365700e300005365402b9f3a25365301390000536500204f3a35196f008400005196c02950000501bf0115f2bc501bc00fd0000501b6027df2bc501b5025600005019700d6f37d5019401c80000500a70048f399500a40289f2ba4fcbb010900004fcb8024900004fc8b00c9f3604fc88011f00004f83e029ff39c4f83d
        else
          0x170000056dba02f0f3ad56db90175000056db602f5f3ab56db50072f3ab5675601f200005675500d10000567520251f3aa56751010df05b55e2602e9000055e230169f2d055e200109000055d720289f2d055d7102d10000558230151f2ce5582000b400005572a0234f3a4557290139f2cd5558202b90000555810204f3a35545b008400005545801090000552b20289f2cc552b102f0f3a8550bf01700000550bc00fbf04b54c8202d9000054c7f0159f37354c7c00f5f04b54c7a02d3000054c770153f37354c7402d1000054c73
      else
        if x < 367279 then
          0x170f34959aae0170000059aac02e9f09059aab0169f08f59aa80128f3be59a5e02a8000059a5d012df08f59a58011f00005983e029ff3be5983d011ff3be5983c017500005983a02f5f3bd59839028100005976f0101f3ad5976c027d00005976b00fdf2de597680240f3be595bf00c00000595bc00a2f3be595a202220000595a10072f3be5957201f2000059571029ff3b6579bf011f0000579bc02cef3b5579bb014e0000579b802e5f3b3579b701650000579b400c1f2d5578c202410000578c1011f000056dbe029ff3ae56dbd
        else
          0x2a8eee85ba6501f200005b9330072f3be5b930014ef0aa5ae3e02cef0a95ae3d0165f0a45ae3a02e5f0a35ae3900b4f0a45a5ae02f0f34e5a5ab017000005a5a80068f34e5a44601e800005a44502cef3c25a3bf014e00005a3bc02e5f3c05a3bb016500005a3b8012df2e05a34e02ad00005a34d0128f34d5a34a02a800005a34900cdf2e05a2ce024d00005a2cd014e00005a13e02cef3c15a13d016500005a13a02e5f3bf5a13902f0f3be59abf0170000059abc02f5f09059abb0175f09059aba0175f08f59ab802f0f34959aaf
    else
      if x < 428986 then
        if x < 400838 then
          0x1e6f3db61dc50122f36461dc202a2000061dc1021ff3d861cfb009f000061cf801e2f36461cc30062000061cc001d0000061b5f0050f36361b5c0251f3d75f93f00d100005f93c02b000005f93b0130f3b55f93802adf2f45f937012d00005f9340192f3cb5f75f001200005f75c019000005f75b0010f3b55f758018df2f45f757000d00005f75400f900005ea320279f3d45ea31024d00005ea0700cdf2f05ea04001800005e8d60198f3c75e8d50198f3c75c04f001800005c04c013600005ba9602b6f3c45ba950128eee75ba66
        else
          0x2cef3ef68bb90259000068adb00d9f30d68ad802b60000683af0136f3ed683ac00c0f3ed681be029ff3ec681bb011f0000681b802e5f3ea681b701650000681b40165000064d3e02e5f3de64d3d02ad000064cef02adf30364ced012df30364cec0278f37364a1b00f8000064a1801c2f3da648cb00420000648c801bdf302648c7003d0000648c40287f3d56478f010700006478c01c7f3d56464f004700006464c0170000063cae02f0f36f63cad0169f12563caa02e9f12663ca90072000061dd201f2f3db61dd10066000061dc6
      else
        if x < 479638 then
          0x216f40d751950152f3a07519202d2000075191023af40c74cbb00ba000074cb8029ff40a7343f011f00007343c0115f3307339e029500007339d0109f3307339a02890000733990115000072c3e0295f32e72c3d0109000072c3a0289f32e72c39027d000072c3700fdf32e72c34024a000072c0b00caf3ed72c08005400006f41601d4f4016f415014e00006d2be02cef3fb6d2bd02c500006d26f0145f31c6d26c026500006d1ef00e5f31c6d1ec02cef3fa6d03f014e00006d03c011f000068bbe029ff3f068bbd014e000068bba
        else
          0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff0170f05b77bbe02f0f05c77bbd0148f3fd77b9a02c8000077b9902f5eeaf7793f0175eeb07793c0170f04b776ba02f0f04c776b9015df33b776ae02dd0000776ad00a8f40d7759e022800007759d02f0f0457743b0170f0467743802c500007740f0145f33a7740c0115f3397713e029500007713d0096000075196

private def productPage (x : Nat) : Nat :=
  if x < 122275 then
    productPage0 x
  else
    if x < 233333 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1d38985460e9acc233474d06118a3a62304921d2f982480e958c02f874a6601683a4a300971d239804a8e910c024c747c5fab43a3b2fd581d1a97ea78e8c8bf52c74585fa243a292fd101d1197e728e880bf374742e5e13e3a112f0311d07178148e820bbffc740a5dff63a022eff71cfe177230e7e4bb8f073ec5dc7239f32ee311cf6976af0e7a8bb57073ce5daa439e42ed501cef174450e76cba22073aa5cafc39d22e57c1ce7972b98e730b95bc738c5c9f439c32e4f81cdd16f7d8e6dcb7bdc73625bd5239ae2dea11cd416f410e694b7a0073385ba5439992dd20
        else
          0x1d9b9a2920ecd0d1484766268a323b2e345161d959a2860ec94cf748764467b903b1c339971d8c99cc98ec4ccd1647620668a23b0a332221d83999100ec10cc85c7602664263afb3320a1d7c199040ebd4cc7f875e4663f83aec32ede1d749976a8eb8cc90a875c0648503add3241f1d6d1920d8eb50c904875a2648203acb31bbb1d6418ddb8eb08c67d4757e633da3ab6317761d5998bba0eac0c5dac755a62ece3aaa3175e1d5398bae0ea84c5cbc753c62e563a98315de1d4a98aee0ea3cc4cf87518626783a86312be1d419895a0e9f4c2b1874f4615783a7430a96
      else
        if x < 3 then
          0x1e0c2020a0f0550102c78248080e3c0c3d7191e049eb888f00cf542878007aa023bfa3d46d1dfb9ea328efc4f39d877dc79ce83be83ce4b1def9e0230ef70f00f077ac77afe3bd33bd7b1de51d6308ef1ceb1647788758a23bc13ac4e1ddf1d6220eee0eb00c776a757fe3bac3abfa1dd49d5fc8ee98eafd47746757e23b9a3a61e1dcb9d30a0ee44e9848771c74c103b823a1e51dbf9d0ee8edf0e876476f2743a23b733a16a1db81d0b38eda8e69bc76ce734d63b613662b1daf1b3138ed60d36fc76aa69b763b4c349cf1da49a4e58ed0cd17ac768068bce3b3a3452e
        else
          0x1e79a18310f3c10c18079ce860643ce4430301e70a18130f3790c09079b085f443cd542fa01e69217cb8f33d0be4c798685f1a3cc042f8a1e5ea17c40f2e90be14796e85f083cae42f361e55a179a0f2a10bca8794a85e503c9c42efa1e4ca177c0f2590bbb8792685dd83c8a42ecd1e43a17650f2110bb20790285d8a3c7b42ea61e3c217520f1c90b82878de85c103c6c42dfe1e34a16fe0f1990b7c878c685be03c5d42d6e1e2d216b60f15d0b58878a885ac03c4e42c8a1e25a16440f1090b1a4787e858c23c3642bcd1e19a15e28f0910a7e87842853e23c1b40416
    else
      if x < 6 then
        if x < 5 then
          0x1eeea2e1e0f769170e87bae8b8603dce45bda1ee5a2deb8f72116f4c7b8a8b7a03dbf45b521ede22da80f6d916d187b668b6883dad456421ed522b200f69d158d87b488ac683d9b455d61ecc22aea0f649155547b1e8aa9a3d86451951ec1a28c88f601146347afa8a3183d77433c21eba219e00f5b90cba87ad6865d03d65432e11eb12196c8f57d0cb607ab28654a3d564329d1ea82192e8f5350c9507a8e8642a3d444320c1e99218c28f4bd0c5f47a52862f23d26431711e88a185b0f4390c2d07a16861543d08430a81e82a184f0f4090c27079f2860dc3cf64306c
        else
          0x1f5c230930fad5184707d648c2343eaf461101f54a30870fa99184107d468c2043ea0460f81f4d2307b0fa5d183b07d288c1d43e91460e01f45a30378fa21181b87d0a8c0d63e7f460621f3e2302f8f9d9181687ce68c0a03e6d45fee1f3522ff20f98517f887cbc8bfbe3e5b45fdb1f2c22fec0f94917f587c9e8bf983e4945fca1f2322fe00f90117b387c7a8bd883e3745ec21f1a22f5c0f8b917aa87c568bd403e1345dc61f0822ede0f835176e87c148bb603e0145d5a1eff22eab8f7ed1754c7bf08baa03df245cd51ef7a2e668f7a5173187bcc8b9883de045c46
      else
        if x < 7 then
          0x1fd2a433e0fe7d219d87f3890cd83f964866a1fc9a43300fe35219147f1490c7a3f784860a1fbaa43000fdbd209a87ed8904d03f6647bd11fb1a3de48fd811ef147eba8f77a3f5747b921faa23dc80fd451ee087e908f15c3f45478ab1fa123c538fcfd1e2907e6c8f1143f33478801f96a3bd90fca91dea07e4e8ef4a3f244779d1f8f23b248fc6d1d9047e2a8eb563f12475a71f8623acf8fc251d66c7e0c8eb243f03475901f7d23ac50fbdd1d61c7de88eb063ef1475801f7423a090fb951d0407da68e80c3ed0474041f65239b68fb1d1cd947d828e6923ebe47341
        else
          0x203ea87c2901e943df480e2a1ef4406e50f702034286cb901954364c80be94d96405c4a6c7202ca535f1015929af080a094b58404d4a5a12025252cc9011129650808294b12403e4a581201c24f0a900d527834805e93c12402c49e01201324eb51008d275a0804093abc401d49d5c200a24eaa9004527548801c93aa0400b49d4c200124ea48fffd275187ff893a883ff949d401ff9a4d968ffc126c907fda936443fea49b181ff224d590ff8526ac07fb6934a43fd849a501fe624c698ff252633c7f8690f123fc0487811fdd243760fed121a887f6290d403fa84867e
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x20b9a919c905b548cd482d4a465a4158522ed20aaa91729053d48b848298a45b2413d52266209d29132104d1489148262a447a4128521d92092a90e89047d486d08232a43544116521a0208828f6c9043547b44820ea358a410451abd207f28d5b103ed46ad081dea339240ec519c62074a8ce2103994670481c0a328440dd51940206ba8c9b10351464d0819ca308c40cb518442062a8a9790309454ac817ea2a4440bc515202059a89a2902c144d08815aa268040aa5133d2050a893b90279449cc8136a24d44098512682049289251023d44900810ca22b4408351150
        else
          0x212d29a5b9095d4d2bc84a8a6956424e52fff2125a97fd909214bfcc848aa5fde423f52fe7211e297f1908e54bf6c846ca5fae423352fce2118297e6108a94b968844ea5cb0422452e4e2110a97261086d4b6688430a5b30421552d8f2109296c5908314b6148412a5afa420352cc2210029660107e94a71483eea537a41f1529a120f7294cc907894906483bea482241d95240d20eb292021074149004839aa47f241c7523f520e2291f6906f948fa48376a47c241a6523c520d1a91de9067548e848334a473241945239520c8a91c6905fd48d3482f8a468a417652341
      else
        if x < 11 then
          0x21b42db8410d896dbf886beb6df843475b5df21a22daed90cf96d71c8676b6b864308599b62182accd610bfd663a485f8b31c242f6598362179acc1610bb564ba885d4b25c042e4592332170ac91790b6d639cc85b0b1cde42d254c8a2167aa64390b0d4f6348580a7b0842b753d2d215a29e9290ab94de308556a6f0442a8537782152a9bbb10a894ddb08538a6e7042995372e214b29b9210a4d4dc888520a6e30428a536e42143a9b6d10a114db408502a6d9c427e536c4213aa9b49109c94da4084dea6d10426c536862134a9b3e109994d9e884c6a6ce0425d534bb
        else
          0x2224af75c1110d7bab88880bdd58443a5ee8a221baf74411095783f88844bc1f8441c5df5b220caefab9104d77b988820bbdb8440a5de012203aeefc90fe1708a487eab844243ef5b99221f62dcc810fa56e61887ccb730843e05b8c621eeadc6210f696e2e887aeb717043d45b8af21e8adc5590f2d6e1688790b70b043c25b85121dfadc2490ee56e108876cb708043b05b83621d6adc1a10e856e084873cb703c439b5b81d21cc2dc0e10e556e0648724b7030438c5b81521c4adc0690e196e03086fab7012437a5b80621bbadc0210dd16e00486e2b7000436b5b70a
    else
      if x < 14 then
        if x < 13 then
          0x2293b107f11491883d08a3cc41e4451b620e82281aff7f114017fbf089f4bfb7c44f75fdb42278afed3113b97f67089b8bfb3444d95fd97226b2fec99134d7f640899abfa5a44ca5fd2522622fd40913057e9e48976bf4ea44b85fa6d225aafd35112c97e9808952bf4ba44a65fa5a2251afd2c112817e9548934bf4a244975fa49224a2fd23112457e8f08916bf32244885f9892242afcc2912097e5f488f8bf2aa44795f94c223b2fca4911cd7e50488dabf0bc446a5f8562233afc2a111857cbd488bcbe5da445b5f2e9222c2f970911557cb7488a4be5aa444c5eeba
        else
          0x22f8358fd117b5ac7c08bcec78b845e463c5122f0b1e249176d8f0808bb0c782a45d563c0d22e931e049173d8f0048b92c77c845c663bd922e1b1de8916e98e6f08b6ec737645b4639b722d8b1cd8916b98e6b88b56c735845a8639a922d1319c51167d8ce208b32c66fc45966337c22c8319ad116358cd608b14c669c45876334c22bf3199c915ed8ccd88af0c666845756333122b7b1947115b18ca308ad2c650645666327f22b1b193b115818c9d08ab4c5ff4455762ff822a8b17f7115398bfb08a90c5fc4454562fe0229fb17eb114f18bf508a60c4904452d62478
      else
        if x < 15 then
          0x2377b6c3c11ba5b61d88dccdb0d846dd6d86a236d36c3491b5db61a08da8db0c046ce6d8222365b6c0c11b15b60288d84db00046b96d7ee235b36bf611ac1b5f288d5adaf9046a76d7be235236bde11a79b5d788d36daeb846956d749234936ba091995b5c588cc4dae2846596d6e9232b36b731194db5b908ca0dadc2464a6d6572323b6b2991911b59188c7cda73e463b6d39b231c369c9118d5b4e408c5ed9e14462c6cf002313364111188db20808c3ad902c461a6c814230a363ab11845b1d508c10d8d4a46056c6a2230136350117fdb1a748bf2d7dd445f66bee0
        else
          0x23f7382e611fa1c17288fcae0b8047df7058223ee382bc11f59c14e88fa6e0a6047c47049d23e0b824a91eedc12448f70e091247a07048523ceb823e91e5dc11e48f28e08e247857046d23c13823291dcdc11548ee0e089a476a7044923b3b822091d85c0db88ebce06d8475b7036223ac381b011d49c0a288e9ee051047497026923a33813091d01c08d88e7ae0468473a7022a239bb811411cc5c06a48e5ce034247256d9c3239136cdf91c7db66d88e38db36847166d9632389b6caf91c41b65588e1adb2a847076d8b2238236c5411bf9b62688df6db12046f26d882

private def refPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x2470b9a7012379cd35c91b6e69a648d27344a2467b9a2012325ccd5c918ce66a648c37334a2460399a4122ddcc9189168e647848ae7308a2455b984012295c40d89144e205c489f7102c244cb875312259c3a709126e1d32489070e912445387231221dc38f09108e1c72488170e31243db8512121d5c27fc90e4e13f6486c7099f2434b84cd92109c1cc8907ee0e504836706f62419b8379920c1c1bbc905ae0dd84827706e724123837192079c1a7c9036e0d364812706572407b832992025c1938900ce0c8848037064124003831c91fe9c18488feee0c1047f1705d6
        else
          0x24e5bd69212709eae48937ef572049b97ab8624db3d5c2126b5da2389354ed10849a4767be24d0bb3de1266dd74f89330eba78498675c0a24c1bae0412601d700092eeeb76c497475bb424b8badd6125add6e9492caeb3dc4962759e424ae3abf412559cf34892a6e7990495073cc624a6b9e5e12529cf2e8928ee7960493e73c93249db9e47924d5cf1989264e78b8492f73c5a249639e2812499cf0cc9246e785e491a73b9a248bb9dc812451cee389222e7708490b73b13248439d8792409ce92891fee748048f6738432479b9c1f923b5cd45491d4e6a1a48e4734e2
      else
        if x < 19 then
          0x2563c031412b0601714957d00b7a4ab5805b92559402db12abe016d0955900b624aa3804f925504027b12a76013d09535009e24a94804d22548c026812a3a0131c9517009864a7f8007a253e40038129d9ffc4894e6ffe104a6d7fed625353ff6612985ffb2494bcffd904a5b7fec0252abff1c1290dff6749480ffb2a4a3a7fd91251bbfec49287dfb0b89438fd8484a167eb322509bf59412841fac94941afd63a4a077ea8625023f542127f9fa7a893f6fd3d049f57e9c624f93f4e2127b1f964893d2fcb1049e67e58524f1bf2be9275deb7a893a8f5bd049ce7ad2e
        else
          0x25ce449be12e5a23c98972711e484b9088f1b25c6c478b92e1223614970311b044b7e88d8025bdc46be92dca2324896df119204b6988a9a25b34454c12d822229496bb1113a4b5a8889925abc444892d4607878966d037e44b3381be82596c0db712caa06d90964901ab84b2180d51258f406a492c6203518962b01a784b1280d392587c069892c32034b8961301a484b0380cd725804066992bf60332895f5019904af780cbe257a4065e12bba0314c95d70189e4ae880c462572c062212b7e01a6c95b900d2e4ad98068e256b4034612b42018f4959b00c684aca80632
    else
      if x < 22 then
        if x < 21 then
          0x26464eba79321a6d22899073690e4c7a9b2ca263bcd961131d26cb0098e33656c4c6e9b2b42632cd8249318a6c11898bf360884c5c9b041262ccd81e9315a6c0e898a7360704c509b0352623ccefb13112677b0988333bd44c3e99de0261348a411308e45200983b1d38a4c1a8e9bd260a4601e93046300d0981d180644c0b8c02825fcc5e4392fda2f20c97e1176e84bea8bacb25f3c5d6392f862756497b7139504bd58992625e944c8e12f3225778979312ba84bc08950625dec4a8192eea253fc976f129f84bae8943925d5c4a1b12ea2250d0974b128624b9f89386
        else
          0x26d35735b1368eb9ab89b415cd584d9aae61526cbd730693652b98249b235cc024d79acc5626bb5662a135c2af8c89adb57c504d67abde726b255ef19357aae9e89ab7574f04d4fab5e326a655aef93526ad7489a8755cc44d40aae60269ed572b934eaab94c9a69556e44d31aab682692d54759342aa99549a0f54c9a4d01a9101267f5487c933e2a3b9899eb51db84cefa792e267653c96133769e21c99b54f1064ccea5ad12665d2d649330a82418997f411f84cbca08f9265cd0478932ce7676899613b3b04caa9d9c22653cece01328676678993d3b3384c8f9d753
      else
        if x < 23 then
          0x274cdae3293a5ad71749d1b6b8824e8ab5c39273f5addf139eed6ed09cf16b7644e75b5ba82737dad0b139b2d684c9ccd6b3fc4e63b59fb271fdac5d138f2d62e09c6d6b0424e33b58192716dabb1138aad5d609c496a2324e21b5111270dda83193862d417c9c2569b8c4e0fb4dbc2704da6639381ad330c9c07699764e00b4cb726fd5a009137ded00409be366db44deeb36d026f45907713796c839c9bc5641c64ddcb1af426ecd8d749375ac6b849ba162eac4dcdb175426e3d8b9313712c5c909b7d62d8c4dbbb16c426dad8aa9936cac553c9b5f62a8c4dacb1544
        else
          0x27b5dc7f413d96e3dec9ec571eee4f5fb8f6f27ae5c7b593d5ae3c6c9ea771e2e4f50b8f0f27a6dc78593d1ee3c0c9e8971dfe4f41b8ef7279f5c77993ce2e28e89e6b714704f32b8a2e2797dc51613ca6e27149e4d7137a4f14b7ee52788dbf6e13c3adfb649e176fda24f05b7ddd27815beea13bf2df6549df36fb184eedb7b2227755bd9013b9edec589dc96f6284edeb7b0a276ddbd8413b62debf89dab6f5f84ecfb7af227665bd7813b26deb989d8d6f5c84ebab7045275bdb81e93ad2dc0e09d5d6c3744eabb61b827545b0d713a96d86b09d456c3444e9fb61a0
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x281d5fd77140defeb90a0637f5ac502ebfacc280fdfc6d14072fe360a0337f19c5016bf8cc2806dfc491402afe240a0037f10c4ffebf88427fc5fc1a93fd6fe0b49fdf7f04c4fecbf82427f35fbcb93f8efde4c9fc17ef144fddbf78827ed5fbbf13f5efddf09fa37ec9c4fcbbb44927e45da2093f0aecf989f7f767c84fbcbb3da27dcdd9ec13eceecb249f61765824faabae3e27d3dd71a13e92eb8c89f4375c504f9ebae2627cddd70e13e56e43f09f25721e44f8fb90e827c4dc84313e1ae41f09f07720f04f7db900e27bd5c80213ddee40009ee371fec4f6eb8fec
        else
          0x2887e8b981442745978a20da2cb85100d1655287ee8b26943eb45928a1efa2c8050f1d15dd287768aea943a345378a1cba29b850dfd11b2286e688d41435b437c8a1a7a1bd050cdcebb22865675d59431f3ae9ca1839d68450beceb38285de759b142e33acb0a16597ba450afcbdd0285665ee3942a72f70ca14d97b7450a3cbdb8284d62c679425f1632ca12386a64508ec35282845e1a93142230d470a105869d4507fc34e0283b61a45141cf0d200a0db84e8a506ac273d28326138f1418709c70a0b7848845058c24402829612109413f09064a087844065040c21ff
      else
        if x < 27 then
          0x28f0f7ad09477bbd664a3b1dd17451d5ee8b828e374d411470fa69e0a37bcab1a51bae558428d8f29e8146bb94f18a357ca77851a8e53ba28d2f29d81467f9445ca339ca2265199e510b28cb72883946438fbc8a31bc7de0518ae3ee628c3f1f72146078f898a2fdc7c485178e37be28baf1bda145cb8dec8a2dfc6f505169d8cbe28b36c65a1458f632c8a2c1b19505154d722a28a8eb9101452f47ce8a291a3e705145d1f2e28a168f96144f347bc8a273a3de05136d1ee62899e8f72144b7478a4a255a3c425124d1a7e2890e8d3e1446f45d68a231a2eb05112d173a
        else
          0x296000c2a14ae8021a4a56e010c252b10057e2957002be14aa00021ca54a00106529effd12294dffe8414a57fe058a525ff028528cff23e2944ff91a14a0ff9620a501fcafa527dfe575293bff2b8149d3f9594a4e3fcaba526efe5592935ff2a894997f8e38a4c5fc718525cfd2da292cfe9699495bf4b3ca4a1fa234524dfd1102923fd1bf14913e8dd0a483f46e4523efa368291c7d183148d7e8bf0a465f45f4522ffa2f02914fa6271489bd3110a42fe0a7a5214f053529047829114817c1480a3ffe098a51fcf04bd28fb780fa947cfc07b4a3dbdec6451eaef628
    else
      if x < 30 then
        if x < 29 then
          0x29d08681914e78340c0a7361a05053920d00e29c78680614e3034010a7121a00253860cff929c00678d94df433c5ca6f419e1453710c8ba29b70645c14dac322d8a6d01915c53650c8ac29af8632694d7031914a6b218c8253560c63929a80609f14d34304d0a68e181ce53440c0e3299d8602b94ce03014ca6280da7c531106d3429870369914c2c1b4a0a6100da4c530506d1c297f8352394bf01a90ca5ec0927452f30493829780249714bb4124b0a5d40924452e704920297081b0194b780d7fca5b606bec52d8035f4296780d3a14b30069a4a592034c252c301856
        else
          0x2a3e0f5d4951e47ae98a8ec3d73854701e61e2a368f30a151a879844a8ce3cc1254641e6062a308f2fe1516c6fa58a8b037d2854521be152a278df069510c6ea08a880375005437140ee2a1a0a072150944bf08a84425f80541c12f332a0c89797950404ae64a81a25722540710aba2a020855c1500442ab8a7fc2155853f80f10c29fa8788114fc83c3e0a7d81d9a653e90eccf29f18759f14f803acd0a7ba1d66453da0eb2829ea074f594f443a79ca7961d3be53c80e9db29e10743594efc3a19ca7721c77453b60e3b829d9871d714ec038eb0a74e1a07c53a40d034
      else
        if x < 31 then
          0x2ab49d19d15598e8ce0aac67465c55603a32c2aad1d0489555ce8224aaa27161a554e38b042aa29c29e15508e14c8aa7e70a50553c385262a9c9c28e154ccb9ee8aa605cf7055272e6cd2a921736495484b9b14aa3c5cd8855182de522a8a96f241543cb6988aa185b4b055092da562a8316d2615400b5ab8a9fa5ad4854f72d2ee2a7a16972153b8ad828a9d656c1054e82b5ff2a7295afd95358965d8a9a64b2e854cd259522a6512ca81531c9651ca9884b28654be256f22a5d92b74152bc95928a9584ac8054a02521d2a4e9290a952147aef8a9043d768547f1ebb1
        else
          0x2b2cb399d159599cce0aca0ce59e564d672cb2b23b35df159119aed0ac7ccc85c563b6642c2b1933205958bd9901cac52cc1b65626660d72b1032e5915875972a0ac2ecb85a561465c252b05b29dd9582194edcac04be98455ff5f4c02afe2fa5b957e57d2ccabdabcc6455ea5e6282aef2ce5f1576d672d0abaab35b655d259ad72ae62cd679572566b2cab86b097455c0584b82add2c257156dd612b0ab62b094a55ae5849d2acfac2109567161064ab2c9b88455934dc402ac6a3c1d156291e0e0ab088ee9a5581477452abda3ae6955e11d714aae48e17c556f470b4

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

def db : Database := MinorProducts.database 62480 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1536).map item

theorem count : rows.length = 1536 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 2,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4915,[(62560,false),(60504,true)]) ∧
    item 1 = (4916,[(62563,false)]) ∧
    item 24 = (4950,[(64167,true),(62116,false),(62076,false)]) ∧
    item 32 = (4963,[(65285,false),(62062,true)]) ∧
    item 747 = (6093,[(153280,false),(2,true)]) ∧
    item 1535 = (7368,[(490430,false),(61531,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62480 by omega),
    MinorLinks.extend,MinorDictionary626.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62480 := by
    by_contra! h
    rw [MinorDictionary626.outside _ (Or.inr (show 62478 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts626

-- cert29 section ProductTrace626
-- Generated by generate.py from 626 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts626

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4915. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace626
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts626 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x18a00560154627015005301480511898050013c04e0134625013004b189004a0124048011c62301180451888044010c6210108041188061f010003f00f803d00f003b187803a00e461d00e0037187003600d461b00d0033186803200c461900c002f186002e00b461700b002b185861500a8029185061300a002700986120094024184402300886100084020183c01f007860e183401d183001c006c60b0068019006060a005c0160054014182401300480110040608003c00e181c00d003000b002860600240081814604001c006180c0050010602000c00218046000004000
        else
          0x2a80a9195065302a00a702980a519480a4028c65102880a1028009f027809d194009c026c09a026464f0260097193864d0258095193064b02500931928649192064702480911918090023c08e0234645023008b191008a0224643022008719080860214641021064018fc083020863e020408018f463c01fc07e01f407c01ec63b01e807918e863901e007701d807518e063701d007318d807201c463518d063301c006f01b806d18c806c01ac63101a806918c0068019c62f019806518b862d019006318b0062018462b018005f017805d017005b18a805a01646290160057
      else
        if x < 3 then
          0x1a080fc03ec0fa03e46811a000f803dc0f603d467f03d00f319f80f203c467d03c00ef03b80ed19f067b03b00eb03a80e919e80e8039c67903980e519e00e4038c0e2038467719d80e0037c67503780dd19d067303700db03680d919c80d8035c67103580d519c00d4034c0d219bc0d1034066e033c0ce19b40cd033066c19ac66a19a4668032c0ca199c0c903206661994664198c66219840c703180c503100c30308660197c0c103000bf02f865e19740bd02f00bb02e865c02e40b802dc0b6196c65a19640b502d00b302c80b1196065702c00af02b80ad195865502b00ab
        else
          0x53014b1ac814a05246b11ac06af1ab86ad05201471ab014605146ab051014305081411aa814004fc13e1aa46a804f413c04ec13a1a9c6a604e41381a9413704d813504d06a404cc1321a8c13104c06a204bc12e04b412c1a846a004ac12a04a41281a7c69e049c1261a7469c1a6c69a1a641250490698048c1221a5c1210480696047c11e047411c1a5411b04681190460694045c11604541141a4c11304481111a48110043c691043810d1a4010c042c68f1a3810a0424108041c68d04181051a30104040c68b04081011a2810003fc68903f80fd1a206871a186851a10683
    else
      if x < 6 then
        if x < 5 then
          0x6806de067c19e1b7419d06706dc066c19a1b6c6da1b64199066019706586d806541941b5c19306486d606441901b5418f063818d06306d41b4c18b062818906206d21b44187061818506106d0060c1821b3c6ce06041801b3417f05f86cc1b2c17d05f06ca05ec17a1b2417905e017705d86c805d417405cc6c705c817105c06c605bc16e1b1416d05b06c405ac16a05a41681b0c6c2059c16605941641b046c0058c16205841601afc15f057815d05706be056c15a1af415905606bc1aec6ba055c1561ae415505506b8054c6b705481511ad86b5054014f1ad014e05346b3
        else
          0x7bc1ee07b470f07b01eb07a81e907a070e1c341e707981e507901e307881e11c301e0077c1de077470b07701db07681d91c281d8075c1d607541d4074c70907481d107401cf1c201ce07341cc072c70707281c91c181c8071c70507181c51c101c4070c7031c0870107081c11c001c006fc6ff06f81bd1bf81bc06ec6fd06e81b91bf06fb1be86f91be06f706e01b71bd81b606d46f506d01b31bd06f31bc86f11bc01b206c46ef06c01af1bb81ae06b46ed1bb06eb1ba86e906b01ab1ba01aa06a46e71b986e51b901a8069c6e306981a51b886e106901a31b801a21b7c1a1
      else
        if x < 7 then
          0x1d2023608d474708d02331d187451d1074308c82311d0823008bc22e08b474108b022b08a822908a02271d00226089473f08902231cf8222088473d088021f1cf073b1ce821e087421c086c21a0864739086021708587381cdc215085021308482111cd8210083c735083820d1cd07331cc87311cc072f1cb820c082c72d08282091cb072b1ca87291ca07271c987251c907231c887211c8071f1c7871d08202071c70206081471b08102031c68202080471908001ff1c601fe07f471707f01fb1c587151c501fa07e47131c481f807dc71107d81f507d01f307c871007c41f0
        else
          0xa207760a1c2860a142841dd47740a0c2820a042801dcc27f09f827d09f027b09e877209e42781dc427709d877009d42741dbc27309c876e1db476c09c42701dac26f09b876a09b426c1da47681d9c7661d947641d8c26b09a876209a42681d8426709987601d7c75e1d7475c0994264098c2621d6c261098075a097c25e1d6425d097025b09687581d5c259096025709587560954254094c2521d54251094024f0938754093424c092c24a1d4c24909202471d482460914244090c2420904751090023f1d4023e08f474f08f023b1d3874d1d3074b1d2823a08e474908e0237
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb602d70b582d51e982d40b4c7a50b482d11e907a30b402cf1e882ce0b347a11e802cc0b2c2ca0b2479f0b202c71e782c60b1479d1e702c40b0c79b0b082c11e682c00afc7990af82bd1e602bc0aec7971e587951e507931e487911e4078f1e3878d1e3078b1e282ba0ae47891e202b80adc2b60ad47870ad02b30ac87860ac42b00abc2ae1e142ad0ab07840aac2aa1e0c2a90aa07820a9c2a61e047800a942a40a8c2a21dfc2a10a8077e0a7c29e1df429d0a7029b1df029a0a642980a5c2961dec2950a502931de87790a482910a4028f0a3828d0a307780a2c28a1ddc289
        else
          0xc7831d0c707e00c6c31a0c643181f7c3171f783160c547dd0c503131f707db1f687d91f607d71f587d51f507d31f487d10c483111f407cf0c4030f0c3830d1f3830c0c2c7cd0c283091f307cb0c203071f283060c143040c0c7c90c083011f203000bfc7c70bf82fd1f182fc0bec7c50be82f91f107c31f087c10be02f71f002f60bd47bf1ef87bd1ef07bb1ee87b90bd02f31ee02f20bc47b71ed87b51ed02f00bbc7b31ec87b11ec02ee0bb47af0bb02eb1eb82ea0ba42e80b9c7ad0b982e51eb02e40b8c7ab0b882e10b802df1ea82de0b747a91ea02dc0b6c2da0b647a7
      else
        if x < 11 then
          0xdc036f0db836d203836c0dac80d0da836920303680d9c80b0d983650d90363202880920203620d848070d8035f20188050d7835d201035c0d6c803200835a0d648010d6035720003560d547ff1ff87fd1ff07fb0d503530d487fa1fe43510d4034f1fe034e1fdc34d0d307f60d2c7f50d283490d203470d183451fd07f30d103431fc83420d043400cfc7f10cf833d1fc07ef0cf033b0ce83391fb83380cdc7ed0cd83351fb07eb0cd03331fa83320cc47e90cc032f0cb832d1fa07e70cb032b1f9832a0ca43280c9c7e51f903260c947e30c903231f883220c843201f8431f
        else
          0xef83bd0ef03bb210083f0ee83b90ee03b720f883d0ed83b520f03b40ecc83b0ec83b10ec03af20e83ae20e483820dc83620d483420cc8320eb43ac20c43ab0ea88300ea43a80e9c82f0e983a50e903a30e883a120b83a00e7c39e0e7439c0e6c82d0e683990e6039720b03960e543940e4c82b0e483910e4038f20a838e0e3482920a038c0e2c38a0e2482720983880e1c3860e148250e103830e08381209082320883800dfc8210df837d208037c0dec81f207837a0de43782074377207081b206881920603760dd48170dd037320588152050813204881120403720dc480f
    else
      if x < 14 then
        if x < 13 then
          0x21e087721d8875101840521d0404100c873100840121c84000ffc87121c086f21b83fe0ff486d21b086b0ff03fb21a88690fe83f90fe03f721a03f60fd48670fd03f321983f20fc4865219086321883f00fbc8610fb83ed218085f0fb03eb0fa83e90fa085e21743e70f983e50f903e30f883e10f8085c216c3df0f783dd0f7085a2164858215c85621548540f6c3da214c3d90f608520f5c3d60f543d42144850213c84e21343d30f4884c0f4484b0f403cf21283ce21243cd21203cc0f2c8470f283c921188450f203c70f183c521108430f103c30f083c121083c00efc841
        else
          0x11388b022bc44d11308ae22b48ac112c44a112444822ac44711188aa111444422a48a8229c8a622948a4228c8a222848a0227c443110889e1104440227443f10f889c10f443c226c43b10e889a10e4438226443710d843510d089810cc432225c43110c089610bc42e10b489510b042b10a889410a4428224c42710988921094424224442310884211080890107c41e107488f107041b1068419223888d223088b22288892220418105c88710584152218414104c885104841122108832208410103c40e220440d103040b1028880102440821fc87e21f440721f087b21e8879
      else
        if x < 15 then
          0x12a08d623544a712988d4234c4a512908d2128c4a223444a112808d0127c49e127449c126c49a233c4992338498125c8cd12584951250493233049212448cb124048f123848d123048b232848a1224488232448712184852320484120c482231c481120047f231847e11f447c11ec8c511e847911e0477231047611d447411cc8c311c847111c046f230846e11b48c123008bf22f88bd11b046b11a846922f0468119c8bb119846522e88b922e0464118c46211848b7118045f117845d22d845c116c45a11648b522d08b3116045711588b21154454114c452114445022c444f
        else
          0x13fc8ff13f84fd13f04fb23f84fa13e48fd13e04f713d84f523f04f413cc4f213c48fb23e88f913c04ef23e04ee13b44ec13ac8f713a84e913a04e723d84e613948f513904e323d04e213848f313804df23c84de13748f113704db13684d923c04d8135c8ef13584d523b84d4134c8ed13484d123b04d0133c4ce23ac4cd13304cb13288ea13244c8131c4c613144c423a48e8130c4c2239c4c113004bf12f88e612f44bc23948e412ec4ba238c4b912e08e212dc4b623844b512d08e012cc4b2237c8de23744b112c08dc12bc4ae236c4ad12b08da23648d8235c4ab12a84a9

private def selectorPage1 (x : Nat) : Nat :=
  if x < 18 then
    if x < 17 then
      0x24a4555155055315485511540928153c54e249c54d153054b15285491520926151c54615145442494924150c5421504923150053f248853e14f492114f053b248053a14e491f14e0537247853614d491d14d0533247053214c4530246c52f14b852d14b052b246852a14a491914a052714989181494524245c52314885211480916147c51e147451c245451b1468914244c91224445191460910243c90e145c5162434515145090c144c512242c511144090a242450f1438908143450c241c9062414904142c50a240c509142090224045071418505141050324005021404500
    else
      0x257095b2568959256095716885a1168059f167859d255859c166c59a1664598165c95516585952550594164c95325489511648591254094f164058f253894d253094b163858d252858c162c949252058a1624947162058716185852518584160c5822514581160094415fc57e15f457c250c57b15e894215e4578250457715d894015d457415cc57224fc93e15c457015bc56e15b493d24f056c15ac56a15a456824ec567159856524e8939159056315885611580938157c55e157455c24dc55b1568936156455824d4934155c55624cc93224c493024bc92e24b492c24ac92a
  else
    if x < 19 then
      0x17c45f0263498c17bc5ee262c5ed17b05eb17a898a262498817a45e8261c98626145e7179898417945e4260c5e3178898217845e026045df177898017745dc25fc97e25f497c176c5da25ec5d9176097a175c5d625e45d51750978174c5d225dc5d11740976173c5ce17345cc25d45cb172897417245c825cc972171c5c617145c4170c97117085c125c096f17005bf16f85bd25b85bc16ec96d16e85b916e05b725b05b616d496b16d05b325a85b216c45b016bc96925a096725985ae16b496516b05ab16a85a925905a8169c963258896116985a5258095f25785a4168c95d
    else
      0x99617fc5fe26545fd17f099417ec5fa264c5f917e099226445f717d899017d45f4263c5f317c898e

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 5 then
    if x < 2 then
      if x < 1 then
        0x5e18172605b1816660589015e40569015460539814860509813e404e90136404ba012860491012040471011840451011220440810e2042901055040500fd403e500f6303d080f2203bcc0eb403a480e36037d00dc3036100d62034cc0d03033880cc2031980c3302fd00bb402e0c0b6202c900af3029e00a34027d009b40255809050231008750210c080401f1007a201cdc06f401b0c06840191006130175005940155005320140c04d3012c80474010d0040300f1003a200e08034400c1002a6009180204006980164005080104003100084001100004
      else
        0xb7d82db40b5d02d520b4c82cf40b2d02c830b1102c040af102b840ad102b040ab882ac20aa882a820a9102a040a6d429740a4d028f40a2d028740a05827d409e50273609bd026b4099d026340984825f20974825940955025140935024760905823b608dd0233408bd022b4089d02234087d021b4085d02134083d020d2082c82092081c82052080c81fd607e501f5407c501ed4079d81e34077d01db4075d01d16073501c94071501c1406f8c1ba406d901b2406b901aa4069901a42068881a020678819a40659019420648819020638818c20612017e6
    else
      if x < 3 then
        0x114c8451211350449411150441410f50439410d50433210c4842d410ac842741085841b61055840e71021840350ff943f770fc583eb60f9d03e340f7d03db40f6483d720f4d03cf40f2d03c740f0d03c120efc83bd20eec83b920ed503b140eb503ab20ea483a720e9483a140e75039940e5c839520e4c839120e35038940e1c838520e05037d40de5037540dc5036e30da9036640d89035e40d69035640d49034e40d29034640d01833c40ce1033260cb1832840c91032040c71031840c51031040c2d430740c0d02ff40bed02f560bc502ed40ba502e54
      else
        if x < 4 then
          0x1681059d3166505936163d058a516190582415f90578615d10570415a2056441581055c415610556215508550415310548415188544215088540214f8853c214e10534414c1052e214b0852a21499052241479051a4145185104143105066140184fa613d904ef713ad04e74138d04e12137c84dd2136504d54134504cd4132504c72131484c321300c4ba612ca04ae412a904a641289049e4126cc4974124d048f4122d04874120d0481211fc847d211ec8479211dc8473411bd046d211ac84692119c84652118c84612117c845d2116c84592115c84552
        else
          0x1b70c6d841b5106d221b4086ce21b3086ca21b2086c621b1086c221b0086be21ae906b641ac906ae41aa906a641a89069c61a61069441a41068c41a21068621a108682219f9067a419e08676219d08672219c0866e219a9066641990866221980865c419688658219588652419390648619110640418e98636418d0862e618a1862441881061c41861061441841060d3182506054180505fd417e505f5417c505ed417ac85e92179c85e52178c85e12177c85dd2176c85d92175c85d52174c85cf4172d05c74170945bc616e105b4416c105ac416a105a44
  else
    if x < 7 then
      if x < 6 then
        0x21190842420f9083a420d18831320bc882d220ac88292209c88252208c881f4206d081742041c8097201147ff51fe587f541fc507ed41fa507e541f7d87dd21f6c87d741f4d07cf41f2d07c831f14c7c321f0487bf21ef487b941ed507b321ec487af21eb487ab21ea487a541e7d879b41e5d079341e35878b21e1d078341dfd077b41ddd077341dc4876d41da5076541d8c876121d7c875b41d60c75441d44c74e31d29074731cfe073b41cdd073161cb5072761c85871d41c65071541c45070d41c1d870341bfd06f961bd506f141bb506e941b9146df5
      else
        0x2629098642609097e425e90976425c1896c425a1096442581095d32568c95732549494e42525494722514894322504893f224f48939424d50931424b5092b224a489254247d891b42464891722450c91222440890e22430890a2242089062240908fe423e908f6423d088f2223c088ec423a888e82239108e22237548d94235508d14233c88cd2232c88c74230d08c1222ed88b6522c548ab6229588a322284889f22274889b2225d08934223d08896221c88852220c8881221f5087a321d90873321c0c86c421a1086442181085c42161085442139884a4
    else
      if x < 8 then
        0x2bf98afa42bd18aee62bb08aea22b990ae062b698ad642b490ace42b290ac642b018abc42ae10ab442ac10aac42a9d4aa072a788a9a42a518a9042a388a8a42a190a82429f90a7a429e08a76229c90a6e429a90a68229988a64229798a5a429590a52429390a4a429190a3e828ecca37428c58a2d428960a21428750a19428550a105282d4a065280189fc427e889f8227d889f4227b989ea4279909e42278889dc6275989d06273889cc2272109c0826f109b8426d109b2226c089aa6269909a242680899e22670899a22660899622650899222640898e2
      else
        if x < 9 then
          0x31788c5a431608c56231508c52231408c4e2311a0c3e830e90c36430d08c32230b90c2c230a10c26230908c20430710c18430510c10430298c064300ccbfd62fe50bf542fc50beb62f994be242f754bd942f550bd052f310bc752f0d0bbf42eed0bb742ed48bb322ec48baf22eb48bab22ea48ba722e948ba322e6e0b9742e41cb8a62e208b8442e04cb7d42de50b7542dc50b6d42da50b6542d7d8b5c32d610b5532d414b4b52d1d0b4522d0c8b4122cf50b3b22ce48b3542cc50b2d42ca50b2722c8d0b1f42c748b1b22c648b1542c450b0f22c258b045
        else
          0xd26434890d1e434690d16434490d0e434290d06434090cfe433e18cf6233d08cf0433b88cec233a10ce4433810cdc433610cd4433488cd0233388cca433190cc2432f90cba432d90cb0632b10ca8432988ca0632710c9843254cc914322d8c874320d0c7e531f08c7a231e08c74431b98c6a431a08c66231890c602

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1003288018c3b5481daa510031076a643fc7a1fe3b0ed3907f8d43fc661d8b10ed4707f8343fc161da940ed4587f7bc3fbd21da720ec568769e83cb161f5be0f2c587d5dc3eae21e56e0f2c587d5543eaa61f54e0fa1787d0a43b2c21f4270fa108767a83b3a61f3950f9c987ce343e7161d8dc0ecd087c1743e0b61d9520eca387b9543dca61ee4d0f7258763983b27e1edfd0f6fd8763083b1621d8f20f28b87a7f43d3f61e4f80ec7387a71c3d3821d8ca0ec6e87a6b43d3561d8aa0f46387a3043b15a1d8c40ec6187a31c3d1821d8aa
        else
          0xee950799ac445ce222e10f26e07743c442da2216b110b288858c3b80c2215d110ad888554442a61db2a0ee50887cfc43e721dd0410c0e88606c4302a218130ee44086034430161dabe0f3188849f4424f61e4dc0ee0388453c422921dbcc0ed39876f3041f4a20fa3107ce883e6c41f2a20f930ed9c076ec441eea20f730eca3083a5441d261dacc0edd5883354419a61dabc0edd48831fc418f21dab610397881ca43b6941db5b10387881c243b5c41e5fb102ef8817643c9b82030d101858769ec3b6141dae30ed390801fc400f21daca
      else
        if x < 3 then
          0xf1250787b44fcaa27e530ed9a0783743c3681e1351397389cb844e5be272d9139750785d44e55a272ab0eef607857c3b5b2272a20f0af89ca9c4e5421dad60ed668785504dd7e26eb90f0a909badc4dd621e1460ed4a8784783b5261e1200f3be89afbc4d7d226be7135f08799e84d73a26b9b0f08f0782ac4cdea266f30ed34077ad44883a2441b0eca208cf54467a61ddd00ec588776903cd2623135118998799e845d3a22e9b0eeb007760445c3e22e191170b88b84445c1e22e090ee820799844526e229310eeb008999444cc61da15
        else
          0x164ec8762a83b1562c9dd164ed8002103b1562c9c5164e18001b03b1562c95d164ad8b2554592a62c94d164a58005d03b1562c8f5164798b23b4591d6001440ec558b2174590b6000e4000668b211c590821d8aa0ec568b211c59082003cc000428b1f7c58fb21d8aa0ec568b1f7c58fb200384000128762a83b15a003240ec5580009058d4e2c6a10eec087932055aca2ad63156ae8ab56c3c6001e2a9147b38a3d843b78428e0714700876ec43c5241e291146cf8a36643b754289a5144d18785483b706289860f0988789a05005e28029
    else
      if x < 6 then
        if x < 5 then
          0xec588000e83b162000160ec558b2c94596462cb1d1658d8b2c54596260015c002228b2bd4595e62caed165758762b03b1562caf5165798b2bb4595d600144002168b2b34595962cac5165618762b03b1562cacd165658b2b14595860012c0ec558b29b4594d62ca65165318003c0001ca2ca5f1652c8762a8007ca2ca5d1652d8762b03b1562ca5d1652d8003900076a2ca25165118b2874594361d8ac0ec558b2894594462ca1d1650d8002d00073a2c9fd164fd8b27d4593e61d8ac0ec558b27f4593f62c9f5164f98002700010a2c9df
        else
          0xf500068c5cf1a2e78b0ec6400065c5cf0a2e7830ec6407630c5c85a2e42b172128b908c002b80042d171f28b8f8c3b1881d8c3171f28b8f8c00258000e5171c78b8e243b184000e5170878b84243b1841d8c5000728b842859a5a2cd2b000fb8762c05993a2cc9b001138762c03b1622cc97166488008683b1622cc6f166348007d83b1622cc3f1661c8007183b1622cc0f166048006583b162000a60004d8762c03b1620009a0ec57800e683b1622cbaf165d48002383b1622cba7165d08002083b162000760ec588001a83b15e0036a
      else
        if x < 7 then
          0xec650baa7c5d532001ad0ec650baa5c5d522001a10ec6507632c5d52a2ea93000d00baa3c5d512001950ec650baa1c5d502001890ec650ba77c5d3b2000ed0ec650ba75c5d3a2000e10ec650ba71c5d382000c90ec650000b43b1941d8cb000160000843b1941d8cb000100000543b1941d8cb0000a0763245d25e2e929174938ba48400434001eb174728ba38c3b1901d8c9174738ba384003d4004a3174478ba2243b18c00197174428ba20c3b1901d8c9174178ba0a45d04e2e8210010d0007ac5cfca2e7e30ec640763245cfce2e7e1
        else
          0x17cc38be604000181d8db17c8e8be46c008880013917c8a8be44c5f21a2f90b0ec6e0004b45f20a2f9030ec6e0763745f20e2f901000960002445f01a2f80b0ec6e07636c5f01a2f80b001c80002143b1b81d8dd0004207636c007080007917c028be00c3b1b81d8db17c028be00c006f01d8dd17bcf8bde64000481d8dd17bc38bde04000182eb6f175b48bad9c5d6c2002610ec650bad7c5d6b22eb57175a88009543b1942eb4f175a48bad1c5d682002490ec6507632c5d5ea2eaf3000d007632c5d5da2eaeb000ca0bab9c5d5c200189
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xec7c0c141c60a02002490ec730763a4004c23049c0ec738c11b4608d6001d00025c8c1154608a61d8e80ec738c1154608a6001b8000d68c113c608921d8e6000ca8c111c608821d8e6000e88c10bc608521d8e6000d0876398009421d8e80ec748012803b1ce001a0000ca8c101c608021d8e60ec738c0674603360002017e9b8bf4c45fa5e2fd290ec7107638c5fa1a2fd0b17e800005145f63a2fb1b0ec6e0763745f63e2fb19000a20010b45f60e2fb010ec6d0763745f60e2fb01000960763745f4ee2fa7117d378be9a4001c81d8dd
        else
          0xa28d7ebc6bf521d93e0009c8d7e9c6bf421d93e0eca08d7e9c6bf42004380ec9f8d79946bcc60006c18cee8c676c633aa319d30ec7e0763f46322e3191118c8e0763f46320e3190118c860763e46281e314090012a0763e46280e31401001240c4e746273600261189ca8c4e4c3b1f03138d189c58009543b1f01d8f9189c78c4e24004a831385189c18009243b1f01d8f9189c38c4e04004901d8f91890f8c48646242e31211000ca0003b46239a311cb0ec7c0003b46231a3118b0ec7c0003543b1f01d8f90006a0c42346211600015
      else
        if x < 11 then
          0x1308daf30004aa36bc71b5e08765186d3ce369e1000648765183b28a3672f1b394800808003ee367251b39187651000316366851b3418765103b28a366871b3408006283b286366851b341801228004063662d1b315876510003ee366251b31187651000316365851b2c18765106c6ea363730003b8d8db46c6d61d944000a28d88bc6c4521d93e0ec9f8d88b46c45600144001f28d86946c3463619d1b0cd8765003b27e361a51b0d18d86746c336000e4000668d861c6c3021d93e000368d839c6c1c21d93e0eca08d839c6c1c20036c
        else
          0x12f076534004a4002470eca60765340048c1d94d1b6978db4a4003e41d94d1b68b8db444003fc1d94d1b6878db424003e41d94d000d500067c3b2981d94d000cf0765340030c1d94d1b66f8db364002941d94d1b66b8db3440027c1d94d1b6678db324002641d94d00075076534001bc1d94d000690765340018c1d94d1b64f8db264001141d94d1b64b8db244000fc1d94d000150765340003c005791b6228db10c3b2901d9471b6228db10c004f0002611b6178db0a43b28c002791b5f38daf843b28c1d9491b5f38daf8400af01d949
    else
      if x < 14 then
        if x < 13 then
          0x1bcd08765583b2b2379af1bcd48de69c6f342379b41bc3e8de1ec6f0ea378730ecac0dd5546eaa63754d1baa58765606ea8a375431ba9e8dd4ec6ea6a375330ecac07654c6e87a3743b1ba1a8dd0cc002b81d9531b9de8dceec6e76a373b3000900004546e75e373a90eca907654c6e65a3732b0005a0002d46e25e371290eca90002746e22e371110eca90001543b2a41d9530002a0765346dace36d61001530765346dabe36d59001650765346daae36d510015f0765346da9e36d49001590765346da8e36d4100153076534004d41d94d
        else
          0xcf0766c4003241d9b1000c30766c4001bc1d9b1000630766c400024000070ecd80766c40000c001d31dde78eef243b3440021b1dda38eed043b344001d31dd678eeb243b3441d9a11dba38edd04002b8001151db668edb2c3b340001151da268ed12c3b3401d96f1c42e8e216c00594002470ecb70001dc3b2d01d9611bf2f8df96400594002470ecb00765846fc3e37e19001050765646f4ae37a511bd278de9246f4b81d9591bd0f8de8646f42e37a111bd120765646f3ce379e11bcef8de7646f3d8379b71bcd88de6bc6f352379a7
      else
        if x < 15 then
          0x1058766e03b3723d0371e8188007f87a05a3d02b000f98766e07a04a3d023000f38766e07a02a3d013000ff8766e03b372004ff1e8090766e47a02e3d011000ff0766e47a01e3d009000f90f40147a006001e70ecdc0766e47a00e3d001000f30f3d7479eb60014b0ecdc0f3d5479ea60013f0ecdc00022c3b3701d9b9000450001fc3b3701d9b90003f0001cc3b3701d9b9000390f3a5479d260001f0ecdc0f3a1479d06000070ecdc0001743b3641d9b30002e0766cc000a01d9b3000220766c4004bc1d9b1001290766c4003541d9b1
        else
          0x1fdc78fee247f70e3fb81000038767a83b3ce3fae51fd718feba07ee9e3f7491fba38fdd047ee7e3f7390ecf30007747e8fa3f47b0ecf00007147e8ea3f4730ecf00006847e8ba3f45b0ecf00007443b3c01d9e1000e807677c009a00045d1f5aa8fad4c3b3a81d9d31f5aa8fad4c002b81d9d31f51e8fa8ec00180000551f4f78fa7a43b3a40015d1f4ab8fa5443b3a4000b50ece9076754007681d9d30005a0f5b1c7ad821d9be1e8868f442c7a20a3d103001538766e07a10a3d0831e83e8f41ec7a0ea3d0730012f8766e07a07a3d03b

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x8e9057fc82bf21da06000889057dc82be21da06000828768183b40a000760ed028001183b40a00016000058768103b40a0000a0ecf58ffd547fea6002a6001058ff9fc7fcf21d9ea001058ff9bc7fcd21d9ea000ff8767a83b3da004fe0ecf58007f8003e63fe671ff308767a83b3d63fe651ff318007c87fc3e3fe19000cf8767a87f8ae3fc51000338767a87f89e3fc49000458ff11c7f8821d9ea1fe1f8ff0e4000fe1d9ea0ecf58ff0f47f8760007e1fe1b8ff0c4000e63fc2f1fe148767a87f76e3fbb11fdd78feea40003e1d9ea
        else
          0x23b5391da843b4b41da152141b90a0c4850781da152140790a0248500e428012140a07685484fce427e1213f61099f484cf642675213398768503b42a42677213389099f0844ba4225b00159876840844aa42253001538768408447a4223b0015f9088d4844661da102111290888c0054e1da100ed0890889c84442002a6210da9086cc8435a421ab0012f908694843461da10000a5907ff483ff61da100009f907fd483fe61da10000a5907fb483fd61da100009f907f9483fc61da10000998768403b4220013220c2b906144004f21da06
      else
        if x < 19 then
          0x247c08003143b4e4000a10ed390769cc00140000950ed390769cc00128000710ed390769cc000e0000650ed390769cc000c8000410ed390000d43b4e41da730001a0000443b4e41da7300008000acc91eca48f630ed38000acc91e8a48f430ed380769c491e8e48f41001590769bc91dca48ee30012f923b6091a2a48d130009992343491a161da700014292281c914021da6a001199215b490ad61da680011392159490ac61da68000dd921394909c61da68001199211b4908d61da680ed349211bc908d2002320004e91fd1c8fe821da62
        else
          0xed4592b094958464ac1d2560d8008509578e4abc1000f2876a283b4fa0000c0ed399244b4922564912524891800a903b4e6490ed24875924394921c6002742483b9241c40042a1da72248339241840042a1da722482b924144003ca1da720ed3a92415c920a2004e424827924124003e21da7224823924104003ca1da720ed3a8007949208849017248088006143b4e449007248008006143b4e448ff5247f98011543b4e81da73247fa923fcc002a81da73247ee923f6c002601da73247ea923f4c002481da73247ca923e4c0018848f87
    else
      if x < 22 then
        if x < 21 then
          0x2572b92b944003a61da8e2571392b884003461da8e0005f876a38001661da8e0ed478002c80014e4adbf256dc876a38001364adb7256d8876a380011e1da8e0ed48800e383b51e0008e00041876a383b522003820ed47800208000ee4adaf256d4876a38000d64ada7256d0876a38000be1da8e0ed478001783b51e000520002392b67c95b321da8e00017876a383b5220032e0ed478000b80002e4ad8f256c4876a38000164ad87256c0876a383b5164acf52567992b3b4959d6002a40ed4592b174958b6002442562392b1040048a1da8a
        else
          0xed4d076a6400bc24b16c258aa92c54c0054a1da982588a92c44c0048a1da98000b0876a60002aa1da980ed4c800550002621da980ed4c8004c00024a1da980ed4c8004903b532001000ed4c8003d0001a21da980ed4c80034095eee4af7100119876a3895e9e4af4900107876a383b51e4af4d257a58008383b51e4af45257a18008083b51e4af152578980074895dca4aee300251876a403b51e4aee5257718006883b5224aedf2576c92bb5c95da2004962575b92bac4004661da8e2574792ba240041e1da8e2574392ba04004061da8e
      else
        if x < 23 then
          0x26966934b2c3b57800533269339349849a4be4d2590ed5d076af49a4ce4d2612692f93496400464002032690693482c3b5781dabd268c3934604003144d02d2681580008c3b5781dabb268169340ac0064400145267079338243b56c1dab7266f69337ac99bca4cde30009600033499b0e4cd810ed5b076ae499b0e4cd81001e6076adc999ca4cce32666e93336c0010800025266179330a43b56c1dab9266179330a400648000cd26583932c043b56c1da9b25aba92d5cc96af04b46f25a3492d19c968c21da9a25a1792d0a49684e4b421
        else
          0xa2000244a3a1a51d0b0ed86076c2ca3a1a51d0b001c80001e4a3a0a51d030ed86076c2c006d84f05f2782c8007c43b5c41dae3277ea93bf4c002484e8d5274698003843b5b80002d0ed6e0000543b5b8000090ed6e13a01c9d002002a50ed6b076b640054a4e80400128939f3c9cf921dad60ed6c8009449cf981dad900128939f089cd3e4e699000c2876b583b5b2000c5272a2076af49a66e4d33126997934ca49a64e4d3210010d00080c9a61a4d30b0ed5e076aec9a61a4d30b00281076af49a5de4d2e926973934b84003d4001d3
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0xed9f15521caa902002030ed9f076d0400406554840eda080068caa848000bf0ed9f0002cc3b67c003b30eda0076cfc00164000a72a9df954ee43b67c0009b2a9db954ec43b67c0008f0ed9f076d040071c0002f0ed9f000cbc3b680000230ed9f076d04006441db352a40f952064005481db352a3bb951dc4a8ede54769001220007c4a8e0a547030ed9a151a74a8d36001850ed9a151a14a8d06001850ed9a076cd4a876e543b12a1d7950ea400008001890ed8b000094a3d3a51e9b0ed86076c2ca3d3a51e9b00192076c34a3c3e51e19
        else
          0xedad159e7cacf32000110edad076d24abc6e55e312af1e1578bcabc5255e272af1095787cabc321db462aef295778cabbba55ddb2aeea95774c3b69055d8d2aec5957614abb061db482acde9566ecab36a559b30eda4076d14ab2fe559792acbb9565c4005381db452ac979564a4004d8559252ac918009843b6881db452ac93956484004c0558a52ac518009843b6881db452ac53956284004c05588d2ac45800924ab10a558830eda20003b43b6881db4500076076d14aab4e555a1000101552dcaa962002330ed9f15523caa9120020f
      else
        if x < 27 then
          0xedd896edbcb76d2000e00010796e4fcb72721dbaa000d196e2bcb71521dbaa0edd596e2b4b7156001a2000f596e09cb70421dbaa0edd596e094b7046001ea000d196debcb6f521dbaa0edd596d314b69865b4bd2da5d800088001ca5b3ad2d9d5876ea03b7525b3af2d9d48003900010a5b30d2d985876ea03b74e5b30d2d985800e10002a25b1bd2d8dd876ea03b7525b06f2d83496c19cb60c20006c0edad801784ad2d0001610edad0005543b6b41db5b000aa0004c43b6b4000d10edad076d6c001a0000c50edad159fdcacfe200095
        else
          0x33b9699dcaccee4a6772333b9819d61cceb026757f33abc8771f8ceb0a6758333abe99d5ec3b9000051b334a799a524cd28e669410ee3b0771e4cd29e66949334a399a504004341dc2d000aa0004043b858000bf0ee0c0002cc3b8300005f0ee0c1836b4c1b56005750ee0407701cc1b5a60dab0013a0002d4be25e5f1290edf7076f34baafe5d5792eabb9755c4005c0000a10ede6076f3400128000410ede6076f34000801dbc72e982974c0c003cc1dbc5001589749303b7865d1dd2e8ed8009103b7620056d2df1d076ec400a925bdc4
    else
      if x < 30 then
        if x < 29 then
          0xee8d8002383ba36000820002f8774680005e1dd1a0ee8d8000880002e7198f38cc4877468e16ae70b510016a877438e13de709e9000da877438003e66fb7537db9877410003ce1dd040ee828007983ba06004e637d829bec0c0030e1dd04000dc8773d83b9f2004b80ee769b9cdcdce62000a80004e8773b0d615e6b0a9358539ac2843b9746913d3489d80082c3b9406912d348958007cc3b94069115348898007fc3b9400008b0ee500001cc3b9401dca1000391a3e34d1f16000130ee5007720ccf0ba6785b0016500091c3b9041dc7f
        else
          0x3b2729d938c3bac8764c53b261877590ec90a764830eeb21d8e34ec716763853b1c18775903ba86744753a2399d11e0e881e744093a2039d10043ba84001610ee9c0004c43ba701dd39000920004043ba70000d10ee9c0774e400188732e5399718002543ba7072977394b8800afc3ba4c1dd27394a29ca50c0057c1dd273937e9c9bec002640014b0ee9307749c002941dd23391f69c8face47c071eed38f75800a14e3dca71ee30ee90077484e39ee71cf10007c0004743ba401dd210008e07746c00a0671b460005f8774680011e1dd1a
      else
        if x < 31 then
          0xeec49e49fcf24f2792773c938800ba8f22ca7916300109877620f22aa79153000fd877620001561dd8800049877620000f61dd880eec3800de8000c61dd880eec3800d88000961dd8800019877620000361dd880eec3800c683bb067907d3c83d800b80f202e790110013a877608f1f2e78f910010a8776083bb0278b673c5b0800a98f15da78aeb0012f8776003bb027892f3c4948004f8f110a788833c43e9e21ec001be1dd80000e99e0034f00161dd78000ae9de79cef3c21dd720eeb39dad14ed68676b480eeb29d9d1cece827674c
        else
          0x3d8979ec4a4005461ddaa000a98776a8002461ddaa0eed6801088001e61ddaa0eed29ea7bcf53d27a9e73d4f08006b83bb4a7a93f3d49c8007183bb4a7a90f3d484800658000ee1dda40eed2800028f4eda7a76b3d3b29e9d8c004561dda03d3ae9e9d6cf4eaa7a75300109877680f4e9a7a74b3d3a29e9d0c004261dda0000cd8776803bb420019a0eece9e80bcf40527a0240eec59e59f4f2cf6796753cb399e59b4f2cd600180000489e4bbcf25d21dd8a0003c9e4b5cf25a21dd8a0eec69e4b5cf25a200378000188776283bb1a00330

private def payloadPage2 (x : Nat) : Nat :=
  if x < 37 then
    if x < 34 then
      if x < 33 then
        0x3fd818016883bbda7facf3fd64800968ff58a7fac30012d8777b0ff4ca7fa633fd2e9fe96cff4aa7fa53001098777b03bbd6001833fcc400062cf9b0e7cd810eee107770cf9a8a7cd433e69e9f34ec0044c0018b3e6439f32043bb841ddc13e4bf9f25e4f92ee7c9713e4b79f25a4003001ddb13dafb9ed7c4f6bf81ddb13dad79ed6a4f6b481ddb13daaf9ed564f6aa81ddb13daa79ed524f6a887b4fd3da7d9ed3d4f69e61ddb03da5e9ed2ecf696a7b4b30eed81ed2b4f69567b4a53da518776c03bb567b17d3d8bd9ec5d4f62e6002ea
      else
        0xfd8778f83bc7e83b3541d998001e83bc3a82377411b8a08dbd046d2001d00ef0ea08d1d0468200188000d68778703bc3a8230741180800620002a281a2f40d148778383bc1e81a1540d098004e03bc1e8182d40c15800540002728181740c08877838001221de0e0ef078002403bc1e816ad40b558000c0ff93e7fc99000d68777b8ff91e7fc89000ca8777b80005a1ddee000108777b83bbde000083fd9e9fececff66a7fb33001698777b0ff61a7fb0b001518777b03bbd67fb0d3fd85801688ff60a7fb03001518777b03bbd67fb05
    else
      if x < 35 then
        0x48438800600000c21df0c0ef85800d803bdea8f6c747b608009083bd6e8bf7d45fbda2fdd517ee60029c0ef5ba2fd3517e968bf4545fa18009e0004928bec745f60877ad83bd6e8bc5545e298003500041e8ba3d45d1d877ad03bd6a8ba2745d108007a80032e8b99545cc9877ad03bd6a8b98f45cc4a2e61d173020018a0ef5aa2e4fd172720020e000cba2e255171261deb40ef5aa2d9dd16ce2000760003ca2cfdd167e21deae0ef4ba2747513a3689d2044e6ba273451399e89cc90ef4b21fa350fd1687e8543f41a1f9f50fcf61de7c
      else
        if x < 36 then
          0x501bfa80de43c0240020b0f00907804c004141e013501b6a80dac003fca032f501948006ac3c024a014f500a480022c3c0241e0094fcbba7e5c400370001dd0f0040012553f22e9f9110f003077fed3e0fa9f07b000c00003043bff41dffd001e0077f34000b89bc574de28800b4c3bf841df994c72fa6396400594002470efcc077e5531a5e98d294c693a6348531a6898b654c5b1a62d75316b61df940efc5a5fd352fe9697f454bfa18008683bf1697ec54bf618006e83bf1297a7f4bd3ca5e9dd2f4e2001800ef86a421fd210f290877
        else
          0xf067ab3ab559d56acea556751800910000e21e0ce0f060aaf11d57882abc4c55d72aaeb8c3c180002a755823aac1043c1641e0b35572aaab94c002640027955582aaac0c3c1601e0b15545baaa2c4002081e0ab552b2aa958c004341e0a9550bfaa85e4003001e0a154c7faa63e5532081e0a154c77aa63a5531cea98e154c7a2a5ed552f661e0a00f049aa323551916a8c90545b3aa2d843c124a6cff5367ca9b3dd4d9e21e07a53657a9b2a54d94ea6ca10f03d28cb7d465b2002850f02107810c001f00022b0f01207809400454001ff
  else
    if x < 40 then
      if x < 38 then
        0x59aabacd5443c2641e13559aabacd54566ab81e13359a5eacd2ed66960b307d5983dacc1d5660e61e1300f097acc1d5660e6b30785976facbb6565daeb2ed10f0970784b5656feb2b79001750784ad6568ab2b43002dd2cab95655c60025b0f0960784ad655cab2ae3002ad0005ac3c2580013b0f0960784ac008740010b0f0960005843c2441e123000aa07848c002481e1230008007848c00188001830f0810783c55e6feaf379579bbabcdc55e6deaf369001700006155e30aaf1830f0782b6df55b6f6adb7556db9ab6db55b6d61e0dc
      else
        if x < 39 then
          0x5e8d58000b0000f21e1c45c04fae02640035a1e17e0000a8785f8000421e17e5ba96add4ac005761e1740f0b9add4b56ea56005ba5ba66add32c004861e1745b933adc984007b61e1720f0baadc99d6e4c2000da0f0afad71f56b8f6b5c755ae39800b803c29ab4b575a5a8ad2d716911ab488b0f0a607851568efeb47795a3bbad1dc40047c001a35a34ead1a6c3c2881e1435a34aad1a4c0092c001a35a2cead166c3c2881e13f5a13ead09ed684eab4273000c02cd5fd66af2b357759ab88784c83c26ab357f59abcacd5d166abeb3559
        else
          0x63ca98789d0002c21e24e000928789383c49e000c461dd2b0ee8c004c21e23861dc6b0ee2c00492c3b8561dc18788e03c472c39f761cf8800440001c21e2380f11c8003803c472c398761cc08003200017e1e232000598788c80014ec36bf61b5c8788c8001061e2320f11a800e080005e1e2320f119800088003c61e2120f10a8013883c3dabf27f5f93cafc9dd7e4e2bf26f5f9348009103c3dabeebf5f75cafbadd7dd62beeaf5f7548000103c39ebd4655ea3180071000342bd40f5ea048787380032a1e1ce0f0e78006503c39ebd1ad
    else
      if x < 41 then
        0xf2258007c9cb02ee5811000c9879129bd05ade82b000f9878f803c746da57d6d2bd8008f8003a6da4df6d26c878e88003a6da3df6d1ec878e883c742da07f6d03c8006003c626d177d68bbdb45dd5a2ee6002e0000dab456dda2b621e3120f184b41d7da0eb2002ca00123878c203c602d0377681b8b40dbda06d2d037c0f149b269f5934f60029c00130b2677d933b21e2920f14a800985933b41e29164a1bb250c4003ec1e291648cbb246459231ec91890004100024591e3ec8f190f1450002459193ec8c990f14531e5758f2b6c7955
      else
        if x < 42 then
          0x7793c87932800566eed75776b98793200057eeed5d776ad8793203c98eeed5d776ad8016f9dd67aeeb3b000a58793200050aee8777743887930800522ee81f7740c87930800466ee27d7713d8793003c97eee27d7713d8014c9d465aea32b00153ba8c95d46461e4880009f8792203c9120013e74cbbba65c4005221e47e0f23f8004403c8d6002120f22cb9a1fdcd0f2002e00010ab99cf5cce761e4580010ab99cd5cce661e4580f225b961f5cb0f6001fe0f225b961d5cb0e6001e6000ffb961bdcb0d21e44a000f98791283c89a004f2
        else
          0x1deefaef77b00169879341dee6aef73300145879340005aaef27f

private def payloadPage (x : Nat) : Nat :=
  if x < 16 then
    payloadPage0 x
  else
    if x < 32 then
      payloadPage1 x
    else
      payloadPage2 x

def selector (i : Nat) : Nat := selectorPage (i / 128) / 16384^(i % 128) % 16384

private def offset (i : Nat) : Nat := offsetPage (i / 96) / 262144^(i % 96) % 262144

private def literal (k : Nat) : Literal :=
  let n := payloadPage (k / 80) / 2097152^(k % 80) % 2097152
  (n / 2,decide (n % 2 = 1))

def remaining (i : Nat) : List Literal :=
  let code := offset i
  (List.range (code % 16)).map fun j => literal (code / 16 + j)

def leftover : Clauses := (List.range 919).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1536 then (item (selector i)).2
  else remaining ((selector i - 1536) % 919)

def suffix : Clauses := (List.range 2455).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 919 ∧ suffix.length = 2455 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1536) % 919,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 919)),rfl⟩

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
    [[(62560,false),(60504,true)],
     [(62563,false)],
     [(60501,false),(62560,true),(62563,true),(60513,true)],
     [(60514,false),(60502,true),(62560,true),(62563,true)],
     [(62677,false)],
     [(62678,false),(60517,true)],
     [(60501,false),(62677,true),(62678,true),(60526,true)],
     [(62688,false)],
     [(62691,false),(60502,true)],
     [(60517,false),(62688,true),(62691,true),(60531,true)],
     [(62717,false)],
     [(62718,false)],
     [(62076,false),(62717,true),(62718,true),(62091,true)],
     [(60537,false),(60504,true)],
     [(63229,false)],
     [(63230,false),(60540,true)],
     [(60513,false),(63229,true),(63230,true),(60575,true)],
     [(63269,false),(60515,true)],
     [(63270,false)],
     [(63273,false)],
     [(63274,false),(60542,true)],
     [(60531,false),(63269,true),(63270,true),(63273,true),(63274,true),(60579,true)],
     [(63533,false)],
     [(63534,false),(60596,true)],
     [(60585,false),(63533,true),(63534,true),(60624,true)],
     [(63941,false)],
     [(63942,false),(60587,true)],
     [(63945,false)],
     [(63946,false),(60636,true)],
     [(60526,false),(63941,true),(63942,true),(63945,true),(63946,true),(60649,true)],
     [(64016,false)],
     [(64019,false),(60531,true)],
     [(64020,false),(60639,true)],
     [(64023,false)],
     [(60661,false),(64016,true),(64019,true),(60592,true),(64020,true),(64023,true)],
     [(64167,true),(62116,false),(62076,false)],
     [(64169,false)],
     [(64170,false)],
     [(64167,false),(64169,true),(64170,true),(62149,true)],
     [(64184,false)],
     [(64187,false)],
     [(62135,false),(64184,true),(64187,true),(62149,true)],
     [(64223,true),(62091,false),(62106,false)],
     [(64223,false),(62149,true)],
     [(60733,false),(60502,true)],
     [(65268,false)],
     [(65271,false),(60502,true)],
     [(60729,false),(65268,true),(65271,true),(60741,true)],
     [(65285,false),(62062,true)],
     [(65286,false)],
     [(60746,false),(65285,true),(65286,true)],
     [(65305,false),(60729,true)],
     [(65306,false)],
     [(60743,false),(60504,true),(65305,true),(65306,true)],
     [(65309,false)],
     [(65310,false),(60504,true)],
     [(60729,false),(65309,true),(65310,true),(60748,true)],
     [(65585,false),(60745,true)],
     [(65585,true),(60745,false),(62057,false)],
     [(65586,false)],
     [(65585,false),(60754,true)],
     [(60754,false),(65585,true),(65586,true)],
     [(65596,false),(60745,true)],
     [(65599,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace626

-- cert29 section SumBatch626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-626 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
open Maths.Counterexample
open MinorDictionary626 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts626 (db)
open ProductTrace626 (selector remaining)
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
  4915 ≤ q.core ∧ q.core ≤ 7369 ∧ q.index < 919 ∧
    selector (q.core - 4915) = 1536 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4915 ≤ n ∧ n ≤ 7369 ∧ selector (n - 4915) = 1536 + k ∧
    ProductTrace626.row (n - 4915) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace626.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 919))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts626.truth base B r) ProductTrace626.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts626.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts626.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumOrder626
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch626

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 2 ++ (List.range' 2 2 ++ List.range' 4 1)) ++ (List.range' 5 1 ++ (List.range' 6 1 ++ List.range' 7 1))) ++ ((List.range' 8 1 ++ (List.range' 9 1 ++ List.range' 10 1)) ++ (List.range' 11 1 ++ (List.range' 12 1 ++ List.range' 13 1)))) ++ (((List.range' 14 2 ++ (List.range' 16 1 ++ List.range' 17 2)) ++ (List.range' 19 3 ++ (List.range' 22 1 ++ List.range' 23 1))) ++ ((List.range' 24 1 ++ (List.range' 25 1 ++ List.range' 26 1)) ++ (List.range' 27 1 ++ (List.range' 28 1 ++ List.range' 29 1)))))

def packet1 : List Nat :=
  ((((List.range' 30 2 ++ (List.range' 32 1 ++ List.range' 33 1)) ++ (List.range' 34 1 ++ (List.range' 35 2 ++ List.range' 37 1))) ++ ((List.range' 38 2 ++ (List.range' 40 1 ++ List.range' 41 1)) ++ (List.range' 42 1 ++ (List.range' 43 1 ++ List.range' 44 1)))) ++ (((List.range' 45 1 ++ (List.range' 46 1 ++ List.range' 47 1)) ++ (List.range' 48 1 ++ (List.range' 49 1 ++ List.range' 50 1))) ++ ((List.range' 51 1 ++ (List.range' 52 2 ++ List.range' 54 2)) ++ (List.range' 56 1 ++ (List.range' 57 4 ++ List.range' 61 1)))))

def packet2 : List Nat :=
  ((((List.range' 62 1 ++ (List.range' 63 1 ++ List.range' 64 1)) ++ (List.range' 65 2 ++ (List.range' 67 1 ++ List.range' 68 1))) ++ ((List.range' 69 1 ++ (List.range' 70 1 ++ List.range' 71 1)) ++ (List.range' 72 26 ++ (List.range' 98 17 ++ List.range' 115 6)))) ++ (((List.range' 121 10 ++ (List.range' 131 20 ++ List.range' 151 19)) ++ (List.range' 170 2 ++ (List.range' 172 14 ++ List.range' 186 13))) ++ ((List.range' 199 3 ++ (List.range' 202 11 ++ List.range' 213 9)) ++ (List.range' 222 8 ++ (List.range' 230 28 ++ List.range' 258 8)))))

def packet3 : List Nat :=
  ((((List.range' 266 8 ++ (List.range' 274 3 ++ List.range' 277 1)) ++ (List.range' 278 2 ++ (List.range' 280 3 ++ List.range' 283 3))) ++ ((List.range' 286 11 ++ (List.range' 297 4 ++ List.range' 301 22)) ++ (List.range' 323 1 ++ (List.range' 324 8 ++ List.range' 332 6)))) ++ (((List.range' 338 2 ++ (List.range' 340 16 ++ List.range' 356 5)) ++ (List.range' 361 4 ++ (List.range' 365 12 ++ List.range' 377 5))) ++ ((List.range' 382 1 ++ (List.range' 383 1 ++ List.range' 384 5)) ++ (List.range' 389 1 ++ (List.range' 390 5 ++ List.range' 395 30)))))

def packet4 : List Nat :=
  ((((List.range' 425 1 ++ (List.range' 426 5 ++ List.range' 431 35)) ++ (List.range' 466 14 ++ (List.range' 480 3 ++ List.range' 483 8))) ++ ((List.range' 491 11 ++ (List.range' 502 7 ++ List.range' 509 4)) ++ (List.range' 513 2 ++ (List.range' 515 7 ++ List.range' 522 1)))) ++ (((List.range' 523 6 ++ (List.range' 529 17 ++ List.range' 546 10)) ++ (List.range' 556 5 ++ (List.range' 561 10 ++ List.range' 571 6))) ++ ((List.range' 577 7 ++ (List.range' 584 3 ++ List.range' 587 2)) ++ (List.range' 589 1 ++ (List.range' 590 5 ++ List.range' 595 1)))))

def packet5 : List Nat :=
  ((((List.range' 596 2 ++ (List.range' 598 3 ++ List.range' 601 2)) ++ (List.range' 603 2 ++ (List.range' 605 3 ++ List.range' 608 2))) ++ ((List.range' 610 7 ++ (List.range' 617 1 ++ List.range' 618 2)) ++ (List.range' 620 2 ++ (List.range' 622 5 ++ List.range' 627 2)))) ++ (((List.range' 629 9 ++ (List.range' 638 4 ++ List.range' 642 1)) ++ (List.range' 643 5 ++ (List.range' 648 7 ++ List.range' 655 2))) ++ ((List.range' 657 5 ++ (List.range' 662 1 ++ List.range' 663 1)) ++ (List.range' 664 1 ++ (List.range' 665 4 ++ List.range' 669 3)))))

def packet6 : List Nat :=
  ((((List.range' 672 13 ++ (List.range' 685 6 ++ List.range' 691 1)) ++ (List.range' 692 5 ++ (List.range' 697 5 ++ List.range' 702 6))) ++ ((List.range' 708 7 ++ (List.range' 715 1 ++ List.range' 716 3)) ++ (List.range' 719 9 ++ (List.range' 728 5 ++ List.range' 733 7)))) ++ (((List.range' 740 4 ++ (List.range' 744 2 ++ List.range' 746 1)) ++ (List.range' 747 2 ++ (List.range' 749 1 ++ List.range' 750 7))) ++ ((List.range' 757 4 ++ (List.range' 761 1 ++ List.range' 762 3)) ++ (List.range' 765 1 ++ (List.range' 766 2 ++ List.range' 768 2)))))

def packet7 : List Nat :=
  ((((List.range' 770 2 ++ (List.range' 772 1 ++ List.range' 773 1)) ++ (List.range' 774 3 ++ (List.range' 777 3 ++ List.range' 780 6))) ++ ((List.range' 786 2 ++ (List.range' 788 2 ++ List.range' 790 2)) ++ (List.range' 792 2 ++ (List.range' 794 3 ++ List.range' 797 1)))) ++ (((List.range' 798 1 ++ (List.range' 799 2 ++ List.range' 801 2)) ++ (List.range' 803 2 ++ (List.range' 805 2 ++ List.range' 807 1))) ++ ((List.range' 808 2 ++ (List.range' 810 1 ++ List.range' 811 5)) ++ (List.range' 816 8 ++ (List.range' 824 3 ++ List.range' 827 5)))))

def packet8 : List Nat :=
  ((((List.range' 832 1 ++ (List.range' 833 4 ++ List.range' 837 2)) ++ (List.range' 839 1 ++ (List.range' 840 5 ++ List.range' 845 3))) ++ ((List.range' 848 1 ++ (List.range' 849 5 ++ List.range' 854 2)) ++ (List.range' 856 2 ++ (List.range' 858 7 ++ List.range' 865 6)))) ++ (((List.range' 871 3 ++ (List.range' 874 1 ++ List.range' 875 2)) ++ (List.range' 877 2 ++ (List.range' 879 3 ++ List.range' 882 1))) ++ ((List.range' 883 2 ++ (List.range' 885 2 ++ List.range' 887 1)) ++ (List.range' 888 3 ++ (List.range' 891 1 ++ List.range' 892 7)))))

def packet9 : List Nat :=
  (((List.range' 899 3 ++ List.range' 902 1) ++ (List.range' 903 2 ++ List.range' 905 3)) ++ ((List.range' 908 2 ++ List.range' 910 2) ++ (List.range' 912 4 ++ (List.range' 916 1 ++ List.range' 917 2))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ (packet3 ++ packet4))) ++ ((packet5 ++ packet6) ++ (packet7 ++ (packet8 ++ packet9))))

theorem partition : ordered = List.range 919 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumColumns626
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch626

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62074,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62058,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62075,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62268,![5,0,1,2,3,4]⟩,⟨62161,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62060,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62162,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨62076,![0,1,2,5,3,4]⟩,⟨62062,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨62269,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumPilot626
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns626

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 4,[⟨0,4917,4,true,true,60501⟩,⟨1,4918,6,true,true,60514⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 2) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 3,[⟨2,4921,3,false,false,60501⟩]⟩,
   ⟨.column 5,[⟨3,4924,5,true,true,60517⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 2 2) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62075,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60540,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩,⟨60539,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 5,[⟨4,4927,3,false,true,62076⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 4 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def groups65 : List Group :=
  [⟨.face 1,[⟨186,5445,6,false,false,60540⟩]⟩,
   ⟨.face 17,[⟨187,5446,3,true,true,106⟩,⟨188,5447,6,false,false,60540⟩]⟩,
   ⟨.face 19,[⟨189,5450,6,false,false,60540⟩]⟩,
   ⟨.face 27,[⟨190,5453,6,false,false,60540⟩]⟩,
   ⟨.face 33,[⟨191,5458,3,true,true,202⟩]⟩,
   ⟨.face 48,[⟨192,5463,3,true,true,292⟩,⟨193,5464,6,false,false,60540⟩]⟩,
   ⟨.face 49,[⟨194,5469,3,true,true,298⟩,⟨195,5470,6,false,false,60540⟩]⟩,
   ⟨.face 50,[⟨196,5475,6,false,false,60540⟩]⟩,
   ⟨.face 56,[⟨197,5478,3,true,true,292⟩]⟩,
   ⟨.face 57,[⟨198,5481,3,true,true,298⟩]⟩]

theorem match65 : passed cols frame2 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 186 13) :=
  (batch columns_checked frame2_checked match65).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨60539,![0,1,2,3,5,4]⟩,⟨60541,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨60540,![0,1,2,3,5,4]⟩,⟨60542,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 3,[⟨5,4928,6,false,false,60537⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 5 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,3,4,5]⟩,⟨62059,![0,1,2,3,4,5]⟩,⟨62060,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 2,[⟨72,5134,5,false,false,18⟩,⟨73,5135,5,true,false,402⟩,⟨74,5136,6,true,true,60501⟩]⟩,
   ⟨.face 10,[⟨75,5139,5,true,false,450⟩,⟨76,5140,6,true,true,60501⟩]⟩,
   ⟨.face 16,[⟨77,5143,5,true,false,486⟩,⟨78,5144,6,true,true,60501⟩]⟩,
   ⟨.face 18,[⟨79,5147,5,false,false,114⟩]⟩,
   ⟨.face 26,[⟨80,5152,5,false,false,162⟩]⟩,
   ⟨.face 30,[⟨81,5159,5,false,false,186⟩]⟩,
   ⟨.face 40,[⟨82,5162,5,false,false,54⟩]⟩,
   ⟨.face 42,[⟨83,5167,5,false,false,66⟩,⟨84,5168,6,true,true,60501⟩]⟩,
   ⟨.face 44,[⟨85,5173,5,false,false,78⟩,⟨86,5174,6,false,false,60502⟩]⟩,
   ⟨.face 46,[⟨87,5179,5,false,false,90⟩,⟨88,5180,6,false,false,60502⟩]⟩,
   ⟨.face 50,[⟨89,5186,5,false,false,114⟩,⟨90,5187,6,false,false,60502⟩,⟨91,5188,6,true,true,60501⟩]⟩,
   ⟨.face 51,[⟨92,5193,5,false,false,120⟩]⟩,
   ⟨.face 56,[⟨93,5198,5,false,false,150⟩,⟨94,5199,6,false,false,60502⟩]⟩,
   ⟨.face 58,[⟨95,5204,5,false,false,162⟩,⟨96,5205,6,false,false,60502⟩]⟩,
   ⟨.face 60,[⟨97,5212,5,false,false,174⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 72 26) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover65, ``cover3, ``cover57] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumStress626
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns626

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame95 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,3,4,5]⟩,⟨60744,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62061,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60743,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 0,[⟨431,6095,6,true,true,60743⟩]⟩,
   ⟨.face 1,[⟨432,6098,6,true,true,60743⟩]⟩,
   ⟨.face 3,[⟨433,6099,4,false,false,23⟩,⟨434,6100,4,true,false,407⟩,⟨435,6101,6,true,true,60743⟩]⟩,
   ⟨.face 5,[⟨436,6104,6,true,true,60743⟩]⟩,
   ⟨.face 6,[⟨437,6105,4,false,false,41⟩]⟩,
   ⟨.face 7,[⟨438,6106,4,false,false,47⟩,⟨439,6107,6,true,true,60743⟩]⟩,
   ⟨.face 8,[⟨440,6110,6,true,true,60743⟩]⟩,
   ⟨.face 9,[⟨441,6113,6,true,true,60743⟩]⟩,
   ⟨.face 10,[⟨442,6114,4,false,false,65⟩,⟨443,6115,4,true,false,449⟩,⟨444,6116,6,true,true,60743⟩]⟩,
   ⟨.face 11,[⟨445,6117,4,false,false,71⟩,⟨446,6118,4,true,false,455⟩,⟨447,6119,6,true,true,60743⟩]⟩,
   ⟨.face 12,[⟨448,6122,6,true,true,60743⟩]⟩,
   ⟨.face 13,[⟨449,6125,6,true,true,60743⟩]⟩,
   ⟨.face 14,[⟨450,6126,4,false,false,89⟩,⟨451,6127,6,true,true,60743⟩]⟩,
   ⟨.face 15,[⟨452,6128,6,true,true,60743⟩]⟩,
   ⟨.face 34,[⟨453,6131,6,true,true,60743⟩]⟩,
   ⟨.face 38,[⟨454,6134,6,true,true,60743⟩]⟩,
   ⟨.face 42,[⟨455,6137,6,true,true,60743⟩]⟩,
   ⟨.face 43,[⟨456,6140,6,true,true,60743⟩]⟩,
   ⟨.face 46,[⟨457,6143,6,true,true,60743⟩]⟩,
   ⟨.face 49,[⟨458,6148,4,true,false,587⟩]⟩,
   ⟨.face 50,[⟨459,6151,4,false,false,209⟩,⟨460,6152,6,false,false,60744⟩]⟩,
   ⟨.face 54,[⟨461,6155,4,false,false,233⟩]⟩,
   ⟨.face 58,[⟨462,6158,4,false,false,257⟩]⟩,
   ⟨.face 59,[⟨463,6163,4,false,false,263⟩,⟨464,6164,6,true,true,60743⟩]⟩,
   ⟨.face 62,[⟨465,6167,6,true,true,60743⟩]⟩]

theorem match98 : passed cols frame95 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 431 35) :=
  (batch columns_checked frame95_checked match98).transport (by decide +kernel)

def frame207 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61531,![1,2,3,4,5,0]⟩,⟨61781,![1,2,3,4,5,0]⟩,⟨62461,![1,2,3,4,5,0]⟩,⟨62001,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62056,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61532,![1,2,3,4,5,0]⟩,⟨61782,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62002,![1,2,3,4,5,0]⟩,⟨62478,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62055,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame207_checked : validFrame frame207 = true := by decide +kernel

def groups224 : List Group :=
  [⟨.face 54,[⟨917,7366,6,false,false,62056⟩]⟩,
   ⟨.face 61,[⟨918,7369,6,false,false,62056⟩]⟩]

theorem match224 : passed cols frame207 groups224 = true := by decide +kernel

theorem cover224 : Covers (List.range' 917 2) :=
  (batch columns_checked frame207_checked match224).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover98, ``cover224] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumPacked626_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns626

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,2,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,4,5,3]⟩,⟨60530,![0,1,2,4,5,3]⟩,⟨60540,![0,1,2,4,5,3]⟩,⟨60550,![0,1,2,4,5,3]⟩,⟨60562,![0,1,2,4,5,3]⟩,⟨60572,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60579,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,2,4,5,3]⟩,⟨60529,![0,1,2,4,5,3]⟩,⟨60539,![0,1,2,4,5,3]⟩,⟨60549,![0,1,2,4,5,3]⟩,⟨60561,![0,1,2,4,5,3]⟩,⟨60571,![0,1,2,4,5,3]⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60580,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 3,[⟨6,4931,3,false,false,60513⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 6 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,2,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,4,5,3]⟩,⟨60532,![0,1,2,4,5,3]⟩,⟨60542,![0,1,2,4,5,3]⟩,⟨60552,![0,1,2,4,5,3]⟩,⟨60564,![0,1,2,4,5,3]⟩,⟨60574,![0,1,2,4,5,3]⟩,⟨60578,![0,1,2,4,5,3]⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,4,5,3]⟩,⟨60531,![0,1,2,4,5,3]⟩,⟨60541,![0,1,2,4,5,3]⟩,⟨60551,![0,1,2,4,5,3]⟩,⟨60563,![0,1,2,4,5,3]⟩,⟨60573,![0,1,2,4,5,3]⟩,⟨60577,![0,1,2,4,5,3]⟩,⟨60579,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 4,[⟨7,4936,4,false,false,60531⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,3,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60586,![0,1,2,4,5,3]⟩,⟨60596,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨60614,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60621,![0,1,2,3,5,4]⟩,⟨60623,![0,1,2,3,5,4]⟩,⟨60625,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60585,![0,1,2,4,5,3]⟩,⟨60595,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨60613,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60622,![0,1,2,3,5,4]⟩,⟨60624,![0,1,2,3,5,4]⟩,⟨60626,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 4,[⟨8,4939,4,false,false,60585⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,4,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,3,4,5,2]⟩,⟨60587,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60636,![0,1,2,4,5,3]⟩,⟨60644,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60650,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60659,![0,1,2,3,5,4]⟩,⟨60661,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60526,![0,1,3,4,5,2]⟩,⟨60588,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60635,![0,1,2,4,5,3]⟩,⟨60643,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60649,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60660,![0,1,2,3,5,4]⟩,⟨60662,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 2,[⟨9,4944,2,false,false,60526⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 9 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,3,4,5,2]⟩,⟨60591,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60640,![0,1,2,4,5,3]⟩,⟨60648,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60656,![0,1,2,4,5,3]⟩,⟨60662,![0,1,2,4,5,3]⟩,⟨60664,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,3,4,5,2]⟩,⟨60592,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60639,![0,1,2,4,5,3]⟩,⟨60647,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60655,![0,1,2,4,5,3]⟩,⟨60661,![0,1,2,4,5,3]⟩,⟨60663,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 3,[⟨10,4949,6,true,true,60661⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 10 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62116,![0,1,3,4,5,2]⟩,⟨62134,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60680,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,4,5]⟩,⟨60679,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 5,[⟨11,4953,3,false,true,64167⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 11 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def groups88 : List Group :=
  [⟨.face 25,[⟨365,5906,2,true,true,153⟩,⟨366,5907,6,false,false,60680⟩]⟩,
   ⟨.face 26,[⟨367,5910,6,false,false,60680⟩]⟩,
   ⟨.face 27,[⟨368,5913,6,false,false,60680⟩]⟩,
   ⟨.face 30,[⟨369,5916,6,false,false,60680⟩]⟩,
   ⟨.face 31,[⟨370,5919,6,false,false,60680⟩]⟩,
   ⟨.face 50,[⟨371,5926,6,false,false,60680⟩]⟩,
   ⟨.face 56,[⟨372,5931,2,true,true,339⟩,⟨373,5932,6,false,false,60680⟩]⟩,
   ⟨.face 58,[⟨374,5937,6,false,false,60680⟩]⟩,
   ⟨.face 60,[⟨375,5940,6,false,false,60680⟩]⟩,
   ⟨.face 61,[⟨376,5943,6,false,false,60680⟩]⟩]

theorem match88 : passed cols frame9 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 365 12) :=
  (batch columns_checked frame9_checked match88).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60682,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,3,4,5,2]⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,4,5,3]⟩,⟨62147,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60681,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 4,[⟨12,4956,4,true,true,62135⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 12 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def groups89 : List Group :=
  [⟨.face 41,[⟨377,5951,4,true,true,135998⟩,⟨378,5952,6,false,false,60682⟩]⟩,
   ⟨.face 56,[⟨379,5956,4,true,true,136182⟩]⟩,
   ⟨.face 58,[⟨380,5962,4,true,true,136202⟩]⟩,
   ⟨.face 60,[⟨381,5966,4,true,true,136222⟩]⟩]

theorem match89 : passed cols frame10 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 377 5) :=
  (batch columns_checked frame10_checked match89).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60684,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60683,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 3,[⟨13,4958,2,false,true,64223⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 13 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60729,![0,1,2,3,5,4]⟩,⟨60731,![0,1,2,3,5,4]⟩,⟨60733,![0,1,2,3,5,4]⟩,⟨60735,![0,1,2,3,5,4]⟩,⟨60737,![0,1,2,3,5,4]⟩,⟨60739,![0,1,2,3,5,4]⟩,⟨60741,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60730,![0,1,2,3,5,4]⟩,⟨60732,![0,1,2,3,5,4]⟩,⟨60734,![0,1,2,3,5,4]⟩,⟨60736,![0,1,2,3,5,4]⟩,⟨60738,![0,1,2,3,5,4]⟩,⟨60740,![0,1,2,3,5,4]⟩,⟨60742,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 1,[⟨14,4959,6,false,false,60733⟩]⟩,
   ⟨.column 5,[⟨15,4962,5,true,true,60729⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 14 2) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60746,![0,1,2,3,4,5]⟩,⟨60748,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,2,3,4,5]⟩,⟨60747,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 5,[⟨16,4965,6,false,false,60746⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 16 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def groups99 : List Group :=
  [⟨.face 17,[⟨466,6168,1,true,true,104⟩,⟨467,6169,6,false,false,60748⟩]⟩,
   ⟨.face 20,[⟨468,6170,1,true,true,122⟩]⟩,
   ⟨.face 21,[⟨469,6171,1,true,true,128⟩]⟩,
   ⟨.face 24,[⟨470,6172,1,true,true,146⟩,⟨471,6173,6,false,false,60748⟩]⟩,
   ⟨.face 25,[⟨472,6174,1,true,true,152⟩,⟨473,6175,6,false,false,60748⟩]⟩,
   ⟨.face 28,[⟨474,6176,1,true,true,170⟩,⟨475,6177,6,false,false,60748⟩]⟩,
   ⟨.face 29,[⟨476,6178,6,false,false,60748⟩]⟩,
   ⟨.face 50,[⟨477,6181,6,false,false,60748⟩]⟩,
   ⟨.face 58,[⟨478,6184,6,false,false,60748⟩]⟩,
   ⟨.face 61,[⟨479,6186,5,true,true,153782⟩]⟩]

theorem match99 : passed cols frame13 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 466 14) :=
  (batch columns_checked frame13_checked match99).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60730,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60743,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60747,![0,1,2,3,5,4]⟩,⟨60749,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60729,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60744,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60748,![0,1,2,3,5,4]⟩,⟨60750,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 1,[⟨17,4968,6,false,false,60743⟩]⟩,
   ⟨.column 4,[⟨18,4971,4,false,false,60729⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 17 2) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨60746,![0,1,2,4,5,3]⟩,⟨60754,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60768,![0,1,2,4,5,3]⟩,⟨60774,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60780,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,2,4,5,3]⟩,⟨60753,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60767,![0,1,2,4,5,3]⟩,⟨60773,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60779,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 0,[⟨19,4975,5,true,false,65585⟩,⟨20,4976,6,false,false,60754⟩]⟩,
   ⟨.column 3,[⟨21,4979,6,true,true,60773⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 19 3) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def groups103 : List Group :=
  [⟨.face 16,[⟨502,6261,5,true,true,160418⟩]⟩,
   ⟨.face 34,[⟨503,6264,6,true,true,60779⟩]⟩,
   ⟨.face 49,[⟨504,6266,0,true,false,160737⟩]⟩,
   ⟨.face 51,[⟨505,6270,0,true,true,160742⟩,⟨506,6271,6,true,true,60779⟩]⟩,
   ⟨.face 56,[⟨507,6275,3,true,true,160770⟩,⟨508,6276,6,true,true,60779⟩]⟩]

theorem match103 : passed cols frame15 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 502 7) :=
  (batch columns_checked frame15_checked match103).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60518,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60729,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60781,![0,1,2,3,5,4]⟩,⟨60783,![0,1,2,3,5,4]⟩,⟨60785,![0,1,2,3,5,4]⟩,⟨60787,![0,1,2,3,5,4]⟩,⟨60789,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60730,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60782,![0,1,2,3,5,4]⟩,⟨60784,![0,1,2,3,5,4]⟩,⟨60786,![0,1,2,3,5,4]⟩,⟨60788,![0,1,2,3,5,4]⟩,⟨60790,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 3,[⟨22,4980,3,true,true,60729⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 22 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,2,4,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60733,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60782,![0,1,2,4,5,3]⟩,⟨60792,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60803,![0,1,2,3,5,4]⟩,⟨60805,![0,1,2,3,5,4]⟩,⟨60809,![0,1,2,3,5,4]⟩,⟨60811,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60734,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60781,![0,1,2,4,5,3]⟩,⟨60791,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60804,![0,1,2,3,5,4]⟩,⟨60806,![0,1,2,3,5,4]⟩,⟨60810,![0,1,2,3,5,4]⟩,⟨60812,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 3,[⟨23,4983,6,false,false,60805⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 23 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,3,4,5]⟩,⟨60832,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62085,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60831,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 5,[⟨24,4986,4,true,false,62062⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 24 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def groups109 : List Group :=
  [⟨.face 2,[⟨529,6327,4,true,false,401⟩,⟨530,6328,6,true,true,60831⟩]⟩,
   ⟨.face 3,[⟨531,6329,6,false,false,60832⟩,⟨532,6330,6,true,true,60831⟩]⟩,
   ⟨.face 11,[⟨533,6331,4,true,false,455⟩,⟨534,6332,6,true,true,60831⟩]⟩,
   ⟨.face 12,[⟨535,6335,6,true,true,60831⟩]⟩,
   ⟨.face 13,[⟨536,6338,6,true,true,60831⟩]⟩,
   ⟨.face 14,[⟨537,6339,4,false,false,89⟩,⟨538,6340,6,false,false,60832⟩,⟨539,6341,6,true,true,60831⟩]⟩,
   ⟨.face 15,[⟨540,6342,6,true,true,60831⟩]⟩,
   ⟨.face 34,[⟨541,6344,5,true,true,174610⟩]⟩,
   ⟨.face 42,[⟨542,6348,5,true,true,174658⟩,⟨543,6349,6,true,true,60831⟩]⟩,
   ⟨.face 43,[⟨544,6352,6,true,true,60831⟩]⟩,
   ⟨.face 46,[⟨545,6355,6,true,true,60831⟩]⟩]

theorem match109 : passed cols frame18 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 529 17) :=
  (batch columns_checked frame18_checked match109).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,2,5,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60538,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60785,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60832,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60845,![0,1,2,3,5,4]⟩,⟨60847,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60537,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60786,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60831,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60846,![0,1,2,3,5,4]⟩,⟨60848,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 4,[⟨25,4989,4,true,true,60785⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,2,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,3,4,5,2]⟩,⟨62188,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60838,![0,1,2,4,5,3]⟩,⟨60844,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62091,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60746,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,2,4,5,3]⟩,⟨60837,![0,1,2,4,5,3]⟩,⟨60843,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 2,[⟨26,4992,6,true,true,60837⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,2,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60562,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60763,![0,1,3,4,5,2]⟩,⟨60809,![0,1,3,4,5,2]⟩,⟨60833,![0,1,3,4,5,2]⟩,⟨60855,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60880,![0,1,2,4,5,3]⟩,⟨60884,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60887,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60561,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60764,![0,1,3,4,5,2]⟩,⟨60810,![0,1,3,4,5,2]⟩,⟨60834,![0,1,3,4,5,2]⟩,⟨60856,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60879,![0,1,2,4,5,3]⟩,⟨60883,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60888,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 3,[⟨27,4995,3,true,true,60763⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 27 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,2,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60564,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60765,![0,1,3,4,5,2]⟩,⟨60811,![0,1,3,4,5,2]⟩,⟨60835,![0,1,3,4,5,2]⟩,⟨60857,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60882,![0,1,2,4,5,3]⟩,⟨60886,![0,1,2,4,5,3]⟩,⟨60888,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60563,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60766,![0,1,3,4,5,2]⟩,⟨60812,![0,1,3,4,5,2]⟩,⟨60836,![0,1,3,4,5,2]⟩,⟨60858,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60881,![0,1,2,4,5,3]⟩,⟨60885,![0,1,2,4,5,3]⟩,⟨60887,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 3,[⟨28,4998,3,false,false,60766⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 28 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60773,![0,1,3,4,5,2]⟩,⟨62202,![0,1,3,4,5,2]⟩,⟨60843,![0,1,3,4,5,2]⟩,⟨60865,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60889,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60898,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60774,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60844,![0,1,3,4,5,2]⟩,⟨60866,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨60890,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60897,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 3,[⟨29,5001,3,false,false,60774⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 29 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def groups116 : List Group :=
  [⟨.face 50,[⟨587,6479,1,false,false,290⟩]⟩,
   ⟨.face 59,[⟨588,6481,0,true,true,190758⟩]⟩]

theorem match116 : passed cols frame23 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 587 2) :=
  (batch columns_checked frame23_checked match116).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,2,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60580,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60779,![0,1,3,4,5,2]⟩,⟨60827,![0,1,3,4,5,2]⟩,⟨60849,![0,1,3,4,5,2]⟩,⟨60871,![0,1,3,4,5,2]⟩,⟨60887,![0,1,3,4,5,2]⟩,⟨60895,![0,1,3,4,5,2]⟩,⟨60897,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60579,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60780,![0,1,3,4,5,2]⟩,⟨60828,![0,1,3,4,5,2]⟩,⟨60850,![0,1,3,4,5,2]⟩,⟨60872,![0,1,3,4,5,2]⟩,⟨60888,![0,1,3,4,5,2]⟩,⟨60896,![0,1,3,4,5,2]⟩,⟨60898,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 1,[⟨30,5004,1,false,false,60579⟩]⟩,
   ⟨.column 4,[⟨31,5011,4,false,false,60828⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 30 2) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60582,![0,2,3,4,5,1]⟩,⟨60730,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60899,![0,1,2,3,5,4]⟩,⟨60901,![0,1,2,3,5,4]⟩,⟨60903,![0,1,2,3,5,4]⟩,⟨60905,![0,1,2,3,5,4]⟩,⟨60907,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60581,![0,2,3,4,5,1]⟩,⟨60729,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60900,![0,1,2,3,5,4]⟩,⟨60902,![0,1,2,3,5,4]⟩,⟨60904,![0,1,2,3,5,4]⟩,⟨60906,![0,1,2,3,5,4]⟩,⟨60908,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 2,[⟨32,5012,6,true,true,60902⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 32 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![0,3,4,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60586,![0,2,3,4,5,1]⟩,⟨60736,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60902,![0,1,2,4,5,3]⟩,⟨60912,![0,1,2,4,5,3]⟩,⟨60920,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60927,![0,1,2,3,5,4]⟩,⟨60929,![0,1,2,3,5,4]⟩,⟨60931,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60585,![0,2,3,4,5,1]⟩,⟨60735,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60901,![0,1,2,4,5,3]⟩,⟨60911,![0,1,2,4,5,3]⟩,⟨60919,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60928,![0,1,2,3,5,4]⟩,⟨60930,![0,1,2,3,5,4]⟩,⟨60932,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 5,[⟨33,5015,5,true,true,60902⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 33 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62113,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60940,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩,⟨60939,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 5,[⟨34,5018,4,false,true,62062⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 34 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def groups121 : List Group :=
  [⟨.face 7,[⟨598,6501,6,false,false,60940⟩]⟩,
   ⟨.face 14,[⟨599,6502,6,false,false,60940⟩]⟩,
   ⟨.face 15,[⟨600,6503,6,false,false,60940⟩]⟩]

theorem match121 : passed cols frame27 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 598 3) :=
  (batch columns_checked frame27_checked match121).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨60768,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60947,![0,1,3,4,5,2]⟩,⟨60969,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨60996,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61002,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60767,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62230,![0,1,3,4,5,2]⟩,⟨60948,![0,1,3,4,5,2]⟩,⟨60970,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60995,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61001,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 2,[⟨35,5021,2,false,false,60767⟩]⟩,
   ⟨.column 3,[⟨36,5026,6,false,false,60996⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 35 2) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![0,4,7,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60806,![0,2,3,4,5,1]⟩,⟨60922,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61007,![0,1,3,4,5,2]⟩,⟨61027,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61046,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61055,![0,1,2,3,5,4]⟩,⟨61057,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60805,![0,2,3,4,5,1]⟩,⟨60921,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61008,![0,1,3,4,5,2]⟩,⟨61028,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61045,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61056,![0,1,2,3,5,4]⟩,⟨61058,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 5,[⟨37,5029,6,true,true,61058⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 37 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![0,4,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60656,![0,2,3,4,5,1]⟩,⟨60822,![0,2,3,4,5,1]⟩,⟨60932,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61017,![0,1,3,4,5,2]⟩,⟨61037,![0,1,3,4,5,2]⟩,⟨61051,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61064,![0,1,2,4,5,3]⟩,⟨61066,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60655,![0,2,3,4,5,1]⟩,⟨60821,![0,2,3,4,5,1]⟩,⟨60931,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61018,![0,1,3,4,5,2]⟩,⟨61038,![0,1,3,4,5,2]⟩,⟨61052,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61063,![0,1,2,4,5,3]⟩,⟨61065,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 2,[⟨38,5034,2,false,false,60821⟩]⟩,
   ⟨.column 3,[⟨39,5039,3,false,false,60931⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 38 2) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,3,4,5]⟩,⟨61070,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62142,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61069,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 5,[⟨40,5042,4,true,false,62062⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 40 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def groups132 : List Group :=
  [⟨.face 1,[⟨629,6575,6,true,true,61069⟩]⟩,
   ⟨.face 2,[⟨630,6576,4,false,false,17⟩]⟩,
   ⟨.face 3,[⟨631,6577,6,true,true,61069⟩]⟩,
   ⟨.face 7,[⟨632,6578,6,true,true,61069⟩]⟩,
   ⟨.face 10,[⟨633,6579,4,false,false,65⟩]⟩,
   ⟨.face 11,[⟨634,6580,4,false,false,71⟩,⟨635,6581,6,true,true,61069⟩]⟩,
   ⟨.face 15,[⟨636,6582,6,true,true,61069⟩]⟩,
   ⟨.face 58,[⟨637,6584,5,false,true,232867⟩]⟩]

theorem match132 : passed cols frame31 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 629 9) :=
  (batch columns_checked frame31_checked match132).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![0,5,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60682,![0,2,3,4,5,1]⟩,⟨60848,![0,2,3,4,5,1]⟩,⟨60958,![0,2,3,4,5,1]⟩,⟨61022,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61077,![0,1,3,4,5,2]⟩,⟨61085,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61090,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60681,![0,2,3,4,5,1]⟩,⟨60847,![0,2,3,4,5,1]⟩,⟨60957,![0,2,3,4,5,1]⟩,⟨61021,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61078,![0,1,3,4,5,2]⟩,⟨61086,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61089,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 1,[⟨41,5045,6,false,false,61077⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 41 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![0,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62156,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61103,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61108,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61104,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61107,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 4,[⟨42,5048,6,true,true,61104⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 42 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def groups139 : List Group :=
  [⟨.face 60,[⟨662,6649,4,false,false,243108⟩]⟩]

theorem match139 : passed cols frame33 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 662 1) :=
  (batch columns_checked frame33_checked match139).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover7, ``cover8, ``cover9, ``cover88, ``cover10, ``cover89, ``cover11, ``cover12, ``cover13, ``cover99, ``cover14, ``cover15, ``cover103, ``cover16, ``cover17, ``cover18, ``cover109, ``cover19, ``cover20, ``cover21, ``cover22, ``cover23, ``cover116, ``cover24, ``cover25, ``cover26, ``cover27, ``cover121, ``cover28, ``cover29, ``cover30, ``cover31, ``cover132, ``cover32, ``cover33, ``cover139] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame34 : Frame :=
  ⟨![0,7,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60718,![0,2,3,4,5,1]⟩,⟨60886,![0,2,3,4,5,1]⟩,⟨60992,![0,2,3,4,5,1]⟩,⟨61058,![0,2,3,4,5,1]⟩,⟨61078,![0,2,3,4,5,1]⟩,⟨61100,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61115,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61120,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60717,![0,2,3,4,5,1]⟩,⟨60885,![0,2,3,4,5,1]⟩,⟨60991,![0,2,3,4,5,1]⟩,⟨61057,![0,2,3,4,5,1]⟩,⟨61077,![0,2,3,4,5,1]⟩,⟨61099,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61116,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61119,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 4,[⟨43,5055,4,true,true,61058⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 43 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60890,![0,2,3,4,5,1]⟩,⟨60996,![0,2,3,4,5,1]⟩,⟨62260,![0,2,3,4,5,1]⟩,⟨61082,![0,2,3,4,5,1]⟩,⟨61104,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61122,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60889,![0,2,3,4,5,1]⟩,⟨60995,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61081,![0,2,3,4,5,1]⟩,⟨61103,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61121,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 0,[⟨44,5058,6,false,false,61104⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 44 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def groups143 : List Group :=
  [⟨.face 44,[⟨669,6672,6,true,true,61121⟩]⟩,
   ⟨.face 52,[⟨670,6675,6,true,true,61121⟩]⟩,
   ⟨.face 63,[⟨671,6678,1,false,false,368⟩]⟩]

theorem match143 : passed cols frame35 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 669 3) :=
  (batch columns_checked frame35_checked match143).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61142,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62279,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,2,3,4,5]⟩,⟨61141,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 5,[⟨45,5061,0,false,false,62269⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 45 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def groups149 : List Group :=
  [⟨.face 20,[⟨702,6750,6,true,true,61141⟩]⟩,
   ⟨.face 24,[⟨703,6751,0,true,false,529⟩,⟨704,6752,6,true,true,61141⟩]⟩,
   ⟨.face 28,[⟨705,6753,6,true,true,61141⟩]⟩,
   ⟨.face 57,[⟨706,6756,6,true,true,61141⟩]⟩,
   ⟨.face 63,[⟨707,6761,0,false,false,373⟩]⟩]

theorem match149 : passed cols frame36 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 702 6) :=
  (batch columns_checked frame36_checked match149).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![1,2,3,5,12],
   fun i b => (if b then ![⟨60503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61137,![0,1,2,3,5,4]⟩,⟨61139,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61141,![0,1,2,3,5,4]⟩,⟨61143,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61123,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61138,![0,1,2,3,5,4]⟩,⟨61140,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61142,![0,1,2,3,5,4]⟩,⟨61144,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 0,[⟨46,5062,6,true,true,61138⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 46 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨61160,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61174,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,4,5,3]⟩,⟨62281,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61159,![0,1,2,4,5,3]⟩,⟨62294,![0,1,2,4,5,3]⟩,⟨62295,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61173,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 1,[⟨47,5065,6,false,false,61160⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 47 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def groups153 : List Group :=
  [⟨.face 33,[⟨719,6812,4,false,false,261316⟩]⟩,
   ⟨.face 44,[⟨720,6819,6,false,false,61174⟩]⟩,
   ⟨.face 50,[⟨721,6822,6,false,false,61174⟩]⟩,
   ⟨.face 51,[⟨722,6825,0,true,true,301⟩]⟩,
   ⟨.face 56,[⟨723,6828,0,false,true,721⟩,⟨724,6829,6,false,false,61174⟩]⟩,
   ⟨.face 57,[⟨725,6832,0,false,true,721⟩,⟨726,6833,6,false,false,61174⟩]⟩,
   ⟨.face 60,[⟨727,6838,6,false,false,61174⟩]⟩]

theorem match153 : passed cols frame38 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 719 9) :=
  (batch columns_checked frame38_checked match153).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![1,2,9,11,12],
   fun i b => (if b then ![⟨60577,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61171,![0,1,3,4,5,2]⟩,⟨61215,![0,1,3,4,5,2]⟩,⟨61245,![0,1,3,4,5,2]⟩,⟨61273,![0,1,3,4,5,2]⟩,⟨61293,![0,1,3,4,5,2]⟩,⟨61301,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61306,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60578,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61172,![0,1,3,4,5,2]⟩,⟨61216,![0,1,3,4,5,2]⟩,⟨61246,![0,1,3,4,5,2]⟩,⟨61274,![0,1,3,4,5,2]⟩,⟨61294,![0,1,3,4,5,2]⟩,⟨61302,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61305,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 0,[⟨48,5068,0,false,false,60578⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 48 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![1,8,9,11,12],
   fun i b => (if b then ![⟨60723,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61302,![0,2,3,4,5,1]⟩,⟨61408,![0,2,3,4,5,1]⟩,⟨61458,![0,2,3,4,5,1]⟩,⟨61502,![0,2,3,4,5,1]⟩,⟨61526,![0,2,3,4,5,1]⟩,⟨61536,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61542,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60724,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61301,![0,2,3,4,5,1]⟩,⟨61407,![0,2,3,4,5,1]⟩,⟨61457,![0,2,3,4,5,1]⟩,⟨61501,![0,2,3,4,5,1]⟩,⟨61525,![0,2,3,4,5,1]⟩,⟨61535,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61541,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 0,[⟨49,5071,0,false,false,60724⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 49 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![2,3,5,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62278,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61583,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 4,[⟨50,5074,6,false,false,61583⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 50 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,1,2,3,4,5]⟩,⟨61590,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62279,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62380,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 5,[⟨51,5079,0,true,true,62269⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 51 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def groups189 : List Group :=
  [⟨.face 22,[⟨816,7097,6,false,false,61590⟩]⟩,
   ⟨.face 26,[⟨817,7098,0,false,true,541⟩,⟨818,7099,6,false,false,61590⟩]⟩,
   ⟨.face 30,[⟨819,7100,6,false,false,61590⟩]⟩,
   ⟨.face 50,[⟨820,7103,0,false,true,685⟩,⟨821,7104,6,false,false,61590⟩]⟩,
   ⟨.face 58,[⟨822,7107,0,false,true,733⟩]⟩,
   ⟨.face 63,[⟨823,7110,0,true,true,373⟩]⟩]

theorem match189 : passed cols frame42 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 816 8) :=
  (batch columns_checked frame42_checked match189).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,3,5,10,11],
   fun i b => (if b then ![⟨60745,![1,2,3,4,5,0]⟩,⟨62281,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,1,2,4,5,3]⟩,⟨62398,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61594,![0,1,2,3,4,5]⟩]
        else ![⟨60746,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61583,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61593,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 0,[⟨52,5080,6,false,false,61584⟩,⟨53,5081,6,true,true,61583⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 52 2) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def groups191 : List Group :=
  [⟨.face 51,[⟨827,7126,0,false,false,367192⟩]⟩,
   ⟨.face 61,[⟨828,7132,1,true,true,367278⟩,⟨829,7133,6,true,true,61593⟩]⟩,
   ⟨.face 63,[⟨830,7139,0,true,true,367290⟩,⟨831,7140,6,true,true,61593⟩]⟩]

theorem match191 : passed cols frame43 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 827 5) :=
  (batch columns_checked frame43_checked match191).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨60753,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,3,4,5,2]⟩,⟨61583,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61604,![0,1,2,4,5,3]⟩,⟨61610,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61616,![0,1,2,3,4,5]⟩]
        else ![⟨60754,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61603,![0,1,2,4,5,3]⟩,⟨61609,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 2,[⟨54,5084,6,true,true,61603⟩]⟩,
   ⟨.column 3,[⟨55,5087,6,true,true,61609⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 54 2) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def groups195 : List Group :=
  [⟨.face 63,[⟨839,7171,1,false,false,368⟩]⟩]

theorem match195 : passed cols frame44 groups195 = true := by decide +kernel

theorem cover195 : Covers (List.range' 839 1) :=
  (batch columns_checked frame44_checked match195).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![2,3,9,10,11],
   fun i b => (if b then ![⟨60773,![1,2,3,4,5,0]⟩,⟨62295,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61609,![0,1,3,4,5,2]⟩,⟨62404,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61630,![0,1,2,3,4,5]⟩]
        else ![⟨60774,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61610,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61629,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 0,[⟨56,5088,6,true,true,61610⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 56 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![2,3,10,11,12],
   fun i b => (if b then ![⟨60779,![1,2,3,4,5,0]⟩,⟨61173,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61579,![0,1,3,4,5,2]⟩,⟨61593,![0,1,3,4,5,2]⟩,⟨61615,![0,1,3,4,5,2]⟩,⟨61625,![0,1,3,4,5,2]⟩,⟨61627,![0,1,3,4,5,2]⟩,⟨61629,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60780,![1,2,3,4,5,0]⟩,⟨61174,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61580,![0,1,3,4,5,2]⟩,⟨61594,![0,1,3,4,5,2]⟩,⟨61616,![0,1,3,4,5,2]⟩,⟨61626,![0,1,3,4,5,2]⟩,⟨61628,![0,1,3,4,5,2]⟩,⟨61630,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 0,[⟨57,5093,0,true,true,60779⟩,⟨58,5094,5,true,false,80209⟩]⟩,
   ⟨.column 1,[⟨59,5097,1,false,false,61174⟩]⟩,
   ⟨.column 5,[⟨60,5103,4,true,false,80245⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 57 4) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![2,4,5,11,12],
   fun i b => (if b then ![⟨60789,![1,2,3,4,5,0]⟩,⟨61185,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61550,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61640,![0,1,2,4,5,3]⟩,⟨61650,![0,1,2,4,5,3]⟩,⟨61654,![0,1,2,4,5,3]⟩,⟨61658,![0,1,2,4,5,3]⟩,⟨61660,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60790,![1,2,3,4,5,0]⟩,⟨61186,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61549,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61639,![0,1,2,4,5,3]⟩,⟨61649,![0,1,2,4,5,3]⟩,⟨61653,![0,1,2,4,5,3]⟩,⟨61657,![0,1,2,4,5,3]⟩,⟨61659,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.column 3,[⟨61,5104,6,false,false,61658⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 61 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![2,4,9,11,12],
   fun i b => (if b then ![⟨60825,![1,2,3,4,5,0]⟩,⟨61215,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61578,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61657,![0,1,3,4,5,2]⟩,⟨61685,![0,1,3,4,5,2]⟩,⟨61705,![0,1,3,4,5,2]⟩,⟨61713,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61718,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60826,![1,2,3,4,5,0]⟩,⟨61216,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61577,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61658,![0,1,3,4,5,2]⟩,⟨61686,![0,1,3,4,5,2]⟩,⟨61706,![0,1,3,4,5,2]⟩,⟨61714,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61717,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.column 0,[⟨62,5107,0,false,false,60826⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 62 1) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61734,![0,1,2,3,4,5]⟩,⟨61736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩,⟨61735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.column 5,[⟨63,5110,6,true,true,61733⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 63 1) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def groups204 : List Group :=
  [⟨.face 16,[⟨871,7241,1,false,false,98⟩]⟩,
   ⟨.face 24,[⟨872,7242,6,true,true,61735⟩]⟩,
   ⟨.face 29,[⟨873,7243,6,true,true,61735⟩]⟩]

theorem match204 : passed cols frame49 groups204 = true := by decide +kernel

theorem cover204 : Covers (List.range' 871 3) :=
  (batch columns_checked frame49_checked match204).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![2,5,7,11,12],
   fun i b => (if b then ![⟨60835,![1,2,3,4,5,0]⟩,⟨61237,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61592,![0,2,3,4,5,1]⟩,⟨61650,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61725,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61744,![0,1,2,4,5,3]⟩,⟨61748,![0,1,2,4,5,3]⟩,⟨61750,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60836,![1,2,3,4,5,0]⟩,⟨61238,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61591,![0,2,3,4,5,1]⟩,⟨61649,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61726,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61743,![0,1,2,4,5,3]⟩,⟨61747,![0,1,2,4,5,3]⟩,⟨61749,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.column 3,[⟨64,5111,6,false,false,61748⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 64 1) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨60865,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61610,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61734,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61771,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61780,![0,1,2,3,4,5]⟩]
        else ![⟨60866,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61609,![0,2,3,4,5,1]⟩,⟨62423,![0,2,3,4,5,1]⟩,⟨61733,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61772,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61779,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.column 0,[⟨65,5113,5,false,true,83139⟩]⟩,
   ⟨.column 3,[⟨66,5116,3,false,false,61609⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 65 2) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![2,7,9,11,12],
   fun i b => (if b then ![⟨60885,![1,2,3,4,5,0]⟩,⟨61293,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61624,![0,2,3,4,5,1]⟩,⟨61706,![0,2,3,4,5,1]⟩,⟨61748,![0,2,3,4,5,1]⟩,⟨61768,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61785,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61790,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60886,![1,2,3,4,5,0]⟩,⟨61294,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61623,![0,2,3,4,5,1]⟩,⟨61705,![0,2,3,4,5,1]⟩,⟨61747,![0,2,3,4,5,1]⟩,⟨61767,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61786,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61789,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.column 0,[⟨67,5119,0,true,true,60885⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 67 1) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![2,7,10,11,12],
   fun i b => (if b then ![⟨60887,![1,2,3,4,5,0]⟩,⟨61295,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61626,![0,2,3,4,5,1]⟩,⟨61708,![0,2,3,4,5,1]⟩,⟨61750,![0,2,3,4,5,1]⟩,⟨61770,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61787,![0,1,3,4,5,2]⟩,⟨61789,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60888,![1,2,3,4,5,0]⟩,⟨61296,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61625,![0,2,3,4,5,1]⟩,⟨61707,![0,2,3,4,5,1]⟩,⟨61749,![0,2,3,4,5,1]⟩,⟨61769,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61788,![0,1,3,4,5,2]⟩,⟨61790,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.column 0,[⟨68,5122,6,true,true,61769⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 68 1) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![2,9,10,11,12],
   fun i b => (if b then ![⟨60897,![1,2,3,4,5,0]⟩,⟨61305,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61630,![0,2,3,4,5,1]⟩,⟨61718,![0,2,3,4,5,1]⟩,⟨61754,![0,2,3,4,5,1]⟩,⟨61780,![0,2,3,4,5,1]⟩,⟨61790,![0,2,3,4,5,1]⟩,⟨61792,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60898,![1,2,3,4,5,0]⟩,⟨61306,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61629,![0,2,3,4,5,1]⟩,⟨61717,![0,2,3,4,5,1]⟩,⟨61753,![0,2,3,4,5,1]⟩,⟨61779,![0,2,3,4,5,1]⟩,⟨61789,![0,2,3,4,5,1]⟩,⟨61791,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.column 0,[⟨69,5125,0,true,true,60897⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 69 1) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![4,6,7,9,12],
   fun i b => (if b then ![⟨61027,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61665,![1,2,3,4,5,0]⟩,⟨61823,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61936,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61978,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61987,![0,1,2,3,5,4]⟩,⟨61989,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨61028,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61666,![1,2,3,4,5,0]⟩,⟨61824,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61935,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61977,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61988,![0,1,2,3,5,4]⟩,⟨61990,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.column 3,[⟨70,5130,3,false,false,61824⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 70 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![7,9,10,11,12],
   fun i b => (if b then ![⟨61119,![1,2,3,4,5,0]⟩,⟨61539,![1,2,3,4,5,0]⟩,⟨61789,![1,2,3,4,5,0]⟩,⟨61929,![1,2,3,4,5,0]⟩,⟨62009,![1,2,3,4,5,0]⟩,⟨62041,![1,2,3,4,5,0]⟩,⟨62051,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62056,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61120,![1,2,3,4,5,0]⟩,⟨61540,![1,2,3,4,5,0]⟩,⟨61790,![1,2,3,4,5,0]⟩,⟨61930,![1,2,3,4,5,0]⟩,⟨62010,![1,2,3,4,5,0]⟩,⟨62042,![1,2,3,4,5,0]⟩,⟨62052,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62055,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.column 0,[⟨71,5133,6,true,true,62052⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 71 1) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,3,4,5]⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 1,[⟨98,5213,4,true,true,11⟩]⟩,
   ⟨.face 4,[⟨99,5214,4,true,true,29⟩]⟩,
   ⟨.face 8,[⟨100,5215,4,false,true,437⟩,⟨101,5216,4,true,true,53⟩]⟩,
   ⟨.face 9,[⟨102,5217,4,true,true,59⟩]⟩,
   ⟨.face 10,[⟨103,5220,4,true,true,65⟩]⟩,
   ⟨.face 11,[⟨104,5223,4,true,true,71⟩]⟩,
   ⟨.face 12,[⟨105,5224,4,false,true,461⟩,⟨106,5225,4,true,true,77⟩,⟨107,5226,6,false,false,60504⟩]⟩,
   ⟨.face 13,[⟨108,5227,4,true,true,83⟩]⟩,
   ⟨.face 33,[⟨109,5230,4,true,true,203⟩]⟩,
   ⟨.face 37,[⟨110,5233,4,true,true,227⟩]⟩,
   ⟨.face 41,[⟨111,5236,4,true,true,251⟩]⟩,
   ⟨.face 44,[⟨112,5240,4,true,true,269⟩]⟩,
   ⟨.face 45,[⟨113,5243,6,false,false,60504⟩]⟩,
   ⟨.face 57,[⟨114,5246,6,false,false,60504⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 98 17) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62064,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62068,![0,1,2,3,5,4]⟩,⟨62070,![0,1,2,3,5,4]⟩,⟨62072,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 18,[⟨115,5251,1,true,false,94341⟩,⟨116,5252,6,true,true,60513⟩]⟩,
   ⟨.face 50,[⟨117,5255,6,true,true,60513⟩]⟩,
   ⟨.face 56,[⟨118,5258,5,false,false,150⟩,⟨119,5259,6,false,false,60514⟩]⟩,
   ⟨.face 60,[⟨120,5264,5,false,false,174⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 115 6) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62062,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,2,3,5,4]⟩,⟨62073,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62065,![0,1,2,3,5,4]⟩,⟨62069,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 33,[⟨121,5267,6,false,false,60516⟩]⟩,
   ⟨.face 34,[⟨122,5270,6,false,false,60516⟩]⟩,
   ⟨.face 40,[⟨123,5275,4,true,true,245⟩,⟨124,5276,6,false,false,60516⟩]⟩,
   ⟨.face 44,[⟨125,5281,4,true,true,269⟩]⟩,
   ⟨.face 49,[⟨126,5284,6,false,false,60516⟩]⟩,
   ⟨.face 50,[⟨127,5287,6,true,true,60515⟩]⟩,
   ⟨.face 56,[⟨128,5292,4,true,true,245⟩,⟨129,5293,6,false,false,60516⟩]⟩,
   ⟨.face 60,[⟨130,5298,4,true,true,269⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 121 10) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62075,![0,1,2,3,4,5]⟩,⟨62076,![0,1,2,3,4,5]⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62074,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 1,[⟨131,5299,3,false,false,10⟩,⟨132,5300,6,true,true,60517⟩]⟩,
   ⟨.face 2,[⟨133,5301,3,false,false,16⟩,⟨134,5302,6,true,true,60517⟩]⟩,
   ⟨.face 3,[⟨135,5303,3,false,false,22⟩,⟨136,5304,6,true,true,60517⟩]⟩,
   ⟨.face 16,[⟨137,5307,6,true,true,60517⟩]⟩,
   ⟨.face 18,[⟨138,5310,6,true,true,60517⟩]⟩,
   ⟨.face 19,[⟨139,5313,6,true,true,60517⟩]⟩,
   ⟨.face 32,[⟨140,5316,6,true,true,60517⟩]⟩,
   ⟨.face 33,[⟨141,5319,6,true,true,60517⟩]⟩,
   ⟨.face 34,[⟨142,5324,3,false,false,208⟩,⟨143,5325,6,true,true,60517⟩]⟩,
   ⟨.face 35,[⟨144,5328,6,true,true,60517⟩]⟩,
   ⟨.face 40,[⟨145,5331,6,true,true,60517⟩]⟩,
   ⟨.face 41,[⟨146,5334,3,false,false,202⟩]⟩,
   ⟨.face 42,[⟨147,5338,3,false,false,208⟩]⟩,
   ⟨.face 48,[⟨148,5343,6,true,true,60517⟩]⟩,
   ⟨.face 49,[⟨149,5348,6,true,true,60517⟩]⟩,
   ⟨.face 50,[⟨150,5353,6,true,true,60517⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 131 20) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover34, ``cover35, ``cover143, ``cover36, ``cover149, ``cover37, ``cover38, ``cover153, ``cover39, ``cover40, ``cover41, ``cover42, ``cover189, ``cover43, ``cover191, ``cover44, ``cover195, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover204, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover58, ``cover59, ``cover60, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame62 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62083,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 0,[⟨151,5356,5,true,true,6⟩]⟩,
   ⟨.face 2,[⟨152,5359,5,true,true,18⟩]⟩,
   ⟨.face 9,[⟨153,5362,5,false,true,444⟩,⟨154,5363,6,false,false,60526⟩]⟩,
   ⟨.face 10,[⟨155,5364,5,false,true,450⟩,⟨156,5365,5,true,true,66⟩,⟨157,5366,6,false,false,60526⟩]⟩,
   ⟨.face 11,[⟨158,5369,5,false,true,456⟩,⟨159,5370,6,false,false,60526⟩]⟩,
   ⟨.face 24,[⟨160,5375,5,true,true,150⟩,⟨161,5376,6,false,false,60526⟩]⟩,
   ⟨.face 25,[⟨162,5381,6,false,false,60526⟩]⟩,
   ⟨.face 26,[⟨163,5384,5,false,true,546⟩]⟩,
   ⟨.face 32,[⟨164,5387,5,true,true,6⟩]⟩,
   ⟨.face 50,[⟨165,5392,5,true,true,114⟩]⟩,
   ⟨.face 56,[⟨166,5395,5,true,true,150⟩,⟨167,5396,6,true,true,60525⟩]⟩,
   ⟨.face 58,[⟨168,5401,5,true,true,162⟩,⟨169,5402,6,false,false,60526⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 151 19) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,2,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62079,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60528,![0,1,2,3,4,5]⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62075,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,2,3,5,4]⟩,⟨62083,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60527,![0,1,2,3,4,5]⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 16,[⟨170,5406,3,false,false,97920⟩]⟩,
   ⟨.face 18,[⟨171,5411,6,true,true,60529⟩]⟩]

theorem match63 : passed cols frame63 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 170 2) :=
  (batch columns_checked frame63_checked match63).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62076,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62082,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 2,[⟨172,5414,3,false,false,16⟩]⟩,
   ⟨.face 33,[⟨173,5417,6,true,true,60531⟩]⟩,
   ⟨.face 34,[⟨174,5418,3,false,false,208⟩,⟨175,5419,3,true,false,592⟩,⟨176,5420,6,false,false,60532⟩,⟨177,5421,6,true,true,60531⟩]⟩,
   ⟨.face 38,[⟨178,5424,6,true,true,60531⟩]⟩,
   ⟨.face 41,[⟨179,5427,6,true,true,60531⟩]⟩,
   ⟨.face 43,[⟨180,5430,6,true,true,60531⟩]⟩,
   ⟨.face 44,[⟨181,5433,3,false,false,220⟩,⟨182,5434,6,false,false,60532⟩]⟩,
   ⟨.face 46,[⟨183,5437,3,false,false,232⟩]⟩,
   ⟨.face 50,[⟨184,5439,4,true,true,98894⟩]⟩,
   ⟨.face 56,[⟨185,5442,6,true,true,60531⟩]⟩]

theorem match64 : passed cols frame64 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 172 14) :=
  (batch columns_checked frame64_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62076,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60542,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,5,4]⟩,⟨62089,![0,1,2,3,5,4]⟩,⟨62090,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60541,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 48,[⟨199,5485,4,true,true,101510⟩]⟩,
   ⟨.face 49,[⟨200,5489,4,true,true,101518⟩]⟩,
   ⟨.face 57,[⟨201,5494,6,false,false,60542⟩]⟩]

theorem match66 : passed cols frame65 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 199 3) :=
  (batch columns_checked frame65_checked match66).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62072,![0,1,2,4,5,3]⟩,⟨62083,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62098,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62103,![0,1,2,4,5,3]⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 8,[⟨202,5497,5,false,false,54⟩]⟩,
   ⟨.face 25,[⟨203,5500,5,true,false,540⟩,⟨204,5501,6,true,true,60575⟩]⟩,
   ⟨.face 26,[⟨205,5504,6,true,true,60575⟩]⟩,
   ⟨.face 40,[⟨206,5507,5,true,false,438⟩,⟨207,5508,6,true,true,60575⟩]⟩,
   ⟨.face 48,[⟨208,5511,6,true,true,60575⟩]⟩,
   ⟨.face 50,[⟨209,5516,5,false,false,114⟩,⟨210,5517,6,false,false,60576⟩]⟩,
   ⟨.face 58,[⟨211,5522,5,false,false,162⟩,⟨212,5523,6,true,true,60575⟩]⟩]

theorem match67 : passed cols frame66 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 202 11) :=
  (batch columns_checked frame66_checked match67).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62090,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62099,![0,1,2,4,5,3]⟩,⟨62104,![0,1,2,4,5,3]⟩,⟨60567,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 9,[⟨213,5528,6,false,false,60578⟩]⟩,
   ⟨.face 32,[⟨214,5531,6,false,false,60578⟩]⟩,
   ⟨.face 41,[⟨215,5534,6,false,false,60578⟩]⟩,
   ⟨.face 42,[⟨216,5537,6,false,false,60578⟩]⟩,
   ⟨.face 48,[⟨217,5542,4,false,true,581⟩,⟨218,5543,4,true,true,197⟩,⟨219,5544,6,false,false,60578⟩]⟩,
   ⟨.face 57,[⟨220,5547,6,false,false,60578⟩]⟩,
   ⟨.face 58,[⟨221,5550,4,true,true,257⟩]⟩]

theorem match68 : passed cols frame67 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 213 9) :=
  (batch columns_checked frame67_checked match68).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60528,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62100,![0,1,2,4,5,3]⟩,⟨60560,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60527,![0,1,2,4,5,3]⟩,⟨62091,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60559,![0,1,2,4,5,3]⟩,⟨62105,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 24,[⟨222,5553,6,true,true,60579⟩]⟩,
   ⟨.face 49,[⟨223,5556,6,true,true,60579⟩]⟩,
   ⟨.face 50,[⟨224,5558,1,true,true,112102⟩]⟩,
   ⟨.face 52,[⟨225,5561,3,true,false,700⟩,⟨226,5562,6,true,true,60579⟩]⟩,
   ⟨.face 58,[⟨227,5565,6,true,true,60579⟩]⟩,
   ⟨.face 60,[⟨228,5568,3,false,false,316⟩,⟨229,5569,6,false,false,60580⟩]⟩]

theorem match69 : passed cols frame68 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 222 8) :=
  (batch columns_checked frame68_checked match69).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 2,[⟨230,5570,2,true,true,15⟩]⟩,
   ⟨.face 3,[⟨231,5571,2,true,true,21⟩]⟩,
   ⟨.face 10,[⟨232,5574,2,true,true,63⟩]⟩,
   ⟨.face 11,[⟨233,5577,2,true,true,69⟩]⟩,
   ⟨.face 16,[⟨234,5578,2,true,true,99⟩]⟩,
   ⟨.face 17,[⟨235,5579,2,true,true,105⟩]⟩,
   ⟨.face 18,[⟨236,5580,2,true,true,111⟩]⟩,
   ⟨.face 19,[⟨237,5581,2,true,true,117⟩]⟩,
   ⟨.face 25,[⟨238,5584,2,true,true,153⟩]⟩,
   ⟨.face 26,[⟨239,5587,2,true,true,159⟩]⟩,
   ⟨.face 27,[⟨240,5590,2,true,true,165⟩]⟩,
   ⟨.face 32,[⟨241,5591,2,true,true,195⟩]⟩,
   ⟨.face 34,[⟨242,5592,2,true,true,207⟩,⟨243,5593,6,false,false,60582⟩]⟩,
   ⟨.face 35,[⟨244,5594,2,true,true,213⟩]⟩,
   ⟨.face 41,[⟨245,5597,2,true,true,249⟩]⟩,
   ⟨.face 42,[⟨246,5600,2,true,true,255⟩]⟩,
   ⟨.face 45,[⟨247,5603,2,true,true,249⟩]⟩,
   ⟨.face 48,[⟨248,5604,2,true,true,291⟩,⟨249,5605,6,false,false,60582⟩]⟩,
   ⟨.face 49,[⟨250,5606,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨251,5607,2,true,true,303⟩]⟩,
   ⟨.face 51,[⟨252,5608,2,true,true,309⟩]⟩,
   ⟨.face 56,[⟨253,5611,2,true,true,339⟩]⟩,
   ⟨.face 57,[⟨254,5614,2,true,true,345⟩]⟩,
   ⟨.face 58,[⟨255,5617,2,true,true,351⟩]⟩,
   ⟨.face 59,[⟨256,5620,2,true,true,357⟩]⟩,
   ⟨.face 60,[⟨257,5623,2,true,true,339⟩]⟩]

theorem match70 : passed cols frame69 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 230 28) :=
  (batch columns_checked frame69_checked match70).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,4,5]⟩,⟨62110,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 6,[⟨258,5624,5,false,false,42⟩,⟨259,5625,6,true,true,60585⟩]⟩,
   ⟨.face 12,[⟨260,5628,6,true,true,60585⟩]⟩,
   ⟨.face 14,[⟨261,5631,6,true,true,60585⟩]⟩,
   ⟨.face 46,[⟨262,5634,5,false,false,90⟩]⟩,
   ⟨.face 54,[⟨263,5637,6,true,true,60585⟩]⟩,
   ⟨.face 55,[⟨264,5642,5,false,false,144⟩]⟩,
   ⟨.face 60,[⟨265,5647,5,false,false,174⟩]⟩]

theorem match71 : passed cols frame70 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 258 8) :=
  (batch columns_checked frame70_checked match71).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,3,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62111,![0,1,2,3,4,5]⟩,⟨62112,![0,1,2,3,4,5]⟩,⟨60588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 9,[⟨266,5654,6,false,false,60588⟩]⟩,
   ⟨.face 10,[⟨267,5659,6,false,false,60588⟩]⟩,
   ⟨.face 44,[⟨268,5664,6,false,false,60588⟩]⟩,
   ⟨.face 56,[⟨269,5672,5,true,true,113882⟩,⟨270,5673,6,true,true,60587⟩]⟩,
   ⟨.face 58,[⟨271,5679,5,true,true,113910⟩]⟩,
   ⟨.face 60,[⟨272,5685,5,true,true,113938⟩]⟩,
   ⟨.face 62,[⟨273,5691,5,true,true,113966⟩]⟩]

theorem match72 : passed cols frame71 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 266 8) :=
  (batch columns_checked frame71_checked match72).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 43,[⟨274,5694,2,true,true,261⟩]⟩,
   ⟨.face 48,[⟨275,5695,6,false,false,60592⟩]⟩,
   ⟨.face 59,[⟨276,5698,2,true,true,357⟩]⟩]

theorem match73 : passed cols frame72 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 274 3) :=
  (batch columns_checked frame72_checked match73).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60596,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,2,3,4,5]⟩,⟨60595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 9,[⟨277,5699,6,false,false,60596⟩]⟩]

theorem match74 : passed cols frame73 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 277 1) :=
  (batch columns_checked frame73_checked match74).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60600,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 48,[⟨278,5700,6,true,true,60599⟩]⟩,
   ⟨.face 59,[⟨279,5703,2,false,false,357⟩]⟩]

theorem match75 : passed cols frame74 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 278 2) :=
  (batch columns_checked frame74_checked match75).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62125,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62129,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60624,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62110,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62120,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60623,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 22,[⟨280,5706,6,false,false,60624⟩]⟩,
   ⟨.face 54,[⟨281,5709,6,false,false,60624⟩]⟩,
   ⟨.face 60,[⟨282,5712,5,true,true,174⟩]⟩]

theorem match76 : passed cols frame75 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 280 3) :=
  (batch columns_checked frame75_checked match76).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,4,5,3]⟩,⟨62126,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62115,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 38,[⟨283,5715,6,true,true,60625⟩]⟩,
   ⟨.face 44,[⟨284,5718,6,true,true,60625⟩]⟩,
   ⟨.face 54,[⟨285,5721,6,true,true,60625⟩]⟩]

theorem match77 : passed cols frame76 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 283 3) :=
  (batch columns_checked frame76_checked match77).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 0,[⟨286,5722,2,true,true,3⟩,⟨287,5723,6,false,false,60632⟩]⟩,
   ⟨.face 1,[⟨288,5724,2,true,true,9⟩]⟩,
   ⟨.face 16,[⟨289,5725,2,true,true,99⟩]⟩,
   ⟨.face 18,[⟨290,5726,2,true,true,111⟩]⟩,
   ⟨.face 32,[⟨291,5727,2,true,true,195⟩]⟩,
   ⟨.face 33,[⟨292,5728,2,true,true,201⟩]⟩,
   ⟨.face 34,[⟨293,5729,2,true,true,207⟩]⟩,
   ⟨.face 35,[⟨294,5730,2,true,true,213⟩]⟩,
   ⟨.face 49,[⟨295,5731,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨296,5732,2,true,true,303⟩]⟩]

theorem match78 : passed cols frame77 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 286 11) :=
  (batch columns_checked frame77_checked match78).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62074,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,4,5]⟩,⟨62133,![0,1,2,3,4,5]⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 5,[⟨297,5733,3,false,false,34⟩]⟩,
   ⟨.face 6,[⟨298,5734,3,false,false,40⟩]⟩,
   ⟨.face 7,[⟨299,5735,3,false,false,46⟩,⟨300,5736,6,true,true,60633⟩]⟩]

theorem match79 : passed cols frame78 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 297 4) :=
  (batch columns_checked frame78_checked match79).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62106,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,3,4,5]⟩,⟨62135,![0,1,2,3,4,5]⟩,⟨60635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 0,[⟨301,5739,6,false,false,60636⟩]⟩,
   ⟨.face 2,[⟨302,5742,6,false,false,60636⟩]⟩,
   ⟨.face 9,[⟨303,5743,2,true,true,57⟩,⟨304,5744,6,false,false,60636⟩]⟩,
   ⟨.face 10,[⟨305,5745,2,true,true,63⟩,⟨306,5746,6,false,false,60636⟩]⟩,
   ⟨.face 11,[⟨307,5747,2,true,true,69⟩,⟨308,5748,6,false,false,60636⟩]⟩,
   ⟨.face 26,[⟨309,5751,6,false,false,60636⟩]⟩,
   ⟨.face 27,[⟨310,5754,6,false,false,60636⟩]⟩,
   ⟨.face 40,[⟨311,5760,2,true,true,243⟩,⟨312,5761,6,false,false,60636⟩]⟩,
   ⟨.face 41,[⟨313,5765,2,true,true,249⟩]⟩,
   ⟨.face 42,[⟨314,5772,2,true,true,255⟩,⟨315,5773,5,true,false,124937⟩,⟨316,5774,6,false,false,60636⟩]⟩,
   ⟨.face 44,[⟨317,5777,6,false,false,60636⟩]⟩,
   ⟨.face 45,[⟨318,5780,6,false,false,60636⟩]⟩,
   ⟨.face 46,[⟨319,5783,2,true,true,255⟩]⟩,
   ⟨.face 47,[⟨320,5786,6,false,false,60636⟩]⟩,
   ⟨.face 50,[⟨321,5793,6,false,false,60636⟩]⟩,
   ⟨.face 56,[⟨322,5798,6,false,false,60636⟩]⟩]

theorem match80 : passed cols frame79 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 301 22) :=
  (batch columns_checked frame79_checked match80).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,1,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60640,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62076,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60639,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 48,[⟨323,5801,6,true,true,60639⟩]⟩]

theorem match81 : passed cols frame80 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 323 1) :=
  (batch columns_checked frame80_checked match81).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover62, ``cover63, ``cover64, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame81 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,3,4,5,2]⟩,⟨62109,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60522,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 14,[⟨324,5802,5,false,false,90⟩,⟨325,5803,5,true,false,474⟩,⟨326,5804,6,true,true,60649⟩]⟩,
   ⟨.face 28,[⟨327,5807,6,true,true,60649⟩]⟩,
   ⟨.face 38,[⟨328,5810,6,true,true,60649⟩]⟩,
   ⟨.face 47,[⟨329,5813,5,false,false,96⟩]⟩,
   ⟨.face 60,[⟨330,5816,5,false,false,174⟩,⟨331,5817,6,false,false,60650⟩]⟩]

theorem match82 : passed cols frame81 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 324 8) :=
  (batch columns_checked frame81_checked match82).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62133,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60651,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62082,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60652,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 38,[⟨332,5818,3,false,true,616⟩,⟨333,5819,3,true,true,232⟩,⟨334,5820,6,false,false,60656⟩]⟩,
   ⟨.face 42,[⟨335,5823,6,false,false,60656⟩]⟩,
   ⟨.face 45,[⟨336,5826,6,false,false,60656⟩]⟩,
   ⟨.face 47,[⟨337,5829,6,false,false,60656⟩]⟩]

theorem match83 : passed cols frame82 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 332 6) :=
  (batch columns_checked frame82_checked match83).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,1,4,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60658,![0,1,2,3,4,5]⟩,⟨60660,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,3,4,5,2]⟩,⟨62111,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62134,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60657,![0,1,2,3,4,5]⟩,⟨60659,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 18,[⟨338,5836,6,true,true,60659⟩]⟩,
   ⟨.face 56,[⟨339,5840,5,false,false,130420⟩]⟩]

theorem match84 : passed cols frame83 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 338 2) :=
  (batch columns_checked frame83_checked match84).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60657,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60662,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62112,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62135,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60658,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 0,[⟨340,5845,6,true,true,60661⟩]⟩,
   ⟨.face 2,[⟨341,5850,6,true,true,60661⟩]⟩,
   ⟨.face 9,[⟨342,5855,6,true,true,60661⟩]⟩,
   ⟨.face 10,[⟨343,5860,2,false,false,63⟩,⟨344,5861,6,true,true,60661⟩]⟩,
   ⟨.face 11,[⟨345,5866,6,true,true,60661⟩]⟩,
   ⟨.face 12,[⟨346,5869,6,true,true,60661⟩]⟩,
   ⟨.face 34,[⟨347,5872,6,true,true,60661⟩]⟩,
   ⟨.face 41,[⟨348,5877,2,false,false,249⟩,⟨349,5878,6,true,true,60661⟩]⟩,
   ⟨.face 42,[⟨350,5879,2,false,false,255⟩,⟨351,5880,2,true,false,639⟩,⟨352,5881,6,true,true,60661⟩]⟩,
   ⟨.face 43,[⟨353,5884,6,true,true,60661⟩]⟩,
   ⟨.face 47,[⟨354,5887,6,true,true,60661⟩]⟩,
   ⟨.face 60,[⟨355,5890,2,false,false,339⟩]⟩]

theorem match85 : passed cols frame84 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 340 16) :=
  (batch columns_checked frame84_checked match85).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60674,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,4,5]⟩,⟨60673,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 0,[⟨356,5891,4,true,true,5⟩,⟨357,5892,6,false,false,60674⟩]⟩,
   ⟨.face 1,[⟨358,5893,4,true,true,11⟩]⟩,
   ⟨.face 5,[⟨359,5894,4,true,true,35⟩]⟩,
   ⟨.face 9,[⟨360,5895,4,true,true,59⟩]⟩]

theorem match86 : passed cols frame85 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 356 5) :=
  (batch columns_checked frame85_checked match86).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,3,4,5]⟩,⟨60676,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62132,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 21,[⟨361,5896,6,true,true,60675⟩]⟩,
   ⟨.face 30,[⟨362,5899,6,true,true,60675⟩]⟩,
   ⟨.face 31,[⟨363,5902,6,true,true,60675⟩]⟩,
   ⟨.face 60,[⟨364,5905,6,true,true,60675⟩]⟩]

theorem match87 : passed cols frame86 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 361 4) :=
  (batch columns_checked frame86_checked match87).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,1,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,3,4,5,2]⟩,⟨62128,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62146,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60713,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 40,[⟨382,5969,6,true,true,60717⟩]⟩]

theorem match90 : passed cols frame87 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 382 1) :=
  (batch columns_checked frame87_checked match90).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,3,4,5,2]⟩,⟨62129,![0,1,3,4,5,2]⟩,⟨62141,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62155,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62159,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 44,[⟨383,5972,6,true,true,60721⟩]⟩]

theorem match91 : passed cols frame88 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 383 1) :=
  (batch columns_checked frame88_checked match91).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62147,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,3,4,5,2]⟩,⟨62130,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨62160,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 46,[⟨384,5977,4,true,true,281⟩,⟨385,5978,6,false,false,60724⟩]⟩,
   ⟨.face 52,[⟨386,5981,6,false,false,60724⟩]⟩,
   ⟨.face 61,[⟨387,5984,6,false,false,60724⟩]⟩,
   ⟨.face 62,[⟨388,5987,6,false,false,60724⟩]⟩]

theorem match92 : passed cols frame89 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 384 5) :=
  (batch columns_checked frame89_checked match92).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60651,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨60707,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60726,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60652,![0,1,3,4,5,2]⟩,⟨62148,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60708,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60725,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 53,[⟨389,5990,6,true,true,60725⟩]⟩]

theorem match93 : passed cols frame90 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 389 1) :=
  (batch columns_checked frame90_checked match93).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62131,![0,1,3,4,5,2]⟩,⟨60657,![0,1,3,4,5,2]⟩,⟨62149,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60713,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60728,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60658,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62158,![0,1,3,4,5,2]⟩,⟨60714,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60727,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 25,[⟨390,5995,6,false,false,60728⟩]⟩,
   ⟨.face 50,[⟨391,5999,1,false,false,149356⟩]⟩,
   ⟨.face 57,[⟨392,6004,2,true,true,345⟩,⟨393,6005,6,false,false,60728⟩]⟩,
   ⟨.face 61,[⟨394,6008,6,false,false,60728⟩]⟩]

theorem match94 : passed cols frame91 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 390 5) :=
  (batch columns_checked frame91_checked match94).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,4,5]⟩,⟨60730,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60729,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 1,[⟨395,6009,1,false,false,8⟩,⟨396,6010,6,true,true,60729⟩]⟩,
   ⟨.face 4,[⟨397,6011,1,false,false,26⟩,⟨398,6012,6,true,true,60729⟩]⟩,
   ⟨.face 5,[⟨399,6013,6,true,true,60729⟩]⟩,
   ⟨.face 8,[⟨400,6014,1,false,false,50⟩,⟨401,6015,6,true,true,60729⟩]⟩,
   ⟨.face 9,[⟨402,6016,1,false,false,56⟩,⟨403,6017,6,true,true,60729⟩]⟩,
   ⟨.face 12,[⟨404,6018,1,false,false,74⟩,⟨405,6019,6,true,true,60729⟩]⟩,
   ⟨.face 13,[⟨406,6020,1,false,false,80⟩,⟨407,6021,6,true,true,60729⟩]⟩,
   ⟨.face 16,[⟨408,6024,6,true,true,60729⟩]⟩,
   ⟨.face 18,[⟨409,6027,1,false,false,98⟩]⟩,
   ⟨.face 26,[⟨410,6030,1,false,false,146⟩]⟩,
   ⟨.face 27,[⟨411,6033,1,false,false,152⟩]⟩,
   ⟨.face 30,[⟨412,6036,1,false,false,170⟩,⟨413,6037,6,false,false,60730⟩]⟩,
   ⟨.face 32,[⟨414,6040,6,true,true,60729⟩]⟩,
   ⟨.face 34,[⟨415,6043,6,true,true,60729⟩]⟩,
   ⟨.face 40,[⟨416,6048,5,true,true,149538⟩,⟨417,6049,6,true,true,60729⟩]⟩,
   ⟨.face 41,[⟨418,6052,6,true,true,60729⟩]⟩,
   ⟨.face 42,[⟨419,6055,1,true,false,626⟩,⟨420,6056,6,true,true,60729⟩]⟩,
   ⟨.face 44,[⟨421,6059,6,true,true,60729⟩]⟩,
   ⟨.face 46,[⟨422,6062,6,true,true,60729⟩]⟩,
   ⟨.face 54,[⟨423,6067,1,false,false,314⟩]⟩,
   ⟨.face 58,[⟨424,6072,1,false,false,338⟩]⟩]

theorem match95 : passed cols frame92 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 395 30) :=
  (batch columns_checked frame92_checked match95).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62166,![0,1,2,3,4,5]⟩,⟨62167,![0,1,2,3,4,5]⟩,⟨62168,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 0,[⟨425,6073,5,true,true,6⟩]⟩]

theorem match96 : passed cols frame93 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 425 1) :=
  (batch columns_checked frame93_checked match96).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62165,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60742,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨62172,![0,1,2,3,5,4]⟩,⟨62173,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60741,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 40,[⟨426,6076,6,true,true,60741⟩]⟩,
   ⟨.face 46,[⟨427,6081,1,false,false,266⟩]⟩,
   ⟨.face 48,[⟨428,6084,6,true,true,60741⟩]⟩,
   ⟨.face 50,[⟨429,6087,1,false,false,290⟩]⟩,
   ⟨.face 58,[⟨430,6092,1,false,false,338⟩]⟩]

theorem match97 : passed cols frame94 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 426 5) :=
  (batch columns_checked frame94_checked match97).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60750,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62062,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60746,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60749,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 42,[⟨480,6191,6,true,true,60749⟩]⟩,
   ⟨.face 46,[⟨481,6196,6,true,true,60749⟩]⟩,
   ⟨.face 63,[⟨482,6200,4,false,false,154300⟩]⟩]

theorem match100 : passed cols frame96 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 480 3) :=
  (batch columns_checked frame96_checked match100).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62068,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62175,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60764,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,3,5,4]⟩,⟨62179,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60763,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 16,[⟨483,6203,6,true,true,60763⟩]⟩,
   ⟨.face 34,[⟨484,6206,5,true,false,402⟩,⟨485,6207,6,true,true,60763⟩]⟩,
   ⟨.face 42,[⟨486,6212,5,false,false,66⟩]⟩,
   ⟨.face 48,[⟨487,6215,5,true,false,486⟩,⟨488,6216,6,true,true,60763⟩]⟩,
   ⟨.face 56,[⟨489,6221,5,false,false,150⟩]⟩,
   ⟨.face 58,[⟨490,6224,6,true,true,60763⟩]⟩]

theorem match101 : passed cols frame97 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 483 8) :=
  (batch columns_checked frame97_checked match101).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62069,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62178,![0,1,2,3,5,4]⟩,⟨62180,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 18,[⟨491,6227,4,false,true,401⟩,⟨492,6228,6,false,false,60766⟩]⟩,
   ⟨.face 32,[⟨493,6231,4,true,true,197⟩]⟩,
   ⟨.face 42,[⟨494,6234,6,false,false,60766⟩]⟩,
   ⟨.face 46,[⟨495,6239,4,true,true,281⟩,⟨496,6240,6,true,true,60765⟩]⟩,
   ⟨.face 54,[⟨497,6243,6,false,false,60766⟩]⟩,
   ⟨.face 56,[⟨498,6248,4,true,true,245⟩]⟩,
   ⟨.face 58,[⟨499,6251,4,false,true,641⟩,⟨500,6252,6,false,false,60766⟩]⟩,
   ⟨.face 60,[⟨501,6259,4,true,true,269⟩]⟩]

theorem match102 : passed cols frame98 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 491 11) :=
  (batch columns_checked frame98_checked match102).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62181,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60782,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62182,![0,1,2,3,4,5]⟩,⟨62183,![0,1,2,3,4,5]⟩,⟨60781,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 0,[⟨509,6277,6,false,false,60782⟩]⟩,
   ⟨.face 1,[⟨510,6278,6,false,false,60782⟩]⟩,
   ⟨.face 3,[⟨511,6279,6,false,false,60782⟩]⟩,
   ⟨.face 18,[⟨512,6282,6,false,false,60782⟩]⟩]

theorem match104 : passed cols frame99 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 509 4) :=
  (batch columns_checked frame99_checked match104).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,2,3,4,5]⟩,⟨60786,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60785,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 26,[⟨513,6285,1,false,false,146⟩]⟩,
   ⟨.face 43,[⟨514,6288,6,true,true,60785⟩]⟩]

theorem match105 : passed cols frame100 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 513 2) :=
  (batch columns_checked frame100_checked match105).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60801,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62200,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60806,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62167,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60802,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60805,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 8,[⟨515,6289,5,false,true,438⟩]⟩,
   ⟨.face 9,[⟨516,6292,6,false,false,60806⟩]⟩,
   ⟨.face 11,[⟨517,6295,5,false,true,456⟩,⟨518,6296,6,false,false,60806⟩]⟩,
   ⟨.face 26,[⟨519,6299,5,true,true,162⟩]⟩,
   ⟨.face 34,[⟨520,6302,5,false,true,402⟩,⟨521,6303,6,false,false,60806⟩]⟩]

theorem match106 : passed cols frame101 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 515 7) :=
  (batch columns_checked frame101_checked match106).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60807,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62183,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62199,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60808,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 32,[⟨522,6304,6,true,true,60811⟩]⟩]

theorem match107 : passed cols frame102 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 522 1) :=
  (batch columns_checked frame102_checked match107).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60816,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62202,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60815,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 2,[⟨523,6309,1,true,true,2⟩]⟩,
   ⟨.face 32,[⟨524,6312,6,false,false,60826⟩]⟩,
   ⟨.face 34,[⟨525,6315,6,false,false,60826⟩]⟩,
   ⟨.face 41,[⟨526,6318,6,false,false,60826⟩]⟩,
   ⟨.face 50,[⟨527,6323,1,true,true,290⟩]⟩,
   ⟨.face 58,[⟨528,6326,1,true,true,338⟩]⟩]

theorem match108 : passed cols frame103 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 523 6) :=
  (batch columns_checked frame103_checked match108).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62086,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62182,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60834,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,2,3,4,5]⟩,⟨60833,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 2,[⟨546,6358,3,true,true,16⟩]⟩,
   ⟨.face 19,[⟨547,6359,3,true,true,118⟩,⟨548,6360,6,false,false,60834⟩]⟩,
   ⟨.face 48,[⟨549,6365,6,false,false,60834⟩]⟩,
   ⟨.face 50,[⟨550,6370,3,true,true,304⟩,⟨551,6371,6,false,false,60834⟩]⟩,
   ⟨.face 58,[⟨552,6376,3,true,true,304⟩,⟨553,6377,6,false,false,60834⟩]⟩,
   ⟨.face 59,[⟨554,6380,3,true,true,310⟩]⟩,
   ⟨.face 63,[⟨555,6385,3,true,true,334⟩]⟩]

theorem match110 : passed cols frame104 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 546 10) :=
  (batch columns_checked frame104_checked match110).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover100, ``cover101, ``cover102, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover110] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumPacked626_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns626

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame105 : Frame :=
  ⟨![0,2,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62087,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62183,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60836,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,2,3,5,4]⟩,⟨62205,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60835,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 2,[⟨556,6390,6,false,false,60836⟩]⟩,
   ⟨.face 43,[⟨557,6395,6,false,false,60836⟩]⟩,
   ⟨.face 46,[⟨558,6402,6,false,false,60836⟩]⟩,
   ⟨.face 49,[⟨559,6409,6,true,true,60835⟩]⟩,
   ⟨.face 50,[⟨560,6413,4,true,true,175902⟩]⟩]

theorem match111 : passed cols frame105 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 556 5) :=
  (batch columns_checked frame105_checked match111).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60844,![0,1,2,3,4,5]⟩,⟨60846,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,3,4,5]⟩,⟨60845,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 3,[⟨561,6416,6,true,true,60845⟩]⟩,
   ⟨.face 14,[⟨562,6419,6,true,true,60845⟩]⟩,
   ⟨.face 16,[⟨563,6420,6,true,true,60845⟩]⟩,
   ⟨.face 17,[⟨564,6421,1,false,false,104⟩,⟨565,6422,6,true,true,60845⟩]⟩,
   ⟨.face 25,[⟨566,6423,6,true,true,60845⟩]⟩,
   ⟨.face 28,[⟨567,6424,1,false,false,170⟩,⟨568,6425,6,true,true,60845⟩]⟩,
   ⟨.face 29,[⟨569,6426,6,true,true,60845⟩]⟩,
   ⟨.face 61,[⟨570,6428,5,false,false,177332⟩]⟩]

theorem match112 : passed cols frame106 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 561 10) :=
  (batch columns_checked frame106_checked match112).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60874,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60884,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62103,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62179,![0,1,3,4,5,2]⟩,⟨62200,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62209,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60873,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60883,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 8,[⟨571,6433,5,true,true,54⟩]⟩,
   ⟨.face 27,[⟨572,6436,6,false,false,60884⟩]⟩,
   ⟨.face 42,[⟨573,6439,5,false,true,450⟩,⟨574,6440,6,false,false,60884⟩]⟩,
   ⟨.face 50,[⟨575,6445,5,true,true,114⟩,⟨576,6446,6,false,false,60884⟩]⟩]

theorem match113 : passed cols frame107 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 571 6) :=
  (batch columns_checked frame107_checked match113).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62210,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60876,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60886,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62104,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62205,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60875,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 2,[⟨577,6451,4,false,false,17⟩]⟩,
   ⟨.face 34,[⟨578,6454,6,true,true,60885⟩]⟩,
   ⟨.face 40,[⟨579,6459,4,false,false,245⟩,⟨580,6460,6,true,true,60885⟩]⟩,
   ⟨.face 50,[⟨581,6465,4,false,false,209⟩,⟨582,6466,6,true,true,60885⟩]⟩,
   ⟨.face 59,[⟨583,6469,6,true,true,60885⟩]⟩]

theorem match114 : passed cols frame108 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 577 7) :=
  (batch columns_checked frame108_checked match114).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60560,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨60807,![0,1,3,4,5,2]⟩,⟨62206,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62212,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60559,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60808,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62211,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60887,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 18,[⟨584,6472,3,true,true,112⟩]⟩,
   ⟨.face 48,[⟨585,6474,1,true,true,188130⟩]⟩,
   ⟨.face 59,[⟨586,6476,0,true,false,188189⟩]⟩]

theorem match115 : passed cols frame109 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 584 3) :=
  (batch columns_checked frame109_checked match115).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 40,[⟨589,6484,2,false,false,243⟩]⟩]

theorem match117 : passed cols frame110 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 589 1) :=
  (batch columns_checked frame110_checked match117).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60902,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,2,3,4,5]⟩,⟨60901,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 5,[⟨590,6485,1,true,true,32⟩,⟨591,6486,6,false,false,60902⟩]⟩,
   ⟨.face 12,[⟨592,6487,1,true,true,74⟩]⟩,
   ⟨.face 13,[⟨593,6488,6,false,false,60902⟩]⟩,
   ⟨.face 63,[⟨594,6493,1,true,true,368⟩]⟩]

theorem match118 : passed cols frame111 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 590 5) :=
  (batch columns_checked frame111_checked match118).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62166,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60920,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62224,![0,1,2,3,4,5]⟩,⟨62225,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 14,[⟨595,6496,6,true,true,60919⟩]⟩]

theorem match119 : passed cols frame112 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 595 1) :=
  (batch columns_checked frame112_checked match119).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62170,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60932,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62229,![0,1,2,3,5,4]⟩,⟨62230,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 54,[⟨596,6499,1,false,false,314⟩,⟨597,6500,6,false,false,60932⟩]⟩]

theorem match120 : passed cols frame113 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 596 2) :=
  (batch columns_checked frame113_checked match120).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60948,![0,1,2,3,4,5]⟩,⟨60950,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60947,![0,1,2,3,4,5]⟩,⟨60949,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 21,[⟨601,6504,6,false,false,60950⟩]⟩,
   ⟨.face 28,[⟨602,6505,1,true,true,170⟩]⟩]

theorem match122 : passed cols frame114 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 601 2) :=
  (batch columns_checked frame114_checked match122).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62126,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62232,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60988,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62178,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60987,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 60,[⟨603,6510,4,true,true,269⟩,⟨604,6511,6,true,true,60987⟩]⟩]

theorem match123 : passed cols frame115 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 603 2) :=
  (batch columns_checked frame115_checked match123).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![0,3,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62128,![0,2,3,4,5,1]⟩,⟨62180,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62227,![0,1,3,4,5,2]⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62241,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 42,[⟨605,6520,6,false,false,60992⟩,⟨606,6521,6,true,true,60991⟩]⟩,
   ⟨.face 60,[⟨607,6527,4,false,false,211864⟩]⟩]

theorem match124 : passed cols frame116 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 605 3) :=
  (batch columns_checked frame116_checked match124).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60994,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60993,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 48,[⟨608,6528,6,true,true,60993⟩]⟩,
   ⟨.face 59,[⟨609,6531,2,false,false,357⟩]⟩]

theorem match125 : passed cols frame117 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 608 2) :=
  (batch columns_checked frame117_checked match125).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![0,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62213,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61008,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,2,3,4,5]⟩,⟨62245,![0,1,2,3,4,5]⟩,⟨61007,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 1,[⟨610,6534,6,false,false,61008⟩]⟩,
   ⟨.face 9,[⟨611,6535,2,true,true,57⟩,⟨612,6536,6,false,false,61008⟩]⟩,
   ⟨.face 11,[⟨613,6537,6,false,false,61008⟩]⟩,
   ⟨.face 42,[⟨614,6540,6,false,false,61008⟩]⟩,
   ⟨.face 45,[⟨615,6543,6,false,false,61008⟩]⟩,
   ⟨.face 47,[⟨616,6546,6,false,false,61008⟩]⟩]

theorem match126 : passed cols frame118 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 610 7) :=
  (batch columns_checked frame118_checked match126).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![0,4,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨62217,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62135,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62245,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 46,[⟨617,6551,6,true,true,61021⟩]⟩]

theorem match127 : passed cols frame119 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 617 1) :=
  (batch columns_checked frame119_checked match127).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60802,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61046,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60801,![0,2,3,4,5,1]⟩,⟨62224,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61045,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 12,[⟨618,6552,6,false,false,61046⟩]⟩,
   ⟨.face 45,[⟨619,6555,5,true,true,84⟩]⟩]

theorem match128 : passed cols frame120 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 618 2) :=
  (batch columns_checked frame120_checked match128).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62199,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61047,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61052,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62243,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61048,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 36,[⟨620,6556,3,true,false,604⟩,⟨621,6557,6,true,true,61051⟩]⟩]

theorem match129 : passed cols frame121 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 620 2) :=
  (batch columns_checked frame121_checked match129).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62227,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62245,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61053,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61058,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61054,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61057,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 32,[⟨622,6560,6,false,false,61058⟩]⟩,
   ⟨.face 40,[⟨623,6561,2,false,true,627⟩,⟨624,6562,2,true,true,243⟩,⟨625,6563,6,false,false,61058⟩]⟩,
   ⟨.face 45,[⟨626,6566,6,false,false,61058⟩]⟩]

theorem match130 : passed cols frame122 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 622 5) :=
  (batch columns_checked frame122_checked match130).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60816,![0,2,3,4,5,1]⟩,⟨62229,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61064,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60815,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61063,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 38,[⟨627,6569,6,true,true,61063⟩]⟩,
   ⟨.face 60,[⟨628,6572,6,true,true,61063⟩]⟩]

theorem match131 : passed cols frame123 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 627 2) :=
  (batch columns_checked frame123_checked match131).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62143,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62242,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61072,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62203,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,4,5]⟩,⟨61071,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 23,[⟨638,6585,3,true,true,142⟩,⟨639,6586,6,false,false,61072⟩]⟩,
   ⟨.face 28,[⟨640,6589,3,true,true,124⟩]⟩,
   ⟨.face 53,[⟨641,6594,6,false,false,61072⟩]⟩]

theorem match133 : passed cols frame124 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 638 4) :=
  (batch columns_checked frame124_checked match133).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![0,5,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62144,![0,2,3,4,5,1]⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62243,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 46,[⟨642,6598,3,false,false,233968⟩]⟩]

theorem match134 : passed cols frame125 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 642 1) :=
  (batch columns_checked frame125_checked match134).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,4,5]⟩,⟨61076,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62145,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62233,![0,2,3,4,5,1]⟩,⟨62244,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61075,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 27,[⟨643,6599,2,false,false,165⟩,⟨644,6600,6,true,true,61075⟩]⟩,
   ⟨.face 29,[⟨645,6603,2,false,false,153⟩]⟩,
   ⟨.face 58,[⟨646,6606,2,false,false,351⟩]⟩,
   ⟨.face 62,[⟨647,6609,6,true,true,61075⟩]⟩]

theorem match135 : passed cols frame126 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 643 5) :=
  (batch columns_checked frame126_checked match135).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61082,![0,1,2,3,4,5]⟩,⟨61084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61081,![0,1,2,3,4,5]⟩,⟨61083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 12,[⟨648,6612,6,false,false,61084⟩]⟩,
   ⟨.face 16,[⟨649,6613,1,true,true,98⟩]⟩,
   ⟨.face 17,[⟨650,6614,6,false,false,61084⟩]⟩,
   ⟨.face 21,[⟨651,6615,6,false,false,61084⟩]⟩,
   ⟨.face 24,[⟨652,6616,1,true,true,146⟩]⟩,
   ⟨.face 25,[⟨653,6617,6,false,false,61084⟩]⟩,
   ⟨.face 29,[⟨654,6618,6,false,false,61084⟩]⟩]

theorem match136 : passed cols frame127 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 648 7) :=
  (batch columns_checked frame127_checked match136).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![0,5,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60844,![0,2,3,4,5,1]⟩,⟨60954,![0,2,3,4,5,1]⟩,⟨62249,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61081,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61090,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62149,![0,2,3,4,5,1]⟩,⟨60843,![0,2,3,4,5,1]⟩,⟨60953,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,3,4,5,2]⟩,⟨61082,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61089,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 56,[⟨655,6623,6,true,true,61089⟩]⟩,
   ⟨.face 63,[⟨656,6627,2,false,false,238140⟩]⟩]

theorem match137 : passed cols frame128 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 655 2) :=
  (batch columns_checked frame128_checked match137).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![0,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61104,![0,1,2,3,4,5]⟩,⟨61106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62155,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61103,![0,1,2,3,4,5]⟩,⟨61105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 0,[⟨657,6632,6,false,false,61106⟩]⟩,
   ⟨.face 16,[⟨658,6635,6,false,false,61106⟩]⟩,
   ⟨.face 24,[⟨659,6638,6,false,false,61106⟩]⟩,
   ⟨.face 28,[⟨660,6641,6,false,false,61106⟩]⟩,
   ⟨.face 60,[⟨661,6645,5,true,true,242598⟩]⟩]

theorem match138 : passed cols frame129 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 657 5) :=
  (batch columns_checked frame129_checked match138).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62159,![0,2,3,4,5,1]⟩,⟨60874,![0,2,3,4,5,1]⟩,⟨62239,![0,2,3,4,5,1]⟩,⟨62259,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62264,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60873,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 28,[⟨663,6652,6,true,true,61113⟩]⟩]

theorem match140 : passed cols frame130 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 663 1) :=
  (batch columns_checked frame130_checked match140).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62160,![0,2,3,4,5,1]⟩,⟨60876,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62261,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61116,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60875,![0,2,3,4,5,1]⟩,⟨62240,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61115,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 38,[⟨664,6655,6,false,false,61116⟩]⟩]

theorem match141 : passed cols frame131 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 664 1) :=
  (batch columns_checked frame131_checked match141).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60714,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62241,![0,2,3,4,5,1]⟩,⟨61054,![0,2,3,4,5,1]⟩,⟨62263,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60713,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61053,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62267,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 18,[⟨665,6660,6,false,false,61120⟩]⟩,
   ⟨.face 26,[⟨666,6663,2,true,true,159⟩]⟩,
   ⟨.face 50,[⟨667,6666,6,false,false,61120⟩]⟩,
   ⟨.face 60,[⟨668,6669,2,true,true,339⟩]⟩]

theorem match142 : passed cols frame132 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 665 4) :=
  (batch columns_checked frame132_checked match142).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,4,5]⟩,⟨62269,![0,1,2,3,4,5]⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 2,[⟨672,6679,0,false,true,397⟩,⟨673,6680,6,false,false,61124⟩]⟩,
   ⟨.face 4,[⟨674,6681,6,false,false,61124⟩]⟩,
   ⟨.face 6,[⟨675,6682,6,false,false,61124⟩]⟩,
   ⟨.face 8,[⟨676,6683,0,false,true,433⟩,⟨677,6684,6,false,false,61124⟩]⟩,
   ⟨.face 10,[⟨678,6685,0,false,true,445⟩,⟨679,6686,6,false,false,61124⟩]⟩,
   ⟨.face 12,[⟨680,6687,6,false,false,61124⟩]⟩,
   ⟨.face 14,[⟨681,6688,6,false,false,61124⟩]⟩,
   ⟨.face 42,[⟨682,6691,6,false,false,61124⟩]⟩,
   ⟨.face 44,[⟨683,6694,6,false,false,61124⟩]⟩,
   ⟨.face 63,[⟨684,6699,0,true,true,373⟩]⟩]

theorem match144 : passed cols frame133 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 672 13) :=
  (batch columns_checked frame133_checked match144).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover117, ``cover118, ``cover119, ``cover120, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover140, ``cover141, ``cover142, ``cover144] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame134 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61126,![0,1,2,3,4,5]⟩]
        else ![⟨62057,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,2,3,4,5]⟩,⟨62271,![0,1,2,3,4,5]⟩,⟨62272,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61125,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 3,[⟨685,6700,5,true,false,408⟩,⟨686,6701,6,true,true,61125⟩]⟩,
   ⟨.face 9,[⟨687,6704,5,true,false,444⟩,⟨688,6705,6,true,true,61125⟩]⟩,
   ⟨.face 11,[⟨689,6708,6,true,true,61125⟩]⟩,
   ⟨.face 63,[⟨690,6715,5,false,false,192⟩]⟩]

theorem match145 : passed cols frame134 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 685 6) :=
  (batch columns_checked frame134_checked match145).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,2,3,4,10],
   fun i b => (if b then ![⟨62060,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,3,4,5]⟩,⟨61134,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,3,5,4]⟩,⟨62275,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61131,![0,1,2,3,4,5]⟩,⟨61133,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 18,[⟨691,6719,0,true,true,249874⟩]⟩]

theorem match146 : passed cols frame135 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 691 1) :=
  (batch columns_checked frame135_checked match146).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61136,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,3,5,4]⟩,⟨62276,![0,1,2,3,5,4]⟩,⟨61132,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61135,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 34,[⟨692,6720,0,true,true,205⟩,⟨693,6721,6,false,false,61136⟩]⟩,
   ⟨.face 44,[⟨694,6726,6,false,false,61136⟩]⟩,
   ⟨.face 45,[⟨695,6731,6,false,false,61136⟩]⟩,
   ⟨.face 46,[⟨696,6736,6,false,false,61136⟩]⟩]

theorem match147 : passed cols frame136 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 692 5) :=
  (batch columns_checked frame136_checked match147).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61138,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62277,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,4,5]⟩,⟨61137,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 0,[⟨697,6737,4,true,true,5⟩]⟩,
   ⟨.face 9,[⟨698,6738,6,false,false,61138⟩]⟩,
   ⟨.face 33,[⟨699,6741,4,true,true,203⟩]⟩,
   ⟨.face 37,[⟨700,6744,4,true,true,227⟩]⟩,
   ⟨.face 51,[⟨701,6749,4,true,true,215⟩]⟩]

theorem match148 : passed cols frame137 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 697 5) :=
  (batch columns_checked frame137_checked match148).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨62062,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62278,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61144,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62280,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61143,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 40,[⟨708,6766,6,false,false,61144⟩]⟩,
   ⟨.face 41,[⟨709,6771,6,false,false,61144⟩]⟩,
   ⟨.face 44,[⟨710,6776,6,false,false,61144⟩]⟩,
   ⟨.face 48,[⟨711,6780,0,true,true,252578⟩]⟩,
   ⟨.face 49,[⟨712,6784,0,true,true,252586⟩]⟩,
   ⟨.face 53,[⟨713,6788,0,true,true,252626⟩]⟩,
   ⟨.face 57,[⟨714,6792,4,true,true,252670⟩]⟩]

theorem match150 : passed cols frame138 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 708 7) :=
  (batch columns_checked frame138_checked match150).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62064,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,5,4]⟩,⟨62286,![0,1,2,3,5,4]⟩,⟨62288,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61152,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61151,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 63,[⟨715,6799,5,true,true,192⟩]⟩]

theorem match151 : passed cols frame139 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 715 1) :=
  (batch columns_checked frame139_checked match151).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,1,2,3,4,5]⟩]
        else ![⟨62065,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62278,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,5,4]⟩,⟨62289,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61153,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 32,[⟨716,6802,6,true,true,61153⟩]⟩,
   ⟨.face 45,[⟨717,6807,4,false,false,275⟩]⟩,
   ⟨.face 48,[⟨718,6810,6,true,true,61153⟩]⟩]

theorem match152 : passed cols frame140 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 716 3) :=
  (batch columns_checked frame140_checked match152).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62297,![0,1,2,3,4,5]⟩,⟨62298,![0,1,2,3,4,5]⟩,⟨61176,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61175,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 0,[⟨728,6839,3,false,false,4⟩]⟩,
   ⟨.face 2,[⟨729,6840,6,true,true,61175⟩]⟩,
   ⟨.face 3,[⟨730,6841,6,true,true,61175⟩]⟩,
   ⟨.face 33,[⟨731,6844,6,true,true,61175⟩]⟩,
   ⟨.face 35,[⟨732,6847,6,true,true,61175⟩]⟩]

theorem match154 : passed cols frame141 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 728 5) :=
  (batch columns_checked frame141_checked match154).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61187,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61192,![0,1,2,3,4,5]⟩]
        else ![⟨62078,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61188,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62305,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61191,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 3,[⟨733,6850,5,false,false,24⟩]⟩,
   ⟨.face 11,[⟨734,6851,5,false,false,72⟩,⟨735,6852,6,true,true,61191⟩]⟩,
   ⟨.face 25,[⟨736,6855,6,true,true,61191⟩]⟩,
   ⟨.face 27,[⟨737,6858,5,false,false,168⟩]⟩,
   ⟨.face 57,[⟨738,6861,5,false,false,156⟩]⟩,
   ⟨.face 59,[⟨739,6864,6,true,true,61191⟩]⟩]

theorem match155 : passed cols frame142 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 733 7) :=
  (batch columns_checked frame142_checked match155).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨62080,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62298,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61193,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61198,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61194,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61197,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 32,[⟨740,6867,3,true,true,196⟩]⟩,
   ⟨.face 35,[⟨741,6868,6,false,false,61198⟩]⟩,
   ⟨.face 40,[⟨742,6871,3,true,true,196⟩]⟩,
   ⟨.face 46,[⟨743,6876,3,true,true,232⟩]⟩]

theorem match156 : passed cols frame143 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 740 4) :=
  (batch columns_checked frame143_checked match156).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61202,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61211,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61216,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62276,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61201,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61212,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61215,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 10,[⟨744,6879,0,false,false,61⟩]⟩,
   ⟨.face 42,[⟨745,6880,6,true,true,61215⟩]⟩]

theorem match157 : passed cols frame144 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 744 2) :=
  (batch columns_checked frame144_checked match157).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61246,![0,1,2,3,4,5]⟩]
        else ![⟨62090,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61245,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 51,[⟨746,6887,6,false,false,61246⟩]⟩]

theorem match158 : passed cols frame145 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 746 1) :=
  (batch columns_checked frame145_checked match158).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,2,6,7,11],
   fun i b => (if b then ![⟨62095,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,3,5,4]⟩,⟨62323,![0,1,2,3,5,4]⟩,⟨61255,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61260,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61256,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61259,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 45,[⟨747,6892,6,true,true,61259⟩]⟩,
   ⟨.face 49,[⟨748,6896,4,false,false,282256⟩]⟩]

theorem match159 : passed cols frame146 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 747 2) :=
  (batch columns_checked frame146_checked match159).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,3,4,5,2]⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61262,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61272,![0,1,2,3,4,5]⟩]
        else ![⟨62098,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62322,![0,1,2,4,5,3]⟩,⟨61261,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61271,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 41,[⟨749,6899,6,true,true,61271⟩]⟩]

theorem match160 : passed cols frame147 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 749 1) :=
  (batch columns_checked frame147_checked match160).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨62099,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62312,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61274,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62289,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62323,![0,1,2,4,5,3]⟩,⟨61263,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61273,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 9,[⟨750,6902,4,true,true,59⟩]⟩,
   ⟨.face 33,[⟨751,6905,6,false,false,61274⟩]⟩,
   ⟨.face 43,[⟨752,6908,4,true,true,263⟩]⟩,
   ⟨.face 48,[⟨753,6913,4,true,true,197⟩]⟩,
   ⟨.face 49,[⟨754,6916,6,false,false,61274⟩]⟩,
   ⟨.face 56,[⟨755,6919,4,true,true,245⟩]⟩,
   ⟨.face 59,[⟨756,6922,6,false,false,61274⟩]⟩]

theorem match161 : passed cols frame148 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 750 7) :=
  (batch columns_checked frame148_checked match161).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61193,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61256,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61276,![0,1,2,3,4,5]⟩]
        else ![⟨62100,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61194,![0,1,3,4,5,2]⟩,⟨62313,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61255,![0,1,2,4,5,3]⟩,⟨62324,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61275,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 17,[⟨757,6925,3,false,false,106⟩]⟩,
   ⟨.face 48,[⟨758,6928,6,true,true,61275⟩]⟩,
   ⟨.face 60,[⟨759,6933,3,false,false,316⟩]⟩,
   ⟨.face 63,[⟨760,6938,3,false,false,334⟩]⟩]

theorem match162 : passed cols frame149 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 757 4) :=
  (batch columns_checked frame149_checked match162).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨61211,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61289,![0,1,3,4,5,2]⟩,⟨61297,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61306,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61212,![0,1,3,4,5,2]⟩,⟨62319,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61290,![0,1,3,4,5,2]⟩,⟨61298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61305,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 48,[⟨761,6941,0,true,true,289⟩]⟩]

theorem match163 : passed cols frame150 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 761 1) :=
  (batch columns_checked frame150_checked match163).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨62107,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,2,3,4,5]⟩,⟨62331,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61318,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62270,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61317,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 7,[⟨762,6942,5,false,true,432⟩,⟨763,6943,6,false,false,61318⟩]⟩,
   ⟨.face 63,[⟨764,6948,5,true,true,192⟩]⟩]

theorem match164 : passed cols frame151 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 762 3) :=
  (batch columns_checked frame151_checked match164).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62348,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62352,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61380,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62286,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62331,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61379,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 63,[⟨765,6953,5,true,true,192⟩]⟩]

theorem match165 : passed cols frame152 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 765 1) :=
  (batch columns_checked frame152_checked match165).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62287,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61382,![0,1,2,3,4,5]⟩]
        else ![⟨62121,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62338,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61381,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 52,[⟨766,6956,4,false,false,221⟩]⟩,
   ⟨.face 60,[⟨767,6961,4,false,false,269⟩]⟩]

theorem match166 : passed cols frame153 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 766 2) :=
  (batch columns_checked frame153_checked match166).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![1,3,6,9,11],
   fun i b => (if b then ![⟨62123,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62289,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62333,![0,1,3,4,5,2]⟩,⟨62340,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62354,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61386,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61385,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 41,[⟨768,6966,6,false,false,61386⟩]⟩,
   ⟨.face 60,[⟨769,6972,4,true,true,312986⟩]⟩]

theorem match167 : passed cols frame154 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 768 2) :=
  (batch columns_checked frame154_checked match167).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61388,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61387,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 48,[⟨770,6973,6,false,false,61388⟩]⟩,
   ⟨.face 59,[⟨771,6976,2,true,true,357⟩]⟩]

theorem match168 : passed cols frame155 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 770 2) :=
  (batch columns_checked frame155_checked match168).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61327,![0,1,3,4,5,2]⟩,⟨62345,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61391,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61410,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62294,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61328,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61392,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61409,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 60,[⟨772,6979,6,true,true,61409⟩]⟩]

theorem match169 : passed cols frame156 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 772 1) :=
  (batch columns_checked frame156_checked match169).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![1,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61414,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62296,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62358,![0,1,2,3,4,5]⟩,⟨62359,![0,1,2,3,4,5]⟩,⟨61413,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 7,[⟨773,6980,3,true,true,46⟩]⟩]

theorem match170 : passed cols frame157 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 773 1) :=
  (batch columns_checked frame157_checked match170).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61188,![0,2,3,4,5,1]⟩,⟨62330,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61438,![0,1,2,3,4,5]⟩]
        else ![⟨62136,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61187,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61437,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 15,[⟨774,6981,5,true,false,480⟩,⟨775,6982,6,true,true,61437⟩]⟩,
   ⟨.face 63,[⟨776,6985,5,false,false,192⟩]⟩]

theorem match171 : passed cols frame158 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 774 3) :=
  (batch columns_checked frame158_checked match171).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨62138,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62359,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61439,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61444,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62304,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61440,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61443,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 33,[⟨777,6988,6,true,true,61443⟩]⟩,
   ⟨.face 39,[⟨778,6989,6,false,false,61444⟩]⟩,
   ⟨.face 44,[⟨779,6992,3,true,true,220⟩]⟩]

theorem match172 : passed cols frame159 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 777 3) :=
  (batch columns_checked frame159_checked match172).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61445,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61450,![0,1,2,3,4,5]⟩]
        else ![⟨62140,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62333,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62361,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61446,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61449,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 11,[⟨780,6995,6,true,true,61449⟩]⟩,
   ⟨.face 35,[⟨781,6998,6,true,true,61449⟩]⟩,
   ⟨.face 42,[⟨782,7001,2,false,false,255⟩]⟩,
   ⟨.face 43,[⟨783,7002,2,false,false,261⟩,⟨784,7003,6,true,true,61449⟩]⟩,
   ⟨.face 46,[⟨785,7006,6,true,true,61449⟩]⟩]

theorem match173 : passed cols frame160 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 780 6) :=
  (batch columns_checked frame160_checked match173).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨61202,![0,2,3,4,5,1]⟩,⟨62335,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61453,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61458,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61201,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61454,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61457,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 46,[⟨786,7007,0,true,true,277⟩,⟨787,7008,6,false,false,61458⟩]⟩]

theorem match174 : passed cols frame161 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 786 2) :=
  (batch columns_checked frame161_checked match174).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62310,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,4,5]⟩,⟨61474,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62358,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61473,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 20,[⟨788,7009,3,false,false,124⟩]⟩,
   ⟨.face 53,[⟨789,7012,6,true,true,61473⟩]⟩]

theorem match175 : passed cols frame162 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 788 2) :=
  (batch columns_checked frame162_checked match175).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![1,5,8,9,11],
   fun i b => (if b then ![⟨62147,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62370,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 53,[⟨790,7017,6,true,true,61501⟩]⟩,
   ⟨.face 57,[⟨791,7022,6,true,true,61501⟩]⟩]

theorem match176 : passed cols frame163 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 790 2) :=
  (batch columns_checked frame163_checked match176).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![1,6,7,8,11],
   fun i b => (if b then ![⟨62152,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62367,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,2,3,5,4]⟩,⟨61509,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62321,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61510,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 37,[⟨792,7025,6,true,true,61513⟩]⟩,
   ⟨.face 53,[⟨793,7029,4,false,false,345672⟩]⟩]

theorem match177 : passed cols frame164 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 792 2) :=
  (batch columns_checked frame164_checked match177).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![1,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61515,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61520,![0,1,2,3,4,5]⟩]
        else ![⟨62154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62323,![0,2,3,4,5,1]⟩,⟨62351,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62369,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61516,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 41,[⟨794,7032,6,false,false,61520⟩]⟩,
   ⟨.face 56,[⟨795,7038,4,true,true,347258⟩]⟩,
   ⟨.face 57,[⟨796,7042,4,true,true,347266⟩]⟩]

theorem match178 : passed cols frame165 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 794 3) :=
  (batch columns_checked frame165_checked match178).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover145, ``cover146, ``cover147, ``cover148, ``cover150, ``cover151, ``cover152, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame166 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61262,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62376,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61524,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61261,![0,2,3,4,5,1]⟩,⟨62352,![0,2,3,4,5,1]⟩,⟨62364,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 63,[⟨797,7045,5,true,true,192⟩]⟩]

theorem match179 : passed cols frame166 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 797 1) :=
  (batch columns_checked frame166_checked match179).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61264,![0,2,3,4,5,1]⟩,⟨62353,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61526,![0,1,2,3,4,5]⟩]
        else ![⟨62156,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61263,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62370,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 44,[⟨798,7048,4,false,false,269⟩]⟩]

theorem match180 : passed cols frame167 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 798 1) :=
  (batch columns_checked frame167_checked match180).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨62157,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61440,![0,2,3,4,5,1]⟩,⟨62371,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61509,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62324,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61439,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 21,[⟨799,7051,3,true,true,130⟩]⟩,
   ⟨.face 52,[⟨800,7054,6,false,false,61528⟩]⟩]

theorem match181 : passed cols frame168 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 799 2) :=
  (batch columns_checked frame168_checked match181).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61515,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61530,![0,1,2,3,4,5]⟩]
        else ![⟨62158,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62354,![0,2,3,4,5,1]⟩,⟨61445,![0,2,3,4,5,1]⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61516,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 29,[⟨801,7057,2,false,false,153⟩]⟩,
   ⟨.face 56,[⟨802,7060,6,true,true,61529⟩]⟩]

theorem match182 : passed cols frame169 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 801 2) :=
  (batch columns_checked frame169_checked match182).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![1,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61280,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61531,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61536,![0,1,2,3,4,5]⟩]
        else ![⟨62160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61279,![0,2,3,4,5,1]⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61532,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 44,[⟨803,7063,6,false,false,61536⟩]⟩,
   ⟨.face 60,[⟨804,7067,4,true,true,351782⟩]⟩]

theorem match183 : passed cols frame170 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 803 2) :=
  (batch columns_checked frame170_checked match183).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![2,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,1,2,3,4,5]⟩,⟨61544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 9,[⟨805,7068,6,true,true,61543⟩]⟩,
   ⟨.face 50,[⟨806,7073,1,false,false,290⟩]⟩]

theorem match184 : passed cols frame171 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 805 2) :=
  (batch columns_checked frame171_checked match184).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![2,3,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61550,![0,1,2,3,4,5]⟩]
        else ![⟨62162,![1,2,3,4,5,0]⟩,⟨62269,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,1,2,3,5,4]⟩,⟨62381,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 63,[⟨807,7080,6,false,false,61550⟩]⟩]

theorem match185 : passed cols frame172 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 807 1) :=
  (batch columns_checked frame172_checked match185).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨62165,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62387,![0,1,2,3,5,4]⟩,⟨62389,![0,1,2,3,5,4]⟩,⟨62390,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61560,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61559,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 32,[⟨808,7083,6,false,false,61560⟩]⟩,
   ⟨.face 63,[⟨809,7090,1,true,true,368⟩]⟩]

theorem match186 : passed cols frame173 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 808 2) :=
  (batch columns_checked frame173_checked match186).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62381,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62392,![0,1,2,3,5,4]⟩,⟨62394,![0,1,2,3,5,4]⟩,⟨61565,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61570,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61566,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 32,[⟨810,7091,6,true,true,61569⟩]⟩]

theorem match187 : passed cols frame174 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 810 1) :=
  (batch columns_checked frame174_checked match187).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,1,2,3,4,5]⟩,⟨61586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61583,![0,1,2,3,4,5]⟩,⟨61585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 16,[⟨811,7092,1,false,false,98⟩]⟩,
   ⟨.face 21,[⟨812,7093,1,false,false,128⟩]⟩,
   ⟨.face 24,[⟨813,7094,1,false,false,146⟩]⟩,
   ⟨.face 28,[⟨814,7095,1,false,false,170⟩]⟩,
   ⟨.face 29,[⟨815,7096,6,true,true,61585⟩]⟩]

theorem match188 : passed cols frame175 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 811 5) :=
  (batch columns_checked frame175_checked match188).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![2,3,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61592,![0,1,2,3,4,5]⟩]
        else ![⟨62174,![1,2,3,4,5,0]⟩,⟨62280,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62381,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62397,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 42,[⟨824,7115,6,true,true,61591⟩]⟩,
   ⟨.face 63,[⟨825,7121,4,false,false,366652⟩,⟨826,7122,6,false,false,61592⟩]⟩]

theorem match190 : passed cols frame176 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 824 3) :=
  (batch columns_checked frame176_checked match190).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62284,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61600,![0,1,2,3,4,5]⟩]
        else ![⟨62175,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,3,5,4]⟩,⟨62401,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 63,[⟨832,7145,5,false,false,192⟩]⟩]

theorem match192 : passed cols frame177 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 832 1) :=
  (batch columns_checked frame177_checked match192).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨62176,![1,2,3,4,5,0]⟩,⟨62285,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62397,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62400,![0,1,2,3,5,4]⟩,⟨62402,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61602,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61601,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups193 : List Group :=
  [⟨.face 34,[⟨833,7148,6,false,false,61602⟩]⟩,
   ⟨.face 49,[⟨834,7151,4,false,true,587⟩]⟩,
   ⟨.face 50,[⟨835,7154,6,false,false,61602⟩]⟩,
   ⟨.face 63,[⟨836,7159,4,true,true,287⟩]⟩]

theorem match193 : passed cols frame178 groups193 = true := by decide +kernel

theorem cover193 : Covers (List.range' 833 4) :=
  (batch columns_checked frame178_checked match193).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![2,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62286,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61604,![0,1,2,3,4,5]⟩,⟨61606,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61603,![0,1,2,3,4,5]⟩,⟨61605,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups194 : List Group :=
  [⟨.face 17,[⟨837,7162,6,false,false,61606⟩]⟩,
   ⟨.face 61,[⟨838,7166,5,true,true,370094⟩]⟩]

theorem match194 : passed cols frame179 groups194 = true := by decide +kernel

theorem cover194 : Covers (List.range' 837 2) :=
  (batch columns_checked frame179_checked match194).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61565,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61566,![0,1,3,4,5,2]⟩,⟨62398,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,2,4,5,3]⟩,⟨62404,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups196 : List Group :=
  [⟨.face 18,[⟨840,7174,0,true,true,109⟩,⟨841,7175,6,true,true,61625⟩]⟩,
   ⟨.face 49,[⟨842,7178,6,false,false,61626⟩]⟩,
   ⟨.face 59,[⟨843,7181,0,false,true,733⟩,⟨844,7182,6,false,false,61626⟩]⟩]

theorem match196 : passed cols frame180 groups196 = true := by decide +kernel

theorem cover196 : Covers (List.range' 840 5) :=
  (batch columns_checked frame180_checked match196).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![2,4,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,2,3,4,5]⟩,⟨62407,![0,1,2,3,4,5]⟩,⟨61632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups197 : List Group :=
  [⟨.face 2,[⟨845,7183,6,true,true,61631⟩]⟩,
   ⟨.face 9,[⟨846,7184,6,true,true,61631⟩]⟩,
   ⟨.face 35,[⟨847,7187,6,true,true,61631⟩]⟩]

theorem match197 : passed cols frame181 groups197 = true := by decide +kernel

theorem cover197 : Covers (List.range' 845 3) :=
  (batch columns_checked frame181_checked match197).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨62190,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61661,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62421,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61662,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups198 : List Group :=
  [⟨.face 9,[⟨848,7188,6,false,false,61666⟩]⟩]

theorem match198 : passed cols frame182 groups198 = true := by decide +kernel

theorem cover198 : Covers (List.range' 848 1) :=
  (batch columns_checked frame182_checked match198).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61667,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61672,![0,1,2,3,4,5]⟩]
        else ![⟨62192,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62407,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61668,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups199 : List Group :=
  [⟨.face 3,[⟨849,7191,3,false,false,22⟩]⟩,
   ⟨.face 33,[⟨850,7192,3,false,false,202⟩,⟨851,7193,6,true,true,61671⟩]⟩,
   ⟨.face 34,[⟨852,7196,6,true,true,61671⟩]⟩,
   ⟨.face 45,[⟨853,7199,3,false,false,226⟩]⟩]

theorem match199 : passed cols frame183 groups199 = true := by decide +kernel

theorem cover199 : Covers (List.range' 849 5) :=
  (batch columns_checked frame183_checked match199).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨62196,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62411,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61676,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62423,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61686,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62389,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61675,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61685,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups200 : List Group :=
  [⟨.face 2,[⟨854,7206,1,true,true,2⟩]⟩,
   ⟨.face 50,[⟨855,7213,1,true,true,290⟩]⟩]

theorem match200 : passed cols frame184 groups200 = true := by decide +kernel

theorem cover200 : Covers (List.range' 854 2) :=
  (batch columns_checked frame184_checked match200).transport (by decide +kernel)

def frame185 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61692,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61701,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61706,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62394,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61691,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61702,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame185_checked : validFrame frame185 = true := by decide +kernel

def groups201 : List Group :=
  [⟨.face 40,[⟨856,7214,0,true,false,625⟩,⟨857,7215,6,true,true,61705⟩]⟩]

theorem match201 : passed cols frame185 groups201 = true := by decide +kernel

theorem cover201 : Covers (List.range' 856 2) :=
  (batch columns_checked frame185_checked match201).transport (by decide +kernel)

def frame186 : Frame :=
  ⟨![2,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨61722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62307,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame186_checked : validFrame frame186 = true := by decide +kernel

def groups202 : List Group :=
  [⟨.face 2,[⟨858,7216,4,false,false,17⟩]⟩,
   ⟨.face 3,[⟨859,7217,6,true,true,61721⟩]⟩,
   ⟨.face 10,[⟨860,7218,4,true,false,449⟩,⟨861,7219,6,true,true,61721⟩]⟩,
   ⟨.face 13,[⟨862,7222,6,true,true,61721⟩]⟩,
   ⟨.face 14,[⟨863,7223,6,true,true,61721⟩]⟩,
   ⟨.face 15,[⟨864,7224,6,true,true,61721⟩]⟩]

theorem match202 : passed cols frame186 groups202 = true := by decide +kernel

theorem cover202 : Covers (List.range' 858 7) :=
  (batch columns_checked frame186_checked match202).transport (by decide +kernel)

def frame187 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62308,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62406,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,2,3,4,5]⟩,⟨61723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame187_checked : validFrame frame187 = true := by decide +kernel

def groups203 : List Group :=
  [⟨.face 16,[⟨865,7227,3,true,true,100⟩]⟩,
   ⟨.face 18,[⟨866,7228,3,true,true,112⟩,⟨867,7229,6,false,false,61724⟩]⟩,
   ⟨.face 30,[⟨868,7232,3,true,true,136⟩]⟩,
   ⟨.face 48,[⟨869,7237,6,false,false,61724⟩]⟩,
   ⟨.face 50,[⟨870,7240,6,false,false,61724⟩]⟩]

theorem match203 : passed cols frame187 groups203 = true := by decide +kernel

theorem cover203 : Covers (List.range' 865 6) :=
  (batch columns_checked frame187_checked match203).transport (by decide +kernel)

def frame188 : Frame :=
  ⟨![2,5,9,10,11],
   fun i b => (if b then ![⟨60843,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62418,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61733,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61754,![0,1,2,3,4,5]⟩]
        else ![⟨60844,![1,2,3,4,5,0]⟩,⟨62319,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61734,![0,1,3,4,5,2]⟩,⟨62429,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61753,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame188_checked : validFrame frame188 = true := by decide +kernel

def groups205 : List Group :=
  [⟨.face 61,[⟨874,7248,6,false,false,61754⟩]⟩]

theorem match205 : passed cols frame188 groups205 = true := by decide +kernel

theorem cover205 : Covers (List.range' 874 1) :=
  (batch columns_checked frame188_checked match205).transport (by decide +kernel)

def frame189 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62322,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62401,![0,2,3,4,5,1]⟩,⟨62421,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61756,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61766,![0,1,2,3,4,5]⟩]
        else ![⟨62209,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61755,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame189_checked : validFrame frame189 = true := by decide +kernel

def groups206 : List Group :=
  [⟨.face 11,[⟨875,7251,6,true,true,61765⟩]⟩,
   ⟨.face 43,[⟨876,7254,6,true,true,61765⟩]⟩]

theorem match206 : passed cols frame189 groups206 = true := by decide +kernel

theorem cover206 : Covers (List.range' 875 2) :=
  (batch columns_checked frame189_checked match206).transport (by decide +kernel)

def frame190 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨62210,![1,2,3,4,5,0]⟩,⟨62323,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62426,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61758,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61768,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61757,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61767,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame190_checked : validFrame frame190 = true := by decide +kernel

def groups207 : List Group :=
  [⟨.face 10,[⟨877,7259,4,true,true,65⟩]⟩,
   ⟨.face 41,[⟨878,7262,4,true,true,251⟩]⟩]

theorem match207 : passed cols frame190 groups207 = true := by decide +kernel

theorem cover207 : Covers (List.range' 877 2) :=
  (batch columns_checked frame190_checked match207).transport (by decide +kernel)

def frame191 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61255,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61668,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61770,![0,1,2,3,4,5]⟩]
        else ![⟨62211,![1,2,3,4,5,0]⟩,⟨61256,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61667,![0,2,3,4,5,1]⟩,⟨62427,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame191_checked : validFrame frame191 = true := by decide +kernel

def groups208 : List Group :=
  [⟨.face 50,[⟨879,7267,0,true,false,412909⟩,⟨880,7268,6,true,true,61769⟩]⟩,
   ⟨.face 63,[⟨881,7271,3,false,false,334⟩]⟩]

theorem match208 : passed cols frame191 groups208 = true := by decide +kernel

theorem cover208 : Covers (List.range' 879 3) :=
  (batch columns_checked frame191_checked match208).transport (by decide +kernel)

def frame192 : Frame :=
  ⟨![3,4,6,7,9],
   fun i b => (if b then ![⟨62219,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62384,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62444,![0,1,2,3,4,5]⟩,⟨62445,![0,1,2,3,4,5]⟩,⟨61824,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61823,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame192_checked : validFrame frame192 = true := by decide +kernel

def groups209 : List Group :=
  [⟨.face 63,[⟨882,7277,5,true,true,426430⟩]⟩]

theorem match209 : passed cols frame192 groups209 = true := by decide +kernel

theorem cover209 : Covers (List.range' 882 1) :=
  (batch columns_checked frame192_checked match209).transport (by decide +kernel)

def frame193 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61828,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61827,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame193_checked : validFrame frame193 = true := by decide +kernel

def groups210 : List Group :=
  [⟨.face 48,[⟨883,7278,6,false,false,61828⟩]⟩,
   ⟨.face 59,[⟨884,7281,2,true,true,357⟩]⟩]

theorem match210 : passed cols frame193 groups210 = true := by decide +kernel

theorem cover210 : Covers (List.range' 883 2) :=
  (batch columns_checked frame193_checked match210).transport (by decide +kernel)

def frame194 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62387,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61834,![0,1,2,3,4,5]⟩]
        else ![⟨62221,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62433,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62447,![0,1,2,3,5,4]⟩,⟨62448,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61833,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame194_checked : validFrame frame194 = true := by decide +kernel

def groups211 : List Group :=
  [⟨.face 36,[⟨885,7284,6,true,true,61833⟩]⟩,
   ⟨.face 63,[⟨886,7289,1,false,false,368⟩]⟩]

theorem match211 : passed cols frame194 groups211 = true := by decide +kernel

theorem cover211 : Covers (List.range' 885 2) :=
  (batch columns_checked frame194_checked match211).transport (by decide +kernel)

def frame195 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨62235,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61904,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62348,![1,2,3,4,5,0]⟩,⟨62399,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62443,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61903,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame195_checked : validFrame frame195 = true := by decide +kernel

def groups212 : List Group :=
  [⟨.face 63,[⟨887,7292,5,true,true,192⟩]⟩]

theorem match212 : passed cols frame195 groups212 = true := by decide +kernel

theorem cover212 : Covers (List.range' 887 1) :=
  (batch columns_checked frame195_checked match212).transport (by decide +kernel)

def frame196 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62400,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61906,![0,1,2,3,4,5]⟩]
        else ![⟨62236,![1,2,3,4,5,0]⟩,⟨62349,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62453,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62459,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61905,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame196_checked : validFrame frame196 = true := by decide +kernel

def groups213 : List Group :=
  [⟨.face 38,[⟨888,7295,6,true,true,61905⟩]⟩,
   ⟨.face 54,[⟨889,7298,6,true,true,61905⟩]⟩,
   ⟨.face 63,[⟨890,7301,4,false,false,287⟩]⟩]

theorem match213 : passed cols frame196 groups213 = true := by decide +kernel

theorem cover213 : Covers (List.range' 888 3) :=
  (batch columns_checked frame196_checked match213).transport (by decide +kernel)

def frame197 : Frame :=
  ⟨![4,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62431,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61936,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,1,2,3,4,5]⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨61935,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame197_checked : validFrame frame197 = true := by decide +kernel

def groups214 : List Group :=
  [⟨.face 45,[⟨891,7304,6,false,false,61936⟩]⟩]

theorem match214 : passed cols frame197 groups214 = true := by decide +kernel

theorem cover214 : Covers (List.range' 891 1) :=
  (batch columns_checked frame197_checked match214).transport (by decide +kernel)

def frame198 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61985,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61990,![0,1,2,3,4,5]⟩]
        else ![⟨62254,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62445,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62465,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61986,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61989,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame198_checked : validFrame frame198 = true := by decide +kernel

def groups215 : List Group :=
  [⟨.face 33,[⟨892,7307,6,true,true,61989⟩]⟩,
   ⟨.face 41,[⟨893,7308,2,false,false,249⟩,⟨894,7309,2,true,false,633⟩,⟨895,7310,6,true,true,61989⟩]⟩,
   ⟨.face 42,[⟨896,7313,6,true,true,61989⟩]⟩,
   ⟨.face 44,[⟨897,7316,2,false,false,243⟩]⟩,
   ⟨.face 46,[⟨898,7319,2,false,false,255⟩]⟩]

theorem match215 : passed cols frame198 groups215 = true := by decide +kernel

theorem cover215 : Covers (List.range' 892 7) :=
  (batch columns_checked frame198_checked match215).transport (by decide +kernel)

def frame199 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨62256,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61675,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62467,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62474,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61676,![1,2,3,4,5,0]⟩,⟨62447,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame199_checked : validFrame frame199 = true := by decide +kernel

def groups216 : List Group :=
  [⟨.face 44,[⟨899,7322,6,false,false,61996⟩]⟩,
   ⟨.face 46,[⟨900,7325,6,false,false,61996⟩]⟩,
   ⟨.face 63,[⟨901,7328,1,true,true,368⟩]⟩]

theorem match216 : passed cols frame199 groups216 = true := by decide +kernel

theorem cover216 : Covers (List.range' 899 3) :=
  (batch columns_checked frame199_checked match216).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188, ``cover190, ``cover192, ``cover193, ``cover194, ``cover196, ``cover197, ``cover198, ``cover199, ``cover200, ``cover201, ``cover202, ``cover203, ``cover205, ``cover206, ``cover207, ``cover208, ``cover209, ``cover210, ``cover211, ``cover212, ``cover213, ``cover214, ``cover215, ``cover216] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame200 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61691,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62471,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62001,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62006,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61692,![1,2,3,4,5,0]⟩,⟨62451,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62002,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62005,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame200_checked : validFrame frame200 = true := by decide +kernel

def groups217 : List Group :=
  [⟨.face 44,[⟨902,7329,0,false,false,265⟩]⟩]

theorem match217 : passed cols frame200 groups217 = true := by decide +kernel

theorem cover217 : Covers (List.range' 902 1) :=
  (batch columns_checked frame200_checked match217).transport (by decide +kernel)

def frame201 : Frame :=
  ⟨![5,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62424,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62476,![0,1,2,3,4,5]⟩,⟨62016,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62366,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62462,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame201_checked : validFrame frame201 = true := by decide +kernel

def groups218 : List Group :=
  [⟨.face 22,[⟨903,7330,3,false,false,136⟩]⟩,
   ⟨.face 62,[⟨904,7333,6,true,true,62015⟩]⟩]

theorem match218 : passed cols frame201 groups218 = true := by decide +kernel

theorem cover218 : Covers (List.range' 903 2) :=
  (batch columns_checked frame201_checked match218).transport (by decide +kernel)

def frame202 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62368,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62454,![1,2,3,4,5,0]⟩,⟨62464,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62020,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,4,5]⟩,⟨62019,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame202_checked : validFrame frame202 = true := by decide +kernel

def groups219 : List Group :=
  [⟨.face 26,[⟨905,7334,2,true,true,159⟩,⟨906,7335,6,false,false,62020⟩]⟩,
   ⟨.face 56,[⟨907,7340,6,false,false,62020⟩]⟩]

theorem match219 : passed cols frame202 groups219 = true := by decide +kernel

theorem cover219 : Covers (List.range' 905 3) :=
  (batch columns_checked frame202_checked match219).transport (by decide +kernel)

def frame203 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨62265,![1,2,3,4,5,0]⟩,⟨62377,![1,2,3,4,5,0]⟩,⟨61757,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62475,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62048,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61758,![1,2,3,4,5,0]⟩,⟨62459,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62047,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame203_checked : validFrame frame203 = true := by decide +kernel

def groups220 : List Group :=
  [⟨.face 46,[⟨908,7343,4,false,true,665⟩,⟨909,7344,6,false,false,62048⟩]⟩]

theorem match220 : passed cols frame203 groups220 = true := by decide +kernel

theorem cover220 : Covers (List.range' 908 2) :=
  (batch columns_checked frame203_checked match220).transport (by decide +kernel)

def frame204 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61509,![1,2,3,4,5,0]⟩,⟨62430,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61979,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62050,![0,1,2,3,4,5]⟩]
        else ![⟨62266,![1,2,3,4,5,0]⟩,⟨61510,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61980,![1,2,3,4,5,0]⟩,⟨62476,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame204_checked : validFrame frame204 = true := by decide +kernel

def groups221 : List Group :=
  [⟨.face 54,[⟨910,7347,6,true,true,62049⟩]⟩,
   ⟨.face 61,[⟨911,7350,6,true,true,62049⟩]⟩]

theorem match221 : passed cols frame204 groups221 = true := by decide +kernel

theorem cover221 : Covers (List.range' 910 2) :=
  (batch columns_checked frame204_checked match221).transport (by decide +kernel)

def frame205 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62267,![1,2,3,4,5,0]⟩,⟨61515,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62460,![1,2,3,4,5,0]⟩,⟨61985,![1,2,3,4,5,0]⟩,⟨62477,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61516,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61986,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame205_checked : validFrame frame205 = true := by decide +kernel

def groups222 : List Group :=
  [⟨.face 27,[⟨912,7353,6,false,false,62052⟩]⟩,
   ⟨.face 58,[⟨913,7356,2,false,true,735⟩,⟨914,7357,6,false,false,62052⟩]⟩,
   ⟨.face 61,[⟨915,7360,6,false,false,62052⟩]⟩]

theorem match222 : passed cols frame205 groups222 = true := by decide +kernel

theorem cover222 : Covers (List.range' 912 4) :=
  (batch columns_checked frame205_checked match222).transport (by decide +kernel)

def frame206 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨61103,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61771,![1,2,3,4,5,0]⟩,⟨61913,![1,2,3,4,5,0]⟩,⟨62474,![1,2,3,4,5,0]⟩,⟨62025,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62054,![0,1,2,3,4,5]⟩]
        else ![⟨61104,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61772,![1,2,3,4,5,0]⟩,⟨61914,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62026,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62053,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame206_checked : validFrame frame206 = true := by decide +kernel

def groups223 : List Group :=
  [⟨.face 62,[⟨916,7363,6,true,true,62053⟩]⟩]

theorem match223 : passed cols frame206 groups223 = true := by decide +kernel

theorem cover223 : Covers (List.range' 916 1) :=
  (batch columns_checked frame206_checked match223).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover217, ``cover218, ``cover219, ``cover220, ``cover221, ``cover222, ``cover223] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section SumComplete626
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumStress626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked626_00
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked626_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch626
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
  (Covers.append (Covers.append (Covers.append (Covers.append cover168 (Covers.append cover169 cover170)) (Covers.append cover171 (Covers.append cover172 cover173))) (Covers.append (Covers.append cover174 (Covers.append cover175 cover176)) (Covers.append cover177 (Covers.append cover178 cover179)))) (Covers.append (Covers.append (Covers.append cover180 (Covers.append cover181 cover182)) (Covers.append cover183 (Covers.append cover184 cover185))) (Covers.append (Covers.append cover186 (Covers.append cover187 cover188)) (Covers.append cover189 (Covers.append cover190 cover191)))))

theorem packet8_covered : Covers packet8 :=
  (Covers.append (Covers.append (Covers.append (Covers.append cover192 (Covers.append cover193 cover194)) (Covers.append cover195 (Covers.append cover196 cover197))) (Covers.append (Covers.append cover198 (Covers.append cover199 cover200)) (Covers.append cover201 (Covers.append cover202 cover203)))) (Covers.append (Covers.append (Covers.append cover204 (Covers.append cover205 cover206)) (Covers.append cover207 (Covers.append cover208 cover209))) (Covers.append (Covers.append cover210 (Covers.append cover211 cover212)) (Covers.append cover213 (Covers.append cover214 cover215)))))

theorem packet9_covered : Covers packet9 :=
  (Covers.append (Covers.append (Covers.append cover216 cover217) (Covers.append cover218 cover219)) (Covers.append (Covers.append cover220 cover221) (Covers.append cover222 (Covers.append cover223 cover224))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered (Covers.append packet3_covered packet4_covered))) (Covers.append (Covers.append packet5_covered packet6_covered) (Covers.append packet7_covered (Covers.append packet8_covered packet9_covered))))

theorem complete : Covers (List.range 919) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch626

-- cert29 section MultiArith626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete626

/-! Interpret the four determinant blocks of the point 626 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary626 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup626.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup626.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace626.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts626.bindings base B r
  have low' : Trace414.Low (MinorProducts626.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts626.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts626.truth base B r,MinorProducts626.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts626.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace626.sound prod
    (SumBatch626.all SumBatch626.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section MultiEnd626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace626
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith626

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace626
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x6eb928420,0x63828000) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace626

-- cert29 section Point626Section
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio626Keys
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd626

/-! Qualitative permanence for all 4 signed applications of point 626.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point626Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio626Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace626.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem four :
    keys.length = 4 ∧ keys.Nodup ∧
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
  for decl in #[``resolved, ``end_to_end, ``four, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point626Section

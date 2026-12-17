import Maths.SixSpeciesClassification.Hybrid.DualRefute1441
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
import Maths.SixSpeciesClassification.Hybrid.LastThreeConnective
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

-- cert35 section MultiRefute1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1441 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section MultiPrefix1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4303
def cramer : Clauses := (raw.drop 4303).take 211
def walls : Clauses := (raw.drop 4514).take 141
def columns : Clauses := (raw.drop 4655).take 232
def incidence : Clauses := (raw.drop 4887).take 2011
def gains : Clauses := (raw.drop 6898).take 900
def ordered : Clauses := (raw.drop 7798).take 113
def connected : Clauses := (raw.drop 7911).take 1358
def saturation : Clauses := (raw.drop 9269).take 144
def portfolios : Clauses := raw.drop 9413
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9414 ∧
    weak.length = 4303 ∧
    cramer.length = 211 ∧
    walls.length = 141 ∧
    columns.length = 232 ∧
    incidence.length = 2011 ∧
    gains.length = 900 ∧
    ordered.length = 113 ∧
    connected.length = 1358 ∧
    saturation.length = 144 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9414 := by decide +kernel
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
  refine join 4303 h0 ?_
  refine join 211 h1 ?_
  rw [List.drop_drop]
  refine join 141 h2 ?_
  rw [List.drop_drop]
  refine join 232 h3 ?_
  rw [List.drop_drop]
  refine join 2011 h4 ?_
  rw [List.drop_drop]
  refine join 900 h5 ?_
  rw [List.drop_drop]
  refine join 113 h6 ?_
  rw [List.drop_drop]
  refine join 1358 h7 ?_
  rw [List.drop_drop]
  refine join 144 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section MultiGraph1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1441.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section MultiPortfolio1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1441 excludes subsets of the given
8-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1441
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioDualResident.group .p1441))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioDualResident.key .p1441) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioDualResident.not_saturated .p1441 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioDualResident.key .p1441) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioDualResident.key .p1441) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1441

-- cert35 section MultiTrace1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1441

/-! One group of 8 faces at point 1441. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62604,520577,568460,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1662,2922,4182,20562,21822,23082,24342,1702,2962,4222,20602,21862,23122,24382,1942,3202,4462,20842,22102,23362,24622,41002,
    42262,1962,3222,4482,20862,22122,23382,24642,41022,42282,26162,28682,43802,45062,2242,3502,4762,21142,22402,23662,24922,41302,
    42562,61462,2262,3522,4782,21162,22422,23682,24942,41322,61482,2302,21202,41362,42622,61522,2382,3642,4902,21282,22542,23802,
    25062,41442,42702,61602,403,1663,2923,4183,5443,6703,7963,9223,10483,11743,13003,14263,15523,16783,18043,19303,20563,21823,
    23083,24343,26863,345644,345645,345646,266264,266265,266266,186884,186885,186886,107504,29383,30643,31903,33163,34423,35683,36943,38203,39463,
    40723,41983,43243,44503,45763,47023,48283,49543,50803,52063,53323,54583,55843,57103,58363,59623,60883,62143,63403,64663,65923,67183,
    68443,69703,70963,72223,73483,74743,76003,77263,78523,409,443,1703,2963,4223,5483,6743,8003,9263,10523,11783,13043,14303,
    15563,16823,18083,19343,20603,21863,23123,24383,25643,26903,29423,30683,31943,33203,34463,35723,36983,38243,39503,40763,42023,43283,
    360804,360805,360806,281424,281425,281426,202044,202045,202046,122664,44543,45803,47063,48323,49583,50843,52103,53363,54623,55883,57143,58403,
    59663,60923,62183,63443,380964,380965,380966,301584,301585,301586,222204,222205,222206,142824,142825,142826,63444,63445,63448,64703,65963,67223,
    68483,69743,71003,72263,73523,74783,76043,77303,78563,449,683,1943,3203,4463,5723,6983,8243,9503,10763,12023,13283,14543,
    15803,17063,18323,19583,20843,22103,23363,24623,25883,27143,28403,29663,30923,32183,33443,34703,35963,37223,38483,39743,41003,42263,
    362304,362305,362306,282924,282925,282926,203544,203545,203546,124164,124165,124166,44784,44785,44786,44787,44788,46043,47303,48563,49823,51083,
    52343,53603,54863,56123,57383,58643,59903,61163,62423,63683,64943,66203,67463,68723,69983,71243,72503,73763,75023,76283,77543,78803,
    689,703,1963,3223,4483,5743,7003,8263,9523,10783,12043,13303,14563,15823,17083,18343,19603,20863,22123,23383,24643,25903,
    27163,28423,29683,30943,32203,33463,34723,35983,37243,38503,39763,41023,42283,43543,46063,47323,48583,49843,51103,52363,53623,54883,
    56143,57403,58663,59923,61183,379964,379965,379966,300584,300585,300586,221204,221205,221206,141824,141825,141826,62444,62445,62447,63703,64963,
    66223,67483,68743,70003,71263,72523,73783,75043,76303,77563,78823,709,983,2243,3503,4763,6023,7283,8543,9803,11063,12323,
    13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,28703,29963,31223,32483,33743,35003,36263,37523,38783,40043,
    41303,42563,43823,45083,46343,47603,48863,50123,51383,52643,53903,55163,56423,57683,58943,60203,61463,63983,65243,66503,67763,69023,
    70283,389064,389065,389066,309684,309685,309686,230304,230305,230306,150924,150925,150926,71544,71545,71546,71548,72803,74063,75323,76583,77843,
    79103,989,1003,2263,3523,4783,6043,7303,8563,9823,11083,12343,13603,14863,16123,17383,18643,19903,21163,22423,23683,24943,
    26203,27463,28723,29983,31243,32503,33763,35023,36283,37543,38803,40063,41323,42583,43843,45103,46363,47623,48883,50143,51403,52663,
    53923,55183,56443,57703,58963,60223,61483,380264,380265,380266,300884,300885,300886,221504,221505,221506,142124,142125,142126,62744,62745,62746,
    62747,65263,66523,67783,69043,70303,71563,72823,74083,75343,76603,77863,79123,1009,1043,2303,3563,4823,6083,7343,8603,9863,
    11123,12383,13643,14903,16163,17423,18683,19943,21203,22463,23723,24983,26243,27503,28763,30023,31283,32543,33803,35063,36323,37583,
    38843,40103,41363,42623,43883,361404,361405,361406,282024,282025,282026,202644,202645,202646,123264,123265,123266,43884,43886,43888,45143,46403,
    47663,48923,50183,51443,52703,53963,55223,56483,57743,59003,60263,61523,62783,64043,381564,381565,381566,302184,302185,302186,222804,222805,
    222806,143424,143425,143426,64044,64046,64048,65303,67823,69083,70343,71603,72863,74123,75383,76643,77903,79163,1049,1123,2383,3643,
    4903,6163,7423,8683,9943,11203,12463,13723,14983,16243,17503,18763,20023,21283,22543,23803,25063,26323,343844,343845,343846,264464,
    264465,264466,185084,185085,185086,105704,105705,105706,26324,26326,26327,27583,28843,30103,31363,32623,33883,35143,36403,37663,38923,40183,
    41443,42703,43963,45223,46483,47743,49003,50263,51523,52783,54043,55303,56563,57823,59083,60343,61603,62863,64123,65383,66643,384164,
    384165,384166,304784,304785,304786,225404,225405,225406,146024,146025,146026,66644,66645,66647,67903,69163,70423,72943,74203,75463,76723,77983,
    79243,1129,33,2553,3813,5073,6333,7593,8853,10113,11373,12633,13893,15153,16413,17673,18933,20193,21453,22713,23973,25233,
    26493,27753,29013,30273,31533,32793,34053,35313,36573,37833,39093,40353,41613,42873,44133,45393,46653,47913,49173,50433,51693,52953,
    54213,55473,56733,57993,59253,60513,61773,63033,64293,65553,66813,68073,69333,70593,71853,73113,74373,75633,76893,78153,39,53,
    1313,3833,5093,6353,7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,29033,
    30293,31553,32813,34073,35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,56753,
    58013,59273,60533,61793,63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,73,1333,2593,5113,
    6373,7633,8893,10153,11413,12673,13933,15193,16453,17713,18973,20233,21493,22753,24013,25273,26533,27793,29053,30313,31573,32833,
    34093,35353,36613,37873,39133,40393,41653,42913,44173,45433,46693,47953,49213,50473,51733,52993,54253,55513,56773,58033,59293,60553,
    61813,63073,64333,65593,66853,68113,69373,70633,71893,73153,74413,75673,76933,78193,79,333,1593,2853,4113,5373,6633,7893,
    9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,26793,28053,29313,30573,31833,33093,34353,35613,36873,
    38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,54513,55773,57033,58293,59553,60813,62073,63333,64593,
    65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,353,1613,2873,4133,5393,6653,7913,9173,10433,11693,
    12953,14213,15473,16733,17993,19253,20513,23033,24293,25553,26813,28073,29333,30593,31853,33113,34373,35633,36893,38153,39413,40673,
    41933,43193,44453,45713,46973,48233,49493,50753,52013,53273,54533,55793,57053,58313,59573,60833,62093,63353,64613,65873,67133,68393,
    69653,70913,72173,73433,74693,75953,77213,78473,359,373,1633,2893,4153,5413,6673,7933,9193,10453,11713,12973,14233,15493,
    16753,18013,19273,20533,21793,24313,25573,26833,28093,29353,30613,31873,33133,34393,35653,36913,38173,39433,40693,41953,43213,44473,
    45733,46993,48253,49513,50773,52033,53293,54553,55813,57073,58333,59593,60853,62113,63373,64633,65893,67153,68413,69673,70933,72193,
    73453,74713,75973,77233,78493,379,393,1653,2913,4173,5433,6693,7953,9213,10473,11733,12993,14253,15513,16773,18033,19293,
    20553,21813,23073,25593,26853,28113,29373,30633,31893,33153,34413,35673,36933,38193,39453,40713,41973,43233,44493,45753,47013,48273,
    49533,50793,52053,53313,54573,55833,57093,58353,59613,60873,62133,63393,64653,65913,67173,68433,69693,70953,72213,73473,74733,75993,
    77253,78513,399,653,1913,3173,4433,5693,6953,8213,9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,
    24593,25853,27113,28373,29633,30893,32153,33413,34673,35933,37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,
    53573,54833,56093,57353,58613,59873,61133,62393,63653,64913,66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,78773,659,
    673,1933,3193,4453,5713,6973,8233,9493,10753,12013,13273,14533,15793,17053,18313,19573,20833,22093,23353,24613,25873,27133,
    28393,29653,30913,32173,33433,34693,35953,37213,38473,39733,40993,43513,44773,46033,47293,48553,49813,51073,52333,53593,54853,56113,
    57373,58633,59893,61153,62413,63673,64933,66193,67453,68713,69973,71233,72493,73753,75013,76273,77533,78793,679,973,2233,3493,
    4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,23653,24913,26173,27433,28693,29953,31213,
    32473,33733,34993,36253,37513,38773,40033,41293,42553,43813,45073,46333,47593,48853,50113,51373,52633,53893,55153,56413,57673,58933,
    60193,62713,63973,65233,66493,67753,69013,70273,71533,72793,74053,75313,76573,77833,79093,979 ]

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

theorem portfolio_checked : MultiPortfolio1441.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x6e5c70850,0x4c1c50000) t arithmetic) :
    WallInput.Required (0x6e5c70850,0x4c1c50000) :=
  MultiPortfolio1441.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section MultiCramer1441
-- Generated by generate.py from the portfolio core at 1441 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1441
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x6e5c70850,0x4c1c50000)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x91d535482e7c86807b3cd9c292abc2490509923c3148957891cca04825e7915d0f47b65692a32d48fc7492339c488ce391c40b481d5291547a47adc190e4e9473e30929a9848f3df922b0748844e91bb764814bd914be547a52c906cc346c60a92920348eb4a922272487bb991b2e1480c28914350479c9790d3bf472d068ff49d464de492896e48e2b59219dd48732491aa4c4803938bffef425936913abb47940285e6013c3f4890cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x924e0448a74b8ca3a742fcee92b500490e4792456f489eb691d5de482f258c2b814284c892ac6b4905b2923cda48962191cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d5906d6c46c6b39292ac48ebf392231b487c6291b38a480cd19143f9479d4090d468472daf8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d8c9a6942f3b0
        else
          if p < 3 then
            0x92476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792a52848fe6f923597488ede91c606481f4d91567547afbc92c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a8929bea48f531922c594885a091bcc848160f914d3747a67e92c62a491f7192bd954916dc
          else
            0x86090b3c625292a3e348fd2a923452488d9991c4c1481e0891553047ae7790e59f473ee6929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a473651906d7946c6c09292b948ec00922328487c6f91b397480cde914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a91d8824831c992c82549216c92bf904918d7924fff48a94692b6fb491042
      else
        if p < 6 then
          if p < 5 then
            0x91d73d48308492adca490711923e3948978091cea84827ef915f1747b85e92a53548fe7c91c613481f5a90e6f147403892c6e049202792be4b491792924eba48a80192b5b6490efd91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b5929bf748f53e91bcd548161c90ddb34736fa92c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec38c9b1f42f46691d5eb482f3292ac784905bf923ce748962e91cd5648269d8c22f9427c40915dc547b70c
          else
            0x91ce0c482753915e7b47b7c2929c0448f54b922c734885ba914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a1678c9dc342f70a91d88f4831d68683d53cdd1c92c83249217992bf9d4918e492500c48a95392b70849104f91d7e648312d92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa92b65f490fa6
        else
          if p < 7 then
            0x92c83f49218692bfaa4918f192501948a96092b71549105c92478448a0cb91d7f348313a92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe899235b1488ef891568f47afd690e6fe47404592c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7991d6a1482fe892ad2e490675923d9d4896e4
          else
            0x915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a18191d8a94831f092c7a34920ea92bf0e491855924f7d48a8c492b679490fc091d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab292c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be49110592482d48a17491d89c4831e38c2e3f428786
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107691d80d48315492ae9a4907e1923f0948985091cf784828bf
          else
            0x8bb369420cb086090c3c6253805eaf36b7f692a3e448fd2b923453488d9a91c4c2481e098c1a654273ac91553147ae788600773c59be90e5a0473ee78b3b4341948a7fe689363fd0929b4f48f496922bbe4885058c816142daa891bc2d4815748c11d0426b178667733cc0ba914c9c47a5e390dd0b473652906d7a46c6c19292ba48ec01922329487c7091b398480cdf8c093b426282914407479d4e90d476472dbd8b2a194183607fd55f362ea69064e546be2c8ff554464e9b92ca7b4923c2
        else
          if p < 11 then
            0x92ad22490669923d914896d891ce004827478c23a3427cea915e6f47b7b692a48d48fdd49234fc488e4391c56b481eb29155da47af2190e649473f90929bf848f53f922c674885ae91bcd648161d90ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec48c9b2042f46791d5ec482f338c2b8f4284d68681323cda7992ac794905c0923ce848962f8c928b42ebd291cd5748269e8c22fa427c4186789d3cd1e4915dc647b70d
          else
            0x92b70949105092477848a0bf8c9d1b42f66291d7e748312e86832d3cdc7492ae744907bb923ee348982a91cf524828998c24f5427e3c915fc147b90892c78a4920d192bef549183c924f6448a8ab8ca50742fe4e92b660490fa79246cf48a01691d73e48308592adcb490712923e3a48978191cea94827f0915f1847b85f92a53648fe7d9235a5488eec91c614481f5b91568347afca90e6f247403992c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc
      else
        if p < 14 then
          if p < 13 then
            0x915e7c47b7c38bb41f420d66805f6536b8ac92a49a48fde1923509488e5091c578481ebf9155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b91d8904831d78c2e3342877a8683d63cdd1d92c83349217a92bf9e4918e592500d48a954
          else
            0x92c7974920de92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a0238c9c7f42f5c691d74b4830928c2cee4286358682913cdbd892add849071f923e4748978e91ceb64827fd915f2547b86c92a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f8ca46b42fdb292b5c4490f0b924633489f7a91d6a2482fe98c2c4542858c92ad2f490676923d9e4896e58c934142ec8891ce0d4827548679533cd29a
        else
          if p < 15 then
            0x91569d47afe492ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71891d89d4831e48c2e404287878683e33cdd2a92c84049218792bfab4918f292501a48a9618ca5bd42ff0492b71649105d92478548a0cc91d7f448313b8c2d974286de92ae814907c8923ef04898378c949342edda91cf5f4828a6867aa53cd3ec915fce47b9158bb571420eb88060b736b9fe
          else
            0x92517948aac092c8f649223d92c0614919a89250d048aa178ca67342ffba92b7cc49111392483b48a18291d8aa4831f18c2e4d42879492c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3915fdb47b92292c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a03091d75848309f92ade549072c923e5448979b91cec348280a915f3247b87992a55048fe979235bf488f0691c62e481f75
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c91d8c448320b8c2e674287ae92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b59250dd48aa2492b7d949112092484848a18f91d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a51
          else
            0x90e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b91d6a3482fea92ad30490677923d9f4896e691ce0e4827558c23b1427cf8915e7d47b7c492a49b48fde292350a488e5191c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc91bce448162b90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada
        else
          if p < 19 then
            0x8683e43cdd2b92c84149218892bfac4918f392501b48a96292b71749105e92478648a0cd8c9d2942f67091d7f548313c92ae824907c9923ef148983891cf604828a78c2503427e4a915fcf47b916860b153c645c92c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a02491d74c48309392add9490720923e4848978f8c93eb42ed3291ceb74827fe8c245a427da18679fd3cd344915f2647b86d92a54448fe8b9235b3488efa91c622481f6991569147afd8
          else
            0x92c84e49219592bfb949190092502848a96f92b72449106b91d80248314992ae8f4907d6923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692ade649072d923e5548979c91cec448280b92a55148fe9891c62f481f7690e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a1768c9dd242f71991d89e4831e58c2e41428788
      else
        if p < 22 then
          if p < 21 then
            0x91d8c548320c86840b3cdd5292ca5649239d92c9ad4922f492c118491a5f92518748aace92c90449224b92c06f4919b69250de48aa258ca68142ffc892b7da49112192484948a19091d8b84831ff92c85b4921a292bfc649190d92503548a97c92b73149107891d80f48315692ae9c4907e3923f0b48985291cf7a4828c1915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18391d8ab4831f2
          else
            0x915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a03291d75a4830a192ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f0891569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d8c9df942f740
        else
          if p < 23 then
            0x8683ff3cdd4692c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e891d81048315792ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac292c8f849223f92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a18491d8ac4831f38c2e4f42879692c84f49219692bfba49190192502948a97092b72549106c92479448a0db91d80348314a92ae904907d7923eff48984691cf6e4828b5
          else
            0x92ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc92c91249225992c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d8c2e694287b092ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a1918c9ded42f73491d8b94832008c2e5c4287a3
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x92c9c949231092c134491a7b9251a348aaea92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a91d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b932
          else
            0x3bcfb736255a307afd8ab13c3b60267f5c82300b6c2a610f8a41ab7eecf17942942447218427bd34d6a778d3037328a692ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b9
        else
          if p < 27 then
            0x8681cd8c9326867938420d4b805f4a42db433cc1558ba2da3cda6b8c927d3cd1d6420ca23c624536b7e842e32f866ffa8baac63c59b080560c3bea1f7a3c1e42da9a8667658ba231804d773b71f979c3f88c78be3cb81785ef3f369e29857fae30843b3af9d38c2ad88c91d48c22438677e68bb2b236b73f8c893f4272f5866f518baa1d36aeaa8b3a8c363f1942d9f1426a6041facf804cce8ac26635c6f342d15c3cb76e41f23a8044394182a97fd4a88a4a4086559241e9a53694eb417a14
          else
            0x8c2ce042ed23427d92420e018060004274fd4195db7fe7da42fda48c2c3742ec7a3cd28c420d58805f57426bbf418c9d8ca3b44284d586789c420caf36b7f542e33c8c1a6442041a4194898590e5363fcf7a3c2b8c81608c11cf8ba23e418bf436373a308cdd411c632a72ef8c78cb4262818b99a93bd9027fd55e30844840a43d42ff9242f6fd42876c3cdd0f8ca5a242f6548c2d7c3cdc6642edbf3cd3d18bb55636b9e38ca4f98c9c648c2cd342e4813cca938bac1836b0a542fd978c9bbb
      else
        if p < 30 then
          if p < 29 then
            0x43007c42ffd38c9df74287ad8684098ca72842ffc642f7314287a042ff1d4286f742edf33cd4058bb58a36ba178ca71b8ca67242f7243cdd3642fe6742864142ed3d3cd34f8bb4d44300558683e28ca5bc42f66e8c2d9642edd9867aa48bb5703c645a8060b68ca5138c9c7e8c2ced42ed308679fb8bb4c780600d42e49b8bac328592443096d142fdb18c9bd542858b8c93403cd2998609c136b8ab42db5d8ba2f48589064287798ca5af4286d08c9485427e3b867a978bb56336b9f042fe4d
          else
            0x4286283cdbcb42ed24427d933cd336420e028060018c8b488c1bb78bac2636b0b34195dc7fe7db8ca45e42f51042857f3cdb2242ec7b3cd28d420d59805f588c8a9f8670b18bab7d36b00a8b3bec3640798c820a8c127986681c418c9e7fde9d8ac3c63cc94f8baad480561a8590e67a3c2c41fb863c512936a6cc418bf53be19836373b308cde8ac31d7f6e6379c4062a72f042d213865ede41f2f13c4894369e373bd90330844985102b35bf1579bb717411148a4af784a09a7ef63d29faca
        else
          if p < 31 then
            0x8ca5d78c9d428c2db142edf43cd4068bb58b36ba1843006342f7253cdd3742ff118c9d358683478c94a0867ab2420ec58060c48ca5218c9c8c8c2cfb86829e42ed3e3cd3508bb4d536b9628c8b628671744205873cdc813c645b42ed318679fc8bb4c8860a6b80600e8c8b553ccaae42057a36b0c08592453096d242f51d8681e88609c242e3f38670be3c5a748056d03beae37a3ce28c82173cc17041fc3c3c51df36a782858907308d943b72bd8c2d8a8c9486867a988bb56436b9f142f5b9
          else
            if p < 32 then
              0x8c2db242edf5427e64420ed38060d28ca71d8ca67442f7264287953cdd3842ff128c2da542ede83cd3fa420ec68060c542fe6942ed3f427dae3cd3518c1bd28b3cb08ca5be4286df867aa6420eb936b9ff8c9c808c2cef8bb4c9860a6c80600f42e49d42750c42057b8b3ca37fe7e97a3d8c42fdb38c9bd78c2c468c93423cd29b8bb4208609c3805f6642e3f48c1b1c4204d285919d3640877a3ce342db5f426bce8b33658589087fdeab411d1b8c9df886840a42ffc742f7324287a13cdd44
            else
              0x4300818ca6918c9dfc8c2e6b8ca74643008042ffd78c9dfb86840d4300738ca6838c9dee8c2e5d86840042ff214286fb42edf73cd4098bb58e8ca7383cdd538ca5d98c9d448c2db342edf6867ac18bb58d8060d343006542f7278683f242ff138c9d374286ed8c94a23cd3fb860b2336ba0d8ca5238c9c8e8c2cfd42ed40867a0b8bb4d7860a7a80601d8c8b644205893beb9b8c2e688ca72a42f7334287a23cdd4542ff1f

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62603 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62603 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1441

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1441 (table)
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

theorem cramer_checked : cramer.length = 211 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section WallGroup1441
-- Generated by generate.py from 1441 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1441

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1441
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1441 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4515 through 4544.
def bundle0 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60521,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60521,false)]⟩,
   ⟨2,[(835,false),(60521,false)]⟩,
   ⟨3,[(836,false),(60521,false)]⟩,
   ⟨4,[(837,false),(60521,false)]⟩,
   ⟨5,[(838,false),(60521,false)]⟩,
   ⟨6,[(839,false),(60521,false)]⟩,
   ⟨7,[(840,false),(60521,false)]⟩,
   ⟨16,[(849,false),(60521,false)]⟩,
   ⟨17,[(850,false),(60521,false)]⟩,
   ⟨18,[(851,false),(60521,false)]⟩,
   ⟨19,[(852,false),(60521,false)]⟩,
   ⟨20,[(853,false),(60521,false)]⟩,
   ⟨21,[(854,false),(60521,false)]⟩,
   ⟨22,[(855,false),(60521,false)]⟩,
   ⟨23,[(856,false),(60521,false)]⟩,
   ⟨32,[(865,false),(60521,false)]⟩,
   ⟨33,[(866,false),(60521,false)]⟩,
   ⟨34,[(867,false),(60521,false)]⟩,
   ⟨35,[(868,false),(60521,false)]⟩,
   ⟨36,[(869,false),(60521,false)]⟩,
   ⟨37,[(870,false),(60521,false)]⟩,
   ⟨38,[(871,false),(60521,false)]⟩,
   ⟨39,[(872,false),(60521,false)]⟩,
   ⟨48,[(881,false),(60521,false)]⟩,
   ⟨49,[(882,false),(60521,false)]⟩,
   ⟨50,[(883,false),(60521,false)]⟩,
   ⟨51,[(884,false),(60521,false)]⟩,
   ⟨52,[(885,false),(60521,false)]⟩,
   ⟨53,[(886,false),(60521,false)]⟩,
   ⟨54,[(887,false),(60521,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4545 through 4550.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,9],true,5), ⟨60528,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨8,[(841,false),(60528,false)]⟩,
   ⟨9,[(842,false),(60528,false)]⟩,
   ⟨24,[(857,false),(60528,false)]⟩,
   ⟨25,[(858,false),(60528,false)]⟩,
   ⟨28,[(861,false),(60528,false)]⟩,
   ⟨29,[(862,false),(60528,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4551 through 4581.
def bundle2 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60578,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨1,[(834,false),(60578,false)]⟩,
   ⟨2,[(835,false),(60578,false)]⟩,
   ⟨3,[(836,false),(60578,false)]⟩,
   ⟨8,[(841,false),(60578,false)]⟩,
   ⟨9,[(842,false),(60578,false)]⟩,
   ⟨10,[(843,false),(60578,false)]⟩,
   ⟨11,[(844,false),(60578,false)]⟩,
   ⟨16,[(849,false),(60578,false)]⟩,
   ⟨17,[(850,false),(60578,false)]⟩,
   ⟨18,[(851,false),(60578,false)]⟩,
   ⟨19,[(852,false),(60578,false)]⟩,
   ⟨24,[(857,false),(60578,false)]⟩,
   ⟨25,[(858,false),(60578,false)]⟩,
   ⟨26,[(859,false),(60578,false)]⟩,
   ⟨27,[(860,false),(60578,false)]⟩,
   ⟨32,[(865,false),(60578,false)]⟩,
   ⟨33,[(866,false),(60578,false)]⟩,
   ⟨34,[(867,false),(60578,false)]⟩,
   ⟨35,[(868,false),(60578,false)]⟩,
   ⟨40,[(873,false),(60578,false)]⟩,
   ⟨41,[(874,false),(60578,false)]⟩,
   ⟨42,[(875,false),(60578,false)]⟩,
   ⟨43,[(876,false),(60578,false)]⟩,
   ⟨48,[(881,false),(60578,false)]⟩,
   ⟨49,[(882,false),(60578,false)]⟩,
   ⟨50,[(883,false),(60578,false)]⟩,
   ⟨51,[(884,false),(60578,false)]⟩,
   ⟨56,[(889,false),(60578,false)]⟩,
   ⟨57,[(890,false),(60578,false)]⟩,
   ⟨58,[(891,false),(60578,false)]⟩,
   ⟨59,[(892,false),(60578,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4582 through 4584.
def bundle3 : Bundle :=
  ⟨(![0,1,4,9,11],false,2), ⟨60657,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨1,[(834,false),(60657,false)]⟩,
   ⟨42,[(875,false),(60657,false)]⟩,
   ⟨56,[(889,false),(60657,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4585 through 4592.
def bundle4 : Bundle :=
  ⟨(![0,1,5,8,10],false,3), ⟨60671,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨6,[(839,false),(60671,false)]⟩,
   ⟨7,[(840,false),(60671,false)]⟩,
   ⟨21,[(854,false),(60671,false)]⟩,
   ⟨22,[(855,false),(60671,false)]⟩,
   ⟨23,[(856,false),(60671,false)]⟩,
   ⟨52,[(885,false),(60671,false)]⟩,
   ⟨53,[(886,false),(60671,false)]⟩,
   ⟨54,[(887,false),(60671,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4593 through 4593.
def bundle5 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60721,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,4,5]⟩]⟩

def rows5 : List Row :=
  [⟨57,[(890,false),(60721,false),(62250,true)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4594 through 4595.
def bundle6 : Bundle :=
  ⟨(![0,2,4,5,9],false,1), ⟨60783,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,4,5]⟩]⟩

def rows6 : List Row :=
  [⟨48,[(881,false),(60783,false),(62278,true)]⟩,
   ⟨49,[(882,false),(60783,false),(62278,true)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4596 through 4596.
def bundle7 : Bundle :=
  ⟨(![0,3,4,7,10],false,2), ⟨60885,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62253,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨50,[(883,false),(60885,false),(62253,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4597 through 4597.
def bundle8 : Bundle :=
  ⟨(![0,3,4,7,11],true,2), ⟨60888,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨56,[(889,false),(60888,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4598 through 4598.
def bundle9 : Bundle :=
  ⟨(![0,3,4,8,11],false,1), ⟨60893,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62254,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨53,[(886,false),(60893,false),(62310,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4599 through 4607.
def bundle10 : Bundle :=
  ⟨(![0,4,7,9,11],true,2), ⟨61000,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨3,[(836,false),(61000,false)]⟩,
   ⟨33,[(866,false),(61000,false)]⟩,
   ⟨35,[(868,false),(61000,false)]⟩,
   ⟨43,[(876,false),(61000,false)]⟩,
   ⟨48,[(881,false),(61000,false)]⟩,
   ⟨49,[(882,false),(61000,false)]⟩,
   ⟨50,[(883,false),(61000,false)]⟩,
   ⟨51,[(884,false),(61000,false)]⟩,
   ⟨56,[(889,false),(61000,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4608 through 4608.
def bundle11 : Bundle :=
  ⟨(![0,4,7,10,11],false,2), ⟨61001,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62282,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62227,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62335,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨58,[(891,false),(61001,false),(62282,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4609 through 4624.
def bundle12 : Bundle :=
  ⟨(![0,5,7,8,10],true,3), ⟨61032,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨23,[(856,false),(61032,false)]⟩,
   ⟨32,[(865,false),(61032,false)]⟩,
   ⟨33,[(866,false),(61032,false)]⟩,
   ⟨34,[(867,false),(61032,false)]⟩,
   ⟨35,[(868,false),(61032,false)]⟩,
   ⟨36,[(869,false),(61032,false)]⟩,
   ⟨37,[(870,false),(61032,false)]⟩,
   ⟨38,[(871,false),(61032,false)]⟩,
   ⟨39,[(872,false),(61032,false)]⟩,
   ⟨48,[(881,false),(61032,false)]⟩,
   ⟨49,[(882,false),(61032,false)]⟩,
   ⟨50,[(883,false),(61032,false)]⟩,
   ⟨51,[(884,false),(61032,false)]⟩,
   ⟨52,[(885,false),(61032,false)]⟩,
   ⟨53,[(886,false),(61032,false)]⟩,
   ⟨54,[(887,false),(61032,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4625 through 4632.
def bundle13 : Bundle :=
  ⟨(![1,4,6,9,11],false,2), ⟨61503,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨3,[(836,false),(61503,false)]⟩,
   ⟨34,[(867,false),(61503,false)]⟩,
   ⟨35,[(868,false),(61503,false)]⟩,
   ⟨43,[(876,false),(61503,false)]⟩,
   ⟨50,[(883,false),(61503,false)]⟩,
   ⟨51,[(884,false),(61503,false)]⟩,
   ⟨56,[(889,false),(61503,false)]⟩,
   ⟨58,[(891,false),(61503,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4633 through 4645.
def bundle14 : Bundle :=
  ⟨(![1,5,6,8,10],false,3), ⟨61541,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨18,[(851,false),(61541,false)]⟩,
   ⟨22,[(855,false),(61541,false)]⟩,
   ⟨23,[(856,false),(61541,false)]⟩,
   ⟨32,[(865,false),(61541,false)]⟩,
   ⟨33,[(866,false),(61541,false)]⟩,
   ⟨34,[(867,false),(61541,false)]⟩,
   ⟨35,[(868,false),(61541,false)]⟩,
   ⟨48,[(881,false),(61541,false)]⟩,
   ⟨50,[(883,false),(61541,false)]⟩,
   ⟨51,[(884,false),(61541,false)]⟩,
   ⟨52,[(885,false),(61541,false)]⟩,
   ⟨53,[(886,false),(61541,false)]⟩,
   ⟨54,[(887,false),(61541,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4646 through 4647.
def bundle15 : Bundle :=
  ⟨(![2,3,5,6,11],false,1), ⟨61659,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62375,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62258,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨21,[(854,false),(61659,false),(62375,false)]⟩,
   ⟨49,[(882,false),(61659,false),(62375,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4648 through 4650.
def bundle16 : Bundle :=
  ⟨(![2,3,6,10,11],false,1), ⟨61713,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62271,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,1,3,4,5,2]⟩,⟨62516,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨61703,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨49,[(882,false),(61713,false),(61703,true)]⟩,
   ⟨53,[(886,false),(61713,false),(61703,true)]⟩,
   ⟨57,[(890,false),(61713,false),(61703,true)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4651 through 4651.
def bundle17 : Bundle :=
  ⟨(![2,3,8,10,11],true,1), ⟨61742,![0,1,2,3,4,5]⟩,
   ![⟨60769,![1,2,3,4,5,0]⟩,⟨61161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨60770,![1,2,3,4,5,0]⟩,⟨61162,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62509,![0,1,3,4,5,2]⟩,⟨62521,![0,1,3,4,5,2]⟩],
   ![⟨61703,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61736,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨57,[(890,false),(61742,false),(61161,false),(60769,true),(61703,true),(61736,true)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4652 through 4652.
def bundle18 : Bundle :=
  ⟨(![3,4,5,8,11],true,1), ⟨61900,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62432,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62303,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨53,[(886,false),(61900,false),(62432,false)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4653 through 4653.
def bundle19 : Bundle :=
  ⟨(![3,4,8,10,11],true,1), ⟨61948,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62443,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62310,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62509,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62564,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨53,[(886,false),(61948,false),(62443,false)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4654 through 4654.
def bundle20 : Bundle :=
  ⟨(![3,5,6,10,11],false,1), ⟨61969,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62449,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62315,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62516,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62557,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨53,[(886,false),(61969,false),(62449,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4655 through 4655.
def bundle21 : Bundle :=
  ⟨(![3,6,8,10,11],false,1), ⟨62021,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨61704,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62329,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61703,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62571,![0,2,3,4,5,1]⟩,⟨62581,![0,2,3,4,5,1]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows21 : List Row :=
  [⟨53,[(886,false),(62021,false),(61704,true)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17, ``decoded18, ``decoded19, ``decoded20, ``decoded21] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1441

-- cert35 section WallGroups1441
-- Generated by generate.py from 1441 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1441

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1441
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1441 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17) ++ rows18) ++ rows19) ++ rows20) ++ rows21)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1441.free] at h
  exact active s h

theorem rows_length : rows.length = 141 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1441

-- cert35 section MinorProducts1441
-- Generated by generate.py from 1441 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,510 product atoms used by the optional
point-1441 core. A second packed table selects 1,517 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1441
open Maths.Counterexample
open MinorDictionary1441 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 100034 then
    if x < 82579 then
      if x < 71049 then
        if x < 65783 then
          0xf2c5ed71100f60000ed4610013f2c5ed45100120000ed3a1000ff2c9ed391000e0000ec5e0ff58f32aec5d0ff55f2cced340ff4f0000ed330ff4ef32aec5c0ff4b0000ec5b0ff4a0000ed310fe3bf2c8ed320fe3a0000ece00fa2ff2c8ecdf0fa2ef2f3ec730fa2c0000eca10f96bf2d9eca20f96af2f3f2cc0f7960000eca10f777f2c8eca20f776f2f3ec550f774f2c8ec7e0f73c0000ec7d0f7390000ec7e0f738f2c7ec7d0f7350000ec740f734f2cbec730f7310000ec6a0f58cf2cbec690f5890000ec560f55ff2d9ec550f55e
        else
          0xf395ec5d115880000ec5e11585f2c90000115840000f3a0115810000f2c9112d0f3980000112cdf2c6ee701112c0000ee6f111290000ee4a11128f2caee49111250000edf110883f2c6edf210882f2caedd51087f0000edd61087ef2f30000105040000f32b105010000ed9b104e0f2c7ed9c104dd0000ed83104dcf2cbed84104d90000ed9b104cff2c5ed9c104ce0000ed83104cbf2c9ed84104caf2d9ed6110424f32aec961041f0000ec951041ef2c9ed71101ac0000ed72101a90000ed7210103f2c8ed71101020000ed72100f7
      else
        if x < 76227 then
          0xf2c9efa4129c2f2c80000122140000f3e012211f2f30000122100000f3a11220d0000f39a12117f2f30000121160000f3c611fb4f2cc000011fb1f2d9eeea11fae0000ec9511facf398ec9611fa90000f3d311f04f2c7000011f010000f3c411f00f2cb000011efd0000ec9111efcf396ec9211ef90000f3c411ee7f2c9000011ee6f2cc0000115af0000f3a0115aef398ec5d115ab0000ec5e115aaf2c700001159f0000f3ad1159ef2cb00001159b0000f3a01159af396ec5d115970000ec5e11596f2c500001158c0000f3ad11589
        else
          0xf43914292f2cb00001428f0000f42d1428ef396ed611428b0000ed621428af2c50000142800000f4391427df395ed611427c0000ed6214279f2c90000142780000f42d14275f2c5f0db13fe80000f0dc13fe5f395ed5113fe40000ed5213fe10000f0b913fdcf2ccf0ba13fd90000eecb13fd8f32aeecc13fd50000ed4f13fd4f398ed5013fd10000eec313ea4f32aeec413ea1f2c9f058139880000f057139850000f02b12f17f2c6f02c12f160000f3ea12e03f2d9000012e02f398000012dff0000f31412dfe0000efa3129c3
    else
      if x < 94720 then
        if x < 94340 then
          0x20000170810000f1cb154d3f2c5f1cc154d20000eddd154cff395edde154ce0000f16014fe3f2c9f15f14fe2f2c7f17a14ddf0000f17914ddef2cbf15414ddb0000f15314ddaf396edad14dd70000edae14dd6f2c5f17a14dcc0000f17914dc9f395edad14dc80000edae14dc5f32aef4b14c630000ef4c14c62f32aef4c14c610000f0fa14ac3f2d9f0f914ac2f397ed891484f0000ed8a1484ef2c9f0d1143b00000f0d2143adf2cc0000142a70000f42d142a6f32aeeea142a1f398ed611429f0000ed621429ef2c7000014293
        else
          0xdd0000171fd02a3f2c6171fc01230000171f9024bf2c8171e800cb0000171e50245f2c8171e400c50000171e101a3f2c817108002300001710501e9f2c6171040069000017101019df2c817100001d0000170fd01e3f2c6170fc00630000170f90197f2c8170f800170000170f501e8f2c5170f400680000170f10191f2c8170f000110000170ed01e2f2c5170ec00620000170e9000bf2c8170e7018b0000170e6018a0000170a8000af2c7170a501840000170a40004f2c7170a10188f2c51708800080000170850182f2c517084
      else
        if x < 96715 then
          0x2a3f2d2179ca022ef2cc1745400ae00001745102bcf2cb17450013c00001744d02d3f2ca1744c01530000174490216f2cc17428009600001742502a4f2cb17424012400001742101fef2cc17400007e0000173fd02a3f2ca173fc01230000173f90072f2cc173ef01f20000173ee01e6f2cc173e400660000173e10192f2cc173500012f2cc1734f019200001734e001200001734d000ff2ca17297018f0000172960003f2ca1728b018300001728a0263f2c81720800e300001720502a9f2c6172040129000017201025df2c817200
        else
          0x18f2d91868f019800001868e000cf2d918687018c0000186860122f2d51860702a200001860600c3f2d718593024300001859200c10000185830241f2d11858201fe0000184e8007ef2cc184e501e3f2d7184e400630000184e101240000183b302a4f2d8183b20123ec5d1839302a1f2d018384012100001838100f50000183170275f2c81831600c40000183130244f2d81831201e40000182740064f2d81827101e2f2d4182480062000018245007e0000179d301fef2d5179d200dd0000179cf025df2d4179ce01230000179cb
  else
    if x < 114522 then
      if x < 103514 then
        if x < 102153 then
          0x24bf2df18f0800cbf2df18f07024b000018f0600cb000018f050245f2df18f0400c5f2df18f030245000018f0200c5000018f010278f2db18ee800f8000018ee50272f2db18ee400f2000018ee1018c000018d88000cf2d918d8500a8f2d9186ef02280000186ee009cf2d9186e7021c0000186e60090f2d9186df02100000186de008af2d9186db020a0000186da007ef2d9186d301fe0000186d20078f2d9186cf01f80000186ce0072f2d9186cb01f20000186ca006cf2d9186c701ec0000186c60066f2d9186c301e60000186c2
        else
          0x22200001945000a2f2e41944d00960000194430216f2e41944201c20000193b00042f2e4193ad01b30000192cc0033f2e2192c901b1f2e0192c400310000192c1028df2df18f60010d000018f5d02d3f2dd18f5c0153000018f590287f2df18f580107000018f5502d8f2db18f540158000018f510275f2df18f4400f5000018f410263f2df18f2800e3000018f2502a9f2dd18f240129000018f21025df2df18f2000dd000018f1d02a3f2dd18f1c0123000018f190251f2df18f1000d1000018f0d02a2f2db18f0c0122000018f09
      else
        if x < 113489 then
          0x2a1f2ec1bb24012100001bb2100c500001ba830245f2df1ba8201f200001b9f40072f2e51b9f101e2f2f11b9f0006200001b9ed015100001b8d302d1f2eb1b8d200f3f2f21b863027300001b8620272f2f01b85800f200001b855009600001b7b30216f2e41b7b202d1f2ea1b654015100001b65102a4f2d81b604012400001b6010212f2ef1b518009200001b515025df2e51977400dd00001977102bcf2cc19770013c00001976d02a3f2e31976c012300001976900ae00001945f022ef2e41945e015300001945b02d3f2e21945a
        else
          0x263f2f71bf1000e300001bf0d025df2f71bf0c00dd00001bf0901a3f2f71be10002300001be0d01a0f2f41bda0002000001bd9d019af2f41bd9c001a00001bd99028700001bbf00107f2f31bbed027500001bbe400f5f2f31bbe1025100001bbcc00d1f2f31bbc9024b00001bbc800cbf2f31bbc5024500001bbc40245f2f31bbc200c5f2f31bbc101c100001bbac0041f2f31bba901b500001bba40035f2f31bba1019100001bb8c0011f2f31bb890153ec961bb6302d2f2f11bb58015200001bb5502d1f2ec1bb54015100001bb51
    else
      if x < 124132 then
        if x < 116701 then
          0x2bcf2fc1c7dc013c00001c7d901fef2fd1c78c007e00001c789007900001c67b01f9f2fa1c67a028700001c4700107f2f91c46d006cf2f91c34f02a900001c34c0129f2c81c3490066f2f91c34701e600001c34602a300001c344012300001c34302a3f2c81c3420123f2c81c3410084f2f31c1f7020400001c1f6006900001c1f301e9f2f71c1f2007ef2f31c1ef01fe00001c1ee006300001c1eb01e3f2f71c1ea006cf2f31c1cf01e900001c1cc0069f2c81c1c9010df2f71bf5f028d00001bf5e013c00001bf5b02bcf2f61bf5a
        else
          0x7900001e4e301f9f3031e4e20079f3031e4e10185f2f71e408000500001e4050183ec5d1e4040003ec5e1e40100ae00001cb5f022ef2ff1cb5e013c00001cb5b02bcf2fe1cb5a009600001cb370216f2ff1cb360096f2ff1cb35012400001cb3302a4f2fe1cb32020a00001cb28008af2ff1cb2501fe00001cb1c007e00001cb1b01fef2ff1cb1a007ef2ff1cb19007200001cb0f01f2f2ff1cb0e006600001cb0301e6f2ff1cb02006df2fb1ca0701ed00001ca06019100001c9900011f2f31c98d022ef2fd1c7e000ae00001c7dd
      else
        if x < 127014 then
          0x12100001f02302a1f3061f0220121f3061f021020a00001ef14008af2ff1ef1101faf30b1ef10007a00001ef0d01fe00001ef04007e00001ef0301fef2ff1ef02007ef2ff1ef01006600001eee301e6f2ff1eee202b9f3041e8a4013900001e8a102a3f2d71e884012300001e88102bcf30c1e664013c00001e661013900001e62302b9f3031e622025df2f71e57400dd00001e5710088f30c1e533020800001e53200aa00001e52f022af3081e52e007cf30c1e52301fc00001e522007a00001e4e701faf3081e4e601f900001e4e4
        else
          0xcaf2f92054d00c9f2df2054b024900002054a00c4f2f92054500c3f2df205430243000020542029300001fff00113f3151ffed028d00001ffec010d00001ffeb028df3151ffea010df3151ffe9026300001ffb000e3f3151ffad011000001ff7f0290f3111ff7e010a00001ff7b028af3111ff7a0293f3141fc70011300001fc6d028df3141fc6c010d00001fc6901d0f3101fae0005000001fadd01caf3101fadc004a00001fad902baf30b1f038013a00001f035013900001f03302b9f3061f0320122f30b1f02702a200001f026

private def productPage1 (x : Nat) : Nat :=
  if x < 182005 then
    if x < 151335 then
      if x < 149222 then
        if x < 147185 then
          0x2bcf30c23eb4013c000023eb1022af32623db800aa000023db5022ef31d213ec00ae0000213e900a2f31d213df02220000213de0216f31d213d400960000213d1021d0000212b8009df319212b5022ef31b20e6c00ae000020e6902bc000020660013cf3162065d02d3f3152065c015300002065902c20000206180142f2f92061502a9f31520614012900002061102bc000020610013cf2f92060d02a3f3152060c0123000020609012af2f9205ed0129f2df205eb02a90000205ea0124f2f9205e50123f2df205e302a30000205e2
        else
          0x2160000246e40096f32a246e102040000246d80084f32a246d501fe0000246d4007ef32a246d101ec0000246c8006cf32a246c502eaf32924678016a000024675016900002467302e9f32524672015100002466302d1f32524662023a00002457400baf31d24571022af3292457000aa00002456d02eaf328243f8016a0000243f502e9f324243f401690000243f10139f324243c302b90000243c2010d000024383028df31524382016900002417302e9f32324172028af327240f8010a0000240f502e9f32223ef40169000023ef1
      else
        if x < 151075 then
          0x1e3f32e24e2202810000248c00101f32d248bd02b0f32c248bc01300000248b900e90000248970269f32d24896012f00002489302aff32b24892025100002487400d1f32d248710256f32c2483800d60000248350250f32c2483400d000002483100470000247c701c7f32d247c60076f32c247c301f60000247c2002900002479701a9f32d24796006f00002479301eff32b2479200170000247770197f32d2477600110000247730191f32d247720188f2c524708000800002470500c00000246ff0240f32a246fe021cf32a246e6
        else
          0x269f33024f26012f000024f2302aff32e24f2200e3000024f1f0263f33024f1e0129000024f1b02a9f32e24f1a00dd000024f17025df33024f160123000024f1302a3f32e24f120257000024f1000d7f33024f0d0251000024f0c00d1000024f0b0251f33024f0a00d1f33024f0900c5000024f030245f33024f0200caf32f24ed7024a000024ed60084f32a24e370204000024e360023000024e3301a3f33024e320069000024e2f01e9f32e24e2e007ef32a24e2b01fe000024e2a001d000024e27019df33024e260063000024e23
    else
      if x < 164106 then
        if x < 159745 then
          0xcff34126fa7024f000026fa600cd000026f8f024df33c26f8e00cdf33c26f8d00c2000026f830242f2d526f820072000026ed701f2f33526ed60130000026dc702b0f34226dc60062000026c4301e2f2d426c42024a00002638000caf33e2637d0278f2d12637c00f8000026379007e00002527f01fef3352527e012300002527b02a3f3332527a01840000251240004f33425121018300002510c0003f33325109010d000024f5b028df33024f5a013cf32f24f5702bc000024f560153000024f5302d3f32e24f5200e9000024f27
        else
          0x124f32a2810702a40000281060122f2d92810302a200002810202a4f34427e440124000027e41012fed6227e3702afed6127e3602ad000027e28012d000027e2702adf33f27e26012df33f27e250121000027e2302a1f33f27e220251f33027d9000d1f33027d8f0251000027d8e00d1000027d8d0072f33827cef01f2000027cee02aff34127028012f00002702502a3f34127018012300002701502ba000027014013af2d527011012d00002700f02adf33c2700e02a2000027004012200002700302a2f2d5270020122f2d527001
      else
        if x < 166004 then
          0x15f0000288710287f34a2885801070000288550281f34a288540101f34a288530281000028852010100002885100d7f34a2881702570000288160251f34a2881400d1f34a28813025100002881200d100002881100f80000287e70278f2db287e600f20000287e30272f2db287e202480000287c800c8f2db287c500470000283d701c7f349283d600410000283d301c1f349283d202cef34628180014ef3462817f014e00002817d02f0f3452817c0170000028179012af32a2810f02aa00002810e0128f2d92810b02a800002810a
        else
          0x272f2f02c6d400f200002c6d1015d00002c4df02ddf3582c4de01c1f3492c308004100002c305010dedb32c25b02bcf35d2c258013c00002c25502eaf2ee2c254016a00002c25100d1f3482c123025100002c12200d0f3412c11f025000002c11e029ff34c28f80011f000028f7d02e5f34b28f7c0165000028f790101f34c28f5b0281000028f5a00fbf34c28f57027b000028f5600f5f34c28f530275000028f5200caf32f28ec7024a000028ec600c4f32f28ec30244000028ec20299f34a28878011900002887502dff34828874
  else
    if x < 224454 then
      if x < 193666 then
        if x < 186586 then
          0x1a9f3622d81c0029f3622d81b002900002d81901a800002d7dc0028f3612d7d9002000002d79f01a0f2f42d79e0165edbf2d37f02e5edc02d37e0165edc02d37d017500002d37b02f5f35c2d37a02dfedbf2d37802a400002d324012400002d32302a4f3442d3220124f3442d32102d3edb42c9e80153edb42c9e70153edb32c9e502eaf2f12c9e4016a00002c9e1015d00002c9df02ddf35a2c9de02afedb42c9c8012fedb32c9c500d1f34a2c917025100002c916015df3592c75f02dd00002c75e027f00002c6f800fff35d2c6f5
        else
          0x1f000002f3a00070f36e2f39d01e400002f3940064f36e2f39101f9f3692f38c007900002f38900e900002e32b0269f3662e32a00e300002e3270263f3662e32600dd00002e323025df3662e322028700002de700107f3642de6d008af35e2dc07020a00002dc06006ff3622dc010078f35e2dbe701f800002dbe60075f32d2dbe10192f35e2db20001200002db1d018f00002db1c000ff32d2db190119f3622d977029900002d976014800002d97302c8f3612d9720269f3622d91c00e900002d91900e800002d8db0268f3612d8da
      else
        if x < 214643 then
          0x2dff382346720048f3843459702850000345940105f349345910119f3833437b029900003437a01100000342ff0290f311342fe01b00000341c00030f37d341bd0299000033ffc0119f38233ff902c5f37732740014500003273d02baf30b32734013a000032731020af36f32618008a0000326150145000031faf02c5f37531fae0119000031cf30299f36231cf200e8000031cef0268f37b31cee0208000031c380088f37b31c35009600002f4b70216f36f2f4b6012400002f4b302a4f36e2f4b2006600002f48301e6f36f2f482
        else
          0x960000368530216f38e368520229f3883673c00a9000036739016500003527f02e5f3853527e0170f3843527902d30000352480153f34c3524502d20000352440152f31635241011f000034d7f029ff38534d7e0262000034ce800e2f36534ce50136f384349d702b60000349d601650000349d302e5f34a349d20165f34a349d10130f3643497f02af00003497c012ff34a349790256f364348e800d60000348e502550000348e400d5f34a348e102870000346f00107f384346ed00baf38434677023a000034676015f000034673
    else
      if x < 241819 then
        if x < 237025 then
          0x188f39939d880008000039d85021cf39839d28009c000039d25027bf39739d2400fb000039d2102aaf39639d20012a000039d1d0204f39839cf80084000039cf50263f39739cf400e3000039cf1001df39739bdb019d000039bda0175000039b7f02f5f39439b7e02bc000039b4c013cf37c39b49016a0000398f302eaf329398f2023a0000397f800baf38e397f5016a00003967302eaf3283967202690000395c800e9f383395c5020a000039528008af38d395250130000036ccb02b0f38e36cca015f000036cc702dff35336cc6
        else
          0x248f3a43b09a01e3f3a53b018006300003b01501f9f2c93b014007900003b0110022f3a63afe301a200003afe20039f3a53afdf01b900003afde000af3a63afbb018a00003afba0009f3a53af9b018900003af9a000c00003ad07018cf3983ad06006600003ac2701e6f3a33ac260121f2c83ac2101fe00003aa94007ef3973aa9101e3f3a03aa90006300003aa8d01f900003aa8c0079f2c83aa8901c7f39c39e480047000039e4501f6000039e440076f39b39e410218f39939e400098000039e3d0185f39c39de40005000039de1
      else
        if x < 242120 then
          0x15300003b1c502e9f2c93b1c4016900003b1c1021cf3a73b1a4009c00003b1a102aaf3a63b1a0012a00003b19d0216f3a73b19c009600003b19902a4f3a63b198012400003b19502d1f2c93b194015100003b1910204f3a73b174008400003b17102a9f3a53b170012900003b16d01fef3a73b16c007e00003b16902a3f3a53b168012300003b16502b9f2c93b164013900003b16101ecf3a73b14c006c00003b14901e6f3a73b148006600003b14502a1f2c93b144012100003b1410018f3a73b09f019800003b09e00c800003b09b
        else
          0x12100003ce01027bf39c3cda400fb00003cda1024af3b33cda000ca00003cd9d0275f39c3cd9c00f500003cd990244f3b33cd9800c400003cd950271f2d03cd9400f100003cd910245f39c3cd4800c500003cd450241f2d03cd4400c100003cd410076f3b33cd0f01f600003cd0e009800003cd0b0218f3b03cd0a006af3b33ccfb01ea00003ccfa006800003cccf01e8f3b03ccce0061f2d03ccc301e100003ccc201e9f3ad3bc30006900003bc2d022ef3a73b1d000ae00003b1cd02bcf3a63b1cc013c00003b1c902d3f3a53b1c8

private def productPage2 (x : Nat) : Nat :=
  if x < 347119 then
    if x < 303022 then
      if x < 263067 then
        if x < 258567 then
          0x24bf3a33f206009ceeea3e5a7021ceee93e5a6012aeee33e5a302aaeee43e5a20151eec33e59d020aeeea3e584008aeee93e58102baeed23e580013aeed13e57d02c5ec5d3e57c0145ec5e3e57901fe00003e3b0007ef3ad3e3ad01f9ec5d3e3ac0079ec5e3e3a9012300003d09702a3f3b23d096013900003d09302b9f2d13d092024900003d01c00c9f3b23d01901ecf3a73cf4c006c00003cf4902aaf3b33ce3c012a00003ce3902a4f3b33ce38012400003ce3502d1f2d03ce34015100003ce310129eec43ce1902a1f2d03ce04
        else
          0x2a3f3bd4039a00cb000040387024bf3bf4038600c50000403830245f3bf4038200f80000403670278f3bb4036600f20000403630272f3bb403620066f3b44028701e600004028600050000402830185f3bf402820018f3b440217019800004021600080000402130188f3bb402120012f3b44020f019200004020e000200004020b0182f3bb4020a0006f3b4402030186000040202021cf3b83f6c0009c00003f6bd027bf3b73f6bc00fb00003f6b901cdf3b73f5ac004d00003f5a90129eeea3f2af02a9eee93f2ae00cb00003f207
      else
        if x < 285160 then
          0x1530000459e502e9f2eb459e401690000459e100f9f3da4596b027900004596a00f1f2eb459530271000045952009c0000458bb021cf3cc458ba015100004575302d1f2ea457520218f3d845620009800004561d022ef3cc4245c00ae00004245902d3f3ca42458015300004245502e9f2e04245401690000424510216f3cc42438009600004243502d1f2e0424340151000042431027b000041b4800fb000041b47027bf3c741b4600fbf3c741b450275000041b4400f5f3c741b4100dd00004039f025df3bf4039e012300004039b
        else
          0x121f3e649fad0066000049fab01e6f3eb49faa0123000049fa702a3f3a049fa60121000049fa302a1f2f749fa201fe000049e20007ef3df49e1d01f9000049e1c0079f2f749e190084000047ff70204f3e047ff600e3000047ff30263f3df47ff201b0000047f700030f3e047f6d0260f3dc47f6c00e0000047f6900fb000047be7027bf3c747be60128f3d945c2f02a8000045c2e0121000045c2302a1f2ec45c22024b000045b8c00cbf3bf45b8901f8000045b000078f3cd45afd01e8f3d945afc0068000045af902d3f3da459e8
    else
      if x < 308056 then
        if x < 307031 then
          0x2bcf3ee4af56016900004af5302e9f2fa4af52007e00004aef701fef3ef4aef6013900004aef302b9f2fa4aef20263f3eb4a29000e300004a28d009c00004a01f021cf3eb4a01e009cf3eb4a01d012a00004a01b02aaf3ea4a01a015900004a01702d9f3a04a016015100004a01302d1f3e64a012009600004a00f0216f3eb4a00e012400004a00b02a4f3ea4a00a015300004a00702d3f3a04a006015100004a00302d1f2f74a002006c000049fb701ecf3eb49fb60129000049fb302a9f3a049fb20121000049faf02a1f3e649fae
        else
          0x13c00004b35502e9f2fb4b354016900004b351021cf3f14b334009c00004b33102aaf3f04b330012a00004b32d0090f3f14b31f021000004b31e014000004b31b02c0f3ed4b31a0204f3f14b30c0084f3f14b30b020400004b30a008400004b30901fef3f14b308007e00004b30502b9f2fb4b304013900004b30101ecf3f14b2ec006c00004b2e901e6f3f14b2e8006600004b2e502a1f2fb4b2e4012100004b2e1006200004b1ab01e2f3ed4b1aa006df2fb4b1a701ed00004b1a600ae00004af5b022ef3ef4af5a013c00004af57
      else
        if x < 320009 then
          0x2bcf3f84dfe8013c00004dfe502e9f3034dfe4016900004dfe102aaf3f84dfc4012a00004dfc102d9eec44dfc00159eec34dfbd0293f3e64df64011300004df610262f3f84df6000e200004df5d0082f3f84deab020200004deaa007a00004de6b01faf3f74de6a0085f3034de67020500004de660079f3034de6301f900004de620069eec44de4b01faf3f34c23c007a00004c239006300004c22301e3f3ad4c2220185f3df4c188000500004c185018300004c1840003f3ad4c181022ef3f14b35c00ae00004b35902bcf3f04b358
        else
          0x293000054bee009cf40d54935015900005493302d9f3c454932015100005492f02d1f4085492e022e0000547a000aef4005479d022900005479c00a9f31454799010d000052e6b028df40952e6a027b000052e5000fbf40952e4d02d9f3bd52e4c0159000052e490110000052dff0290f40552dfe010a000052dfb028af40552dfa0003f3b851e030183000051e02021cf401515c0009c0000515bd027bf400515bc00fb0000515b9004df400514ab01cd0000514aa0263f3eb505b000e30000505ad02a9f3b24e20c012900004e209
  else
    if x < 423934 then
      if x < 395021 then
        if x < 367425 then
          0x293f40959b0c0113000059b09010df40959b07028d000059b060109f32459b030289000059b020084f41359a1b0204000059a1a0229f3225953400a9000059531022af415576fc00aa0000576f9022ef414561e800ae0000561e502e9f319561e401690000561e1022ef41255b6800ae000055b6502e9f31755b640169000055b61012a000054f3702aaf40d54f360159000054f3302d9f3c654f320151000054f2f02d1f40954f2e0151f40954f2d02bc000054f00013cf3eb54efd02b9000054efc0139f31554ef90113f40d54bef
        else
          0x1ed0000606d0006df33b606cd00680000606cb01e8f3b0606ca001700006061f0197f4236061e0240f4315dd0000c000005dcfd02cef4305dcfc014e00005dcf902e5f42f5dcf8016500005dcf50078f4315dc5f01f800005dc5e02a3f42d5d9ec012300005d9e902baf3a35d9e8013a00005d9e502b900005d9e40139f3305d9e10197f4235b778001700005b7750191f4235b774001100005b7710240f41e5b10000c000005b0fd029ff41d5b0fc011f00005b0f902cef41c5b0f8014e00005b0f502b9f32459b440139000059b41
      else
        if x < 400847 then
          0x210f43661dce0085f0fa61dc902b6f43e618d801360000618d502a4f43e618c801240000618c502d1f33f618c401510000618c10135f108618bf02b5f107618be012df33f618a702ad0000618a60257f4266181800d7f42661817025700006181600d700006181500d1f42661813025100006181200cdf33f6180f024d00006180e00cdf33c60a0f024d000060a0e013000006084b02b0f43c6084a015d00006084702ddf33b6084601070000607bf0287f423607be00d60000607bb0256f43c607ba01f60000607100076f43c6070d
        else
          0x1650000677fb02e5f450677fa02c8f44e669f401480000669f102df0000669f0015ff44d669ed02f5f34a669ec01750000669e9011f00006667f029ff44e6667e016500006667b02e5f44c6667a02810000666540101f44e666510287f44864fd80107000064fd50047000064b5701c7f44764b5600c0000063dff0240f44263dfe011f000063dfb029ff44163dfa013af1196351702c5ed61635140145ed626351100d7000062c170257f42b62c16020af11a61f88008af11961f8502c5ed5361f840145ed5461f810090000061dcf
    else
      if x < 480559 then
        if x < 462710 then
          0x139f36670f7102d800006b05c0158f3d96b05902ad00006b030012df35a6b02d02a800006b02c0128f3d96b029010700006afef0287f4486afee025700006afa000d7f4486af9d025100006af9c00d1f4486af99024d00006af9800cdf35a6af9502e5f45a6ae00016500006adfd021d00006aa20009df3586aa1d009800006aa1b0218f3d86aa1a004700006a98f01c7f4476a98e011ff1966a8fd014e00006a8fb02cef45a6a8fa025700006a7b000d7f4466a7ad025600006a7ac00d6f43b6a7a900c00000677ff0240f452677fe
        else
          0x2ad00007552e02cef47774b80014e000074b7d0145f37474b2f02c5000074b2e0085f374749ef02050000749ee0135f4757270f02b500007270e0140f4737270900c00000719ff0240f473719fe014e0000719fb02cef472719fa01f80000719800078f4737197d0240f4717160000c00000715fd02cef470715fc014e0000715f90148000070ff302c8f46f70ff2016af46e70fef02ea000070fee0175f36670fe902c0f46e70f900140f46e70f8f0140000070f8d02c5000070f8c0145f46b70f89013af3eb70f7702ba000070f76
      else
        if x < 519280 then
          0x15df3937ec6f02dd00007ec6e02e5f1957e9f00165f1967e9ed02c500007e9d00145f3927e9cd026f00007e95000eff4847e94d026900007e94c00e9f4847e949026500007e94800e5f3927e945023500007e3c000b5f3907e3bd0240f48a7c38000c000007c37d0240f4887bd0000c000007bcfd016af40d7ba6702e900007ba640169f3857ba61015900007ba4702d9f44f7ba460158f40d7ba4302d800007ba42015100007ba3f02d1f4867ba3e011f00007afff029ff4877affe0263f46b75c3400e3000075c31012df3777552f
        else
          0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff02e5f1a17eef80165f1a17eef70165f1a27eef502c200007eed40142f4787eed102ddf3937ec70

private def productPage (x : Nat) : Nat :=
  if x < 132578 then
    productPage0 x
  else
    if x < 249348 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1bb7187508ddacc3a5c6ed061d2a376530e8b1bae187370dd64c39a86ea661cc4375030e5e1ba5186370dd1cc31746e88618b63738305041b9a9827e0dcbcc0c286e586060c3726302e61b91981710dc68c00e86e2e6006c37113002e1b87180150dc20bf8246e0a5fbfe36fc2fded1b7c97ef58dbd8bf7846de65fbbe36ea2fab21b7397d570db78bba386db65dd1436d82ee861b69176210db3cbb0f86d925cd8836c02e6661b5e973310dae8b99786d685cb6a36b12e5ac1b55972d48daa0b967c6d4a5cb3a36a22e5931b4e170528da64b826c6d265c03c36902e01a
        else
          0x1c1a1bea30e0b8d98f070566cc683828366301c129b3140e07cd8d1870386c684381635f1d1c099af898e040d7c30701a6be0a380a35efb1c021ae868e004d740c6ffc6ba0237fb35cf71bfc1ae7a8dfd4d73ac6fde6b96c37ec35cb21bf01a0868df74d042c6fb46820237d7340ff1be89a06e8df38d036c6f96681a237c8340cf1be29a0628df08d030c6f786814837b93409c1bdb1a04c0deccd02406f5a6811837aa340841bd219c388de84ce19c6f366670837983337c1bca999bc8de48ccdbc6f12633143786319861bc198cbe8de00c65ec6eee61e18377430f04
      else
        if x < 3 then
          0x1c849f4a80e3f4f94a471f47ca4e38f73e5251c789f0250e3b8f811871d07b1da38e53d8eb1c6c9e5880e358f2c2071a078fea38cd3c7f31c651e3f28e31cf1f74718878fb638be3c7b91c5d9e3db8e2e0f1eb4716a78f5638b23c7a11c579e3cf8e2a4f1e00714c78ef038a33c7741c501e3b60e268f1da0712e78ec038913bfb81c471dfd80e22cefeb0711077f4838823bf951c3f9dfc58e1f0efe2470f277efe38763bf7d1c399dfb98e1b4eefb470d4777c6385b3ac981c2c1d6480e148e3518709e71a84384938a0a1c231c5030e10ce27f47080713f6383737d4a
        else
          0x1ce7a2afb8e731157d473928abd639c3455b91ce022ad78e6e9156b4736e8ab4639b1453191cd7229878e6ad14c3473508a60639a2453011ccfa297b8e67114bd473328a5d63993452e91cc82296f8e63514b7473148a5a63984452d11cc0a29638e5f914b1472f68a5763975452b51cb9229590e5b1147e072d28a3e03963451ec1cb0228f20e5691466472ae8a31e39514518d1ca7228c18e508ff9e8727e7fcec393c3fe6e1c9c9ff350e4ccfbea872607df4c39273e99d1c921f4cd8e484fa644723c7d31e391b3e9851c8c1f4c18e448fa590721e7d2b8390c3e958
    else
      if x < 6 then
        if x < 5 then
          0x1d4f245468ea6d22a0c752a9128a3a92489431d47a449c8ea31224dc750c90eb83a83487541d3d2436c8e9dd21b3c74e28daf23a6e46d771d35a36b68e9a11b5ac74ca8dac23a6246d5f1d2e22e7e8e965173cc74ac8b9e23a5345ce71d2822e728e9351736c74888b8f23a4145c6f1d1f22e368e8ed1718c74648b8023a2f45bf71d1622dfa8e8a516fac74468b79c3a2045bcd1d0ea2de50e85116eb474228b7463a08459f11d02a2cf70e809167a873fe8b3ce39f9457c61cfb22be10e7b515e8873d48af3c39e1456191cef22b078e76d1583473b08ac0639d245601
        else
          0x1dd92568b0eebd2b448775895a1e3ba34ad0d1dd0256850ee752b418773495a063b944acb91dc8a56578ee2d2b2b47710959463b7c4a8981dbca54480edc12533876da929943b67494b61db224a590ed792527476b6929343b55494921da924a470ed31251e87692928ec3b434946e1da024a350ece925188766e928bc3b31494561d9724a290eca125128764a9288c3b1f493ae1d8e249d50ec5924e587626927243ada492161d6ba49090eb45242e8759c9216c3ac8490891d62a48438eafd23ae0757891d603ab948ead1d5b247518eab522c6475549162e3aa448abb
      else
        if x < 7 then
          0x1e3f291798f1e14883478eaa44063c6f51f491e3628f9f8f1993197478c698ca63c604c6511e2ea63238f1693191478ae98c763c514bd1d1e2725e8d8f12d2f444789097a1e3c424bcf01e1fa5e740f0d92f32478669798e3c2d4bb101e1525d840f0912e1907842970b83c154b84d1e0925c218f0312b884781295c2e3c064ae151e01a57058eff52b82477f495bfe3bf74adfd1dfa256f98efb92b73477d695b863be54ad791df1256b78ef7d2b5b477b895ac63bd64ad611de9a56ab8ef412b554779a95a963bc74ad311de2256938ef052b494777c95a363bb54ad19
        else
          0x1ecaa9e938f63d4f4947b18a7a363d8653a311ec1a9d138f5f54e3847af4a71ae3d74538d51eb8a9c658f5954cf407ac4a678e3d5c533ac1eaca99d20f54d4cd907aa0a66b83d4a533581ea3a99a80f4f94cd307a76a66903d38533441e88a99820f4394cbf07a10a65d83d05532e41e7fa99520f3f14ca7079c2a64563cdb532091e6c298ff8f3494c7f4799ea63e63cc95316d1e63298b18f3014be24797aa5f0e3cb752ddc1e5a296ea0f2c54b744795ca5b8e3ca852a791e52a953b8f2714a4a87932a524c3c93529091e482947f8f22949c64790ea4e2e3c81522fd
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1f322b0aa0f985585447cbcac29e3e5b5614c1f2aab0968f949584ac7c92ac2123e46561071f202af0b0f8f5578487c5cab9603e2b55ca81f12aabd08f88955e5c7c3eaaf2a3e1c5578b1f0b2ab528f84d55a6c7c1aaa6e23e0a5536f1f00aa6a80f7f95351c7bf0a93de3df5549e41ef92a4ee0f7a55275c7bcca93ac3de3549d21ef02a4e60f775527247bb4a938e3dd7549c41ee8aa2f30f739517887b96a8bb23dc8545d71ee12a2e70f6fd517287b78a8b823db9545bf1ed9aa2b78f6c1515907b5aa8ab83da753e1e1ed229f0d0f6854f8447b3ca7c1e3d9853d31
        else
          0x1f9fae8328fce5734f07e6cb9a683f335cd311f982e6938fc9d734307e48b9a123f215cd071f8f2e6820fc61732a47e2ab994e3f0f5b9ed1f862dcf18fc196e6347e06b73063efd5b32d1f7d2d9918fbd16c9a47de2b64ce3eeb5b05d1f742d8298fb896be687dbeb5f2c3edc5af8d1f6cad7c58fb416bda87d9ab5ecc3ec45aeb51f60ad7598fae16bab07d6ab5d523eb25aea71f57ad7520faa56b0647d4cb581e3ea35ac0c1f502d6020fa69588747d2eac4363e94562111f48ab1078fa15586947d04ac3463e7f561a11f3e2b0cc8f9e55865c7ce6ac2f03e7056170
      else
        if x < 11 then
          0x20103092010075848f48034c24664014612302008b091410039848948016c24364005611c92001308e10fffd846f87ff2c23623ff6611aa1ff9b08d30ffb583fa47fd4c1fc43fe760fde1ff0b07e88ff7983f287fb6c1f8c3fd55ffd01fe92ffe40ff257ff107f8cbff823fc35ffbf1fe02ffde0fee97fc407f6ebfe103fb15fe7d1fd72ff3d8fea17f9c47f4abfcde3f965f5511fc9afaa38fe357d5147f14bea763f845f0a11fc0af84b8fded7c2547ef0be1163f695d0a91fb32e84f8fd81742647ebaba12e3f575d0761faa2e8390fd21741a47e8aba0ce3f425d066
        else
          0x20a7b6a4010519b51f08286da8e8413d6d458209d36a2810399b4da481c6da6be40dd6d359206d369ab90345b4ca4819cda64e40c86d05c2062b682a10309b4144817eda08e40b66cbe92059b65ef902b5b2f748154d97a640a46cb4a2050b65a31026db2a248130d950e40926c4592047b622b90225b0ba4810cd85be40806bcdd203eb5e69901ddaf07480e8d7826406e6b9292035b5c8f901958ef1480c4c7776405c63b9e202cb1dcd1014d8edf480a0c76e6404a638282023b1c10100f98ad148076c56764032613202017b098c100b184c548052c2616402361248
    else
      if x < 14 then
        if x < 13 then
          0x210f3764110849baa98841edd544420c6ea992104b754b90819baa348406dd51641fa6ea8220fbb753f107d1ba9d483e2dd4e641ee6ea6920f5b753390795b690083c4db47041df6da3520ee36d1590759b671483a6db38641d06d9b920e6b6cdb9071db65708388db2a841c16d95320ddb6c54906e1b627c8364db13a41af6d89320d4b6baa90699b5d4c8346dae9441a06d74620cd36b629065db5b0c8328dad7241916d6b720c5b6b3290621b598c8304dacb2417f6d65720b9b6a8c905c1b543c82d4da9fa41676d4fb20b0b6a5a1056db52b082b0da94841526d488
        else
          0x21723a75490b79d3a2485b6e9d0e42d574c8521693a64190b31d25548592e92a642c3744c921603a26390ae9caa00856ee54f042b472a752158b953590aadbddf48550deef642a56f771215137bb790a71bcdb08532de6c842936f32421483798e10a1dbb8448508ddc1e42816ee06213f37701109edbb7e484f0ddbee42726ed752137b76b9909b1bb5a484d2ddace42636ed5d2130376ad90975bb54484b4dda9e42546ed452128b76a190939bb4e48496dda6e42456ed30212137694108e5bb490846cdda4242336ed1f21183768e108a9bb424844edda0e42216ec86
      else
        if x < 15 then
          0x21dcbc5bc90ed9e2ddc8754f090243a77847f21d23c23b90e85e11d4873cf08d643987832e21cabc19510e49e0c88871ef063c43897831621c33c18910e0de0c288700f060c437a77acd21bbbbd6190dc5dea9886dcef544436577a7821b13bd3a90d7dde9cc86b8ef4e0435677a6921a9bbd3390d29de2c4868eef15c4344778aa21a0bbc5390cedddb388670eed94432f7507921963a83790c99d41248646ea07e43207503c218eba81a10c5dd40b48628ea056430b7500c21843a80490c15d401c8604ea00842f974ef6217b3a77910bb5d3ab485d4e9d5642e774eaa
        else
          0x2248c23899123a11c24891708dfe4488846fd2242c2379911fe10da888f9086cc44798435e223b421ad111c1eba0488daf5cee446a7ae752233bd73591185eb84888bcf5c1c44587ae06222abd70111131eb7e88892f5bec443d7ac56221d3d629110d1eb1288862f588c442b7996922143ccaf91095e65748844f32a6441c79909220cbcc7f91041e63f4881af31f4440a798f62203bcc7991005e611887fcf308443f57983d21f93cc1d10fbde60e487d8f306c43e97983321f1bcbda90f81e5ecc87b4f2f5243d7797a721e5bcbac10f21e5d408784f170a43bf78b83

private def refPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x22b6448aa115a6245308ac7118cc456088c6222aec462c9156a2315c8aa9116aa455188b4b22a5c45489152222a3c8a7f110a8453c88853229cc4425914ce21e508a6110f184527886dd22924436d9146e1e9f48a310f4f6451587a79228943d389143e1e9bc8a130f4d445008796c227ec3cb4913ea1e59c89ef0f2c844ee85db92275c2edb913a2176bc89cb0bb5a44e285da3226e42ece913661766c89a70bab044d085d50226542da31131e16d0889830ac3c44be8561a225ac2a74112ca1538089590a8fa44a9854732251c274e9128213a6c89350923244978490f
        else
          0x23284e47e91936723ec8c8938a8046419c538231dcdffa118e26ffb08c592eb824629975b72311cbace918825d64c8c352e49246179723f2308caf869183a57c2c8c112adb24605956d723014ab66917fe55b2c8bf32a95045f6954a022f6c6f12917aa3788c8bcf1bc3245e48de1722ef46ec49176e3761c8bab1b5c045d28dad822e646d5e1172636ad08b871b54a45c08da9b22da454c0916c62a5fc8b51152ea45a58a97322cfc54b4916722a59c8b27136a0459089b4722c544a0b1161e250488b091280a457e893b622bdc49d9115e224e948ae5122c2456f89157
      else
        if x < 19 then
          0x238e561ac91c66b0d5c8e27582b04710ac150238555fbc11c1eafdc08e0348cc246fea465f237dd232a91be29194c8de5471f246efa38f72374d1ada91b9a8d6ac8dc13eefa46dd9f77b236d4fbb691b527db608da33eda046ce9f6cc2365cfb6211b167a1f48d853d0f646b69e6b82359cf35811aaa776188d4f3bb0446a49dd792350ceebb91a7a775d48d313b8fe46959dc7423494ee3611a3276ae48d133b55e46869daac2341ced52119f6753408cf53a98e46749d3662338ce9b1119ba74d648cd73a6ae46659d0c723314e85e1197e742d08cb3394e446569ca6e
        else
          0x23f5d87d311fa2c3e788fcb61f3447dfb0f3223ee5879711f4ec3b488fa161d9c47cab071523e3d838991f06c11d48f7d608e647bbb046523dad7fde11ecabfed08f5f5ff6247acaffa723d4d7fd211e9abfe708f415b5b2479dadacf23cd56d6611e5eb6b108f295b5824791adab723c5d6cd691e22b668c8f055b132477fad88f23b9d6bbc91dc2b5dbc8edb5aeda476aad76323b3d6bb091d92b5d5c8ebd5add2475bad6df23ac56b6e91d56b5b4c8e9f5a722474cad38e23a1d693e91d02b49ec8e6f5a3c84734ad1dc23975656c91caeb2b5c8e4b58fd04722ac7e0
    else
      if x < 22 then
        if x < 21 then
          0x24515b33592272d992891336cc8c4893b3491244859a439222ac55c4910f62ace4884b15652440d8aad921fac556490f762a9e4878b154d243ad8aa1921bec53b490d9629c64869b14e1243358a6b92182c535490bb62996485ab14c9242bd8a5f92152c52f490a362966484bb145d242458a2992116c514490856288e483cb1445241cd8a1d920dac50e490676285e4830b142d2416d8a1192092c4f949043627b6481bb13d9240c589e792056c4f34902562786480cb11dd2404d88ed1201ac474490076239e47fdb104923fd5881f91fdec40f48fe96206647eeb0faa
        else
          0x24ae5d84612566ec20c92ad761024953bb07724a85d83a12536ec1b0928f756204944bab0824a0dd582124faeabf092716e38a4935b71c324995b8dc924bedc6dc92536e0a84926b704c24905b6f292476db76c922f6d56a4914b6aab24875b5549242edaa7c92116d53a4905b6a93247fdb526923e6da83491ed6d40648f0b68ed2476db471923aada38491cf6d1ae48e1b68d5246f5b4659236eda32491b16d17e48d5b68bd24695b45992332d9f6491936cf9e48c6b67cd2461db3e1922f6d9cb891756ce5448b7b6721245a5b38f922bad9bc891576cddc48a5b666d
      else
        if x < 23 then
          0x2514636499287f1476094398a3aa4a19c51d3250b628e81284314730941b8a3884a07c0add25026056d9280702b4493fd8159e49f8c0a9524fae0549927bf02a2493d98150e49e6c0a3524f1e051992777028a493b58144e49cec079624e5e03c91272301e24938b80f0e49bfc064624de60321126e7018e4936d80c6e49b0c062e24d6e0315126ab01884934f80c3e49a1c060a24cf6030312662f9104932b7c86e4992be43524c7df21592626f8414930d7c1f64980bd80d24bedec05925def585492e97ac26496ebb0f524b5dd879925a2ec3a492cb761ce4962bb0d9
        else
          0x2575eef7392b977698095c5bb4b04adfdda54256e6ed2612b5b5ff9495a7affc64ad0d7fd92566ebfeb92b1f5f9409589afc8e4ac1d7e45255f6bf1d92ae35ced4956bae7664aafd148e255668a4512a9b451a49547a28ce4a9dd12a4254d6894e12a53444009523a21f04a8ed10f52545e887592a17436e49505a1b5e4a7fd0dad253e686d1929cf4310894e1a187c4a6ad0bfa2533e85fb12987428c494bda145e4a58d05f9252ae82fb9293f409849499a04ae4a46c6d152521e3685929031b424947b8d9fe4a3ac6cfd251be3679928c71b2a4945d8d93e4a2bc6c9d
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x25ccf0c5792e5b862b49727c31464b8de150125c570a7f92e1f853d89709c29e44b7ee0e1125bdf070792de38381496ebc1c064b72e0df925b7f06fb92da78339496cdc19c64b63e0cd925b07066b92d6b79ec496afbcf4e4b4ede05d25a5ef02d92d2378164968bbc0a24b42de04f259fef02292cf37810c9673bc0724b36de03725986f01692cb7780ac9655bc0424b27de01f25926f00a92c877804c963dbc0124b1bde00725896ef9292c3f77c8c9619bbe324b09ddf1725836ef8692c0f77c2c9601bbe124afaddf01257beef7f92bd377bd495e3bbde64aeeddee9
        else
          0x262e74fa093167a7cdc98a7d3c5a4c50e9e232626f4f109312ba785c9889d38044c41e9bfe261df4da0930e3a6cfc986bd366c4c32e9b32261674d95130a7a6c989847d35c64c1de46b5260d7235593053919a49823c8cce4c0be449926047224793017912309805c89084bfce1a1525fcf0d0592fdb8682497e7c33fe4bf0e19fd25f6f0cf992f938667497c3c33264bdee199125edf0cc392f578657497a5c32b44bcfe195125e670ca792f0f864949781c32444bbde191e25dd70c8d92ed3864649763c321e4baee190d25d5f0c8192e97863149745c31764b9ce18b9
      else
        if x < 27 then
          0x268cff6cc9345bfb65c9a27fdb1a4d10fed8b2686ff6c49341ffb4009a09fd9f04d01fecf4267f7f676133e3f8f3499ebfc7944ceffdba126767edcc933a7f6e5c99cdfb71a4ce3fdb8b266efeb701336bf5b6099affada84cd4fd6cc26677c5a09332fe2cfc998bf15e04cc2f8ae7265ffc572932f3e2b6c996df13fa4cb3f89fb2656fc4f8932abe27bc9949eb4144ca1f5a06264dfa0a093263d04dc992be826a4c92f412b264679f0093227cf7f89907e22224c80f1107263d75312931dfa986c98e3d3f724c6ee9faf2635f4fd6931a3a7e8c98c5d3e9a4c5fe9f43
        else
          0x26fa8cb80937c865bdc9bde32dea4dec196eb26f48cb749379865b7c9bc032a3c4ddd1951a26eb8c6e293750636ec9ba231b724dce18daf26e58c6d613720636909b7224cd24db61265f26d80932e936b44994c9b3c226024d9b112f726cc0897a9365444bac9b24225d24d8f112df26c3068e69360c3470c9afa1a24a4d7a0d11b26ba0688b135c4344489adc1a2144d6b0d10626b28672913588339389ab817f3a4d590bf9326a98327a93540193ac9a9404b724d47025af26a2012d6935040968c9a64024724d2f0122f269600916934a40488c9a3ffdb4a4d1cfeda3
    else
      if x < 30 then
        if x < 29 then
          0x275d94fa393ae0a7cf09d6a53e684eaf2844527561422193a9897a609d464bd1e4ea025e8c274e92f4213a5c965b49d284b2d64e912595d27459254493a20929fc9d04494b24e7f24a4f273e12526939e49290c9ce64947c4e7024a3a2735124fb1399c927c89cbc490924e5b24846272c1242113954920fc9c9e490744e4c2483627249241713918920a89c8043c5c4e3d21e2a271b90c70938d08637c9c62431aa4e2e218d3271410b9e9389485cec9c4442e624e1f2172f270c90a9813858854a09c20428e04e0d21468270390a30938108517c9bfc424ba4dfb2125b
        else
          0x27c3a083e13e0503f349efc81f964f7840ee027baa076c13dbd03b509ed881d984f6940ec827b32076013d81028049eba813ee4f573fe6027aa1ff2c13d38ff9449e967fc9e4f453fcad27a11fe5593cf0febe49e727f5e24f363faef27981fb8813cb4fdc209e547ee084f273f6fc27909b3fe93c78d9fec9e366cfe24f18367ef278919eee93c3ccf74c9e1867ba04f0933dc8278319ee293c0ccf6ec9dfa666fa4efa3337b277b999b893bd0ccdbc9dd6665f84ee8332f4276f977c493b70bbdfc9dac5c40a4ed32e203276695cfe93b28ae7ec9d8e573e24ec42b9ef
      else
        if x < 31 then
          0x28283976994135cbb28a094e5d8c504772ebd28223975d940f9c3ff4a076e1ff650356149d281930a49940b17fe38a052bff1450235e28128102f13b9406978638a02ebc31450115ddce28072eee5140215d4b8a00aaea5450025751d27fe2a6fe93fe5537ec9feca9be24ff354def27f6aa64013fa9531dc9fc8a84024fe1541f727ef2a0fa93f6d507ac9faaa5fb24fd252fd727e7a97e693f314bf289f92a5f7a4fc052eb127dea975793ee94ba9c9f6ea5d484fb452e9c27d72973293ead4b9889f50a5caa4f9c4111427cca088613e4d042409f20821104f8a41084
        else
          0x50d17cce928673e6739432df337ca18af98f850c27cc74285b3e2a9142cdf1538a160f8a9a50ad7c54a2853bdee894291ef71ca136f7ae050987bd6828493ddf81423deefa0a112f77c850867bbdc2841bddec14201eef40a0f4f568050777ab382838ba540941b9d29dca0d0e6e025065736f7282fb979b94171cbcb0a0b2e5e48505372ed5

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

def db : Database := MinorProducts.database 62605 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1517).map item

theorem count : rows.length = 1517 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 3,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4656,[(62814,false),(60501,true)]) ∧
    item 1 = (4657,[(62815,false)]) ∧
    item 9 = (4668,[(63292,false),(62152,true)]) ∧
    item 10 = (4670,[(63348,true),(60501,false),(62195,false)]) ∧
    item 198 = (4943,[(94859,false),(3,true)]) ∧
    item 1516 = (6896,[(519928,false),(741,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62605 by omega),
    MinorLinks.extend,MinorDictionary1441.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62605 := by
    by_contra! h
    rw [MinorDictionary1441.outside _ (Or.inr (show 62603 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1441

-- cert35 section ProductTrace1441
-- Generated by generate.py from 1441 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1441

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4656. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1441
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1441 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x15405418580530148051014004f0138615013404c1850613184804b01280490120611011c0460114044010c0421840041010003f00f860f00f403c183803b00e860d00e403800dc036183060b00d403400cc032182860900c4030182002f00b802d00b0607181802b00a860500a402818100270098025180c6021804024008c600008802117fc020007c5fe17f401e00745fc007001b17ec01a00645fa17e4018005c01600545f817dc014004c5f617d4012004401017d000f00385f300345f217c400c002c00a17c000900205ef001c006001400417b800300085ed0004000
        else
          0x2b80ad18f40ac02ac0aa02a463c02a00a718ec0a6029463a02900a318e40a20284638028009f18dc63618d409e027409c026c634026809918cc63202600970258095025009318c40920244090023c63018bc62e023808d023062d022c08a18b0089022062b18a8629021c08618a008502100830208081189c08001fc07e01f407c01ec62601e807901e0077189407601d462401d007301c8071188c07001bc06e01b406c01ac62201a80691884620187c61e01a00671874066019461c01900630188061186c61a018005f186405e017405c016c6180168059185c058015c056
      else
        if x < 3 then
          0x19bc66e19b466c19ac66a19a4668199c6661994664198c6621984660197c0fc03ec65e03e80f919740f803dc65c03d80f503d00f3196c65a03c80f119640f019600ef03b865703b40ec03ac0ea19580e903a065519500e7039865303940e4038c0e203840e019480df03780dd03700db036865119400d903600d7035864f19380d503500d3034864d03440d0033c64c192c0ce033464a19240cc032c0ca032464803200c7191c64603180c5191464403100c303080c1190c0c002fc0be02f464202f00bb19040ba02e464002e00b702d80b518fc0b402cc0b202c463e02c00af
        else
          0x1a641520544698054014f1a5c14e0534696053014b1a5414a0524148051c1460514694051014305081411a4c14004fc6921a4413e04f469004f013b1a3c13a04e468e1a3468c04e01371a2c13604d413404cc68a04c813104c012f1a2412e04b468804b012b04a81291a1c128049c1260494686049012304881211a14684048011f047811d1a0c682047011b04681191a04118045c680045811519fc67e19f4114044c67c19ec112044467a044010f19e410e0434678043010b19dc10a0424676042010719d41060414674041010319cc102040467204000ff19c40fe03f4670
    else
      if x < 6 then
        if x < 5 then
          0x67419c1b386cd066c19a1b3019906601971b2c6ca06581950650193064819106406c9063c18e063418c1b2018b062818906206c7061c18606146c6061018306081811b1418005fc6c405f817d1b0c17c05ec6c205e81791b0417805dc6c01afc6be05d81751af417405cc6bc05c81711aec17005bc6ba1ae416e05b416c1ae06b71ad86b51ad06b31ac86b11ac06af1ab86ad05ac16a1ab016905a06ab059c1661aa86a91aa06a71a986a51a906a305946a205901631a8416205846a0058015f1a7c15e057469e057015b05681591a74158055c69c1a6c156055469a0550153
        else
          0x7b81ed1bf41ec07ac6fc07a81e91bec6fa1be46f807a01e71bdc1e607946f607901e31bd46f41bcc1e207841e0077c6f207781dd07701db1bc46f007681d907601d71bbc1d607546ee07501d31bb41d207446ec07401cf1bac1ce07346ea07301cb1ba41ca07241c8071c6e81b9c1c607146e61b941c4070c6e41b8c1c207041c006fc6e206f81bd06f01bb1b841ba06e41b806dc6e01b7c6de06d81b506d01b306c86dd06c41b01b706db1b681af06b81ad06b06d906ac1aa1b606d706a41a81b581a706986d51b506d31b481a506906d1068c1a206841a01b4019f06786cf
      else
        if x < 7 then
          0x1cc47301cbc72e1cb472c1cac72a1ca47281c9c7261c9423a08e472408e02371c8c72208d82351c8423408cc23208c47201c7c23008bc71e08b822d1c7422c08ac71c08a82291c6c228089c71a08982251c64224088c71808882211c5c220087c716087821d1c5421c086c71408682191c4c218085c7121c4421608547101c3c214084c212084470e084020f083820d1c3420c082c20a082470c0820207081870b0814204080c70a0808201080070907fc1fe07f470807f01fb1c1c70607e81f907e01f71c141f607d470407d01f31c0c1f207c47021c047001bfc1f007bc6fe
        else
          0x1d847600a282890a202870a182851d7c2840a0c2820a0475e0a0027f09f827d1d7427c09ec27a09e475c09e02771d6c75a09d827509d02731d6427209c475809c026f1d5c7561d5426e09b426c09ac26a09a47541d4c268099c2660994264098c7520988261098025f1d4425e097425c096c7500968259096074f095c2561d38255095074d094c25209442501d3024f093824d093074b092c24a1d2824909207491d20747091c2461d182450910745090c74409082411d0c24008fc7421d0423e08f474008f023b1cfc73e1cf473c1cec73a1ce47381cdc7361cd47341ccc732
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb842e00b7c78a0b782dd1e247880b702db0b682d90b607870b5c2d61e182d50b507851e107830b4c2d21e082d10b407810b3c2ce1e0077f1df82cd0b302cb0b282c91df42c80b1c2c60b1477c0b102c30b082c11dec2c00afc77a0af82bd1de47780af02bb0ae82b91ddc2b80adc7761dd42b60ad42b40acc7740ac82b11dcc7720ac02af1dc42ae0ab42ac0aac7700aa82a91dbc76e0aa02a70a982a51db476c0a902a31dac76a0a882a10a8029f1da429e0a747680a7029b1d9c29a0a647660a602971d942960a542940a4c7640a482910a4028f1d8c28e0a347620a3028b
        else
          0x1ed03370cd83351ecc3340ccc3321ec83310cc032f0cb87b10cb432c0cac32a1ec03290ca07af0c9c3261eb87ad0c943240c8c7ac0c883211eac7aa0c8031f1ea47a80c7831d0c7031b0c687a70c647a61e943180c5c3160c547a41e8c3140c4c3120c443101e8830f0c387a10c3430c1e8030b0c2879f0c243081e7879d0c1c3061e703050c1079b0c0c3021e683010c007990bfc2fe0bf42fc0bec7980be82f90be02f71e5c2f60bd42f40bcc7960bc82f11e542f00bbc7941e4c2ee0bb47921e447900bb02eb1e3c2ea0ba478e0ba02e70b982e51e342e40b8c78c1e2c2e2
      else
        if x < 11 then
          0x1f8038b0e287df0e243880e1c3861f783850e107dd0e0c3821f703810e0037f1f6c37e0df437c0dec7da0de83791f647d81f5c3780ddc7d61f543760dd43740dcc3721f503710dc036f1f4c36e0db436c0dac7d20da83691f443680d9c3660d947d00d903630d887cf0d843601f3835f0d787cd1f3035d0d707cb0d6c35a1f287c91f203590d607c70d5c3561f183550d507c50d4c3521f103510d4034f0d387c30d3434c1f087c10d2c34a0d243481f003470d187bf0d143441ef83430d087bd0d043401ef07bb1ee833f0cf87b91ee033d0cf07b70cec33a1ed87b50ce4338
        else
          0x20043ea0fa43e80f9c3e60f943e40f8c8000f883e10f803df1ffc3de0f743dc0f6c3da0f647fe0f603d70f583d51ff43d40f4c3d20f443d00f3c7fc1fec3ce0f347fa0f303cb0f283c91fe43c80f1c3c60f147f80f103c30f083c11fdc3c00efc3be0ef47f60ef03bb1fd47f40ee83b91fcc3b80edc7f20ed83b50ed07f10ecc3b20ec43b00ebc3ae1fc03ad0eb03ab0ea83a90ea07ef0e9c3a61fb83a50e907ed1fb07eb0e8c3a20e843a00e7c39e1fa839d0e7039b0e687e90e643981fa07e70e5c3961f987e50e543941f903930e487e30e443901f8838f0e387e10e3438c
    else
      if x < 14 then
        if x < 13 then
          0x1124822112044711184452084444110c8201108441207c44010fc81e10f843d207481c206c43c10ec43a10e481a10e043710d8435206443410cc43210c481810c042f205c42e10b442c10ac81610a84292054428109c8141098425204c424108c4221084420204841f107841d107041b10688111064418105c41620404151050413104880f1044410203840f103880d103440c203040b1028409102080b101c80a10184052024404100c402100480810003ff0ff83fd0ff03fb201c3fa0fe43f80fdc8060fd83f50fd03f320143f20fc48040fc03ef200c3ee0fb48020fb03eb
        else
          0x12b04ab12a84a920fc4a8129c4a612944a4128c83e12884a1128049f20f449e127483c20ec49c126c49a1264498125c496125449420e84931248491124048f123848d123083920e048b12284891220487121848520dc484120c482120448011fc83611f847d11f047b20d447a11e447811dc83411d847511d047320cc47211c483211c046f20c446e11b483011b046b20bc46a11a4468119c82e1198465119046320b482c118846120ac460117c82a117845d20a445c116c8281168459209c458115c4561154454114c8261148451114044f2094824113844d113044b208c44a
      else
        if x < 15 then
          0x142c86014285091420507217c506141485e14105031408501140085d13fc4fe13f44fc21704fb13e885b13e44f813dc4f621684f513d085913cc4f221604f113c085713bc4ee13b44ec21584eb13a885513a44e821504e7139885313944e4138c4e221484e113804df137885113744dc136c4da21404d9136084f135c4d613544d421384d3134884d134484c13404cf212c4ce133484a13304cb13284c921244c8131c4c613144c4130c848211c4c213044c012fc84612f84bd12f04bb211484412e84b912e04b7210c4b612d44b412cc84212c84b121044b012bc4ae12b4840
        else
          0x222056315888871584560157c55e221855d1570885156c55a22108831564558155c5562208555155055315488811544550220054f153854d153087f152c54a152454821f8547151887d151454421f0543150887b150454021e853f14f853d14f053b14e887914e453821e053714d853514d053314c887721d887521d053114c087314bc52e21c887121c086f14b452c14ac52a14a452821b886d149c52621b0525149086b148c522148452021a851f1478869147451c21a051b14688671464518145c516219886521908631454514144c51221888611444510143c50e143450c

private def selectorPage1 (x : Nat) : Nat :=
  if x < 17 then
    0x16fc8ac16f85bd16f08ab16ec5ba16e45b822a85b716d88a916d45b416cc5b222a05b116c05af16b85ad229c8a616b05ab16a85a916a08a5169c5a616948a4228c8a216905a322845a216848a0168059f227c59e167489e167059b227459a1664598165c89c1658595226c594164c89a16485912264590163c898163858d1630897162c58a1624588225858716185851610895160c582160458015fc57e225057d15f057b15e8893224857915e0891224057715d888f15d4574223857315c857115c088d223056f15b856d222c56c15ac88a15a856915a056722245661594564
  else
    0x8c223045ec17ac5ea23005e917a08bf22f88bd179c5e617945e422f05e317888bb22e85e117808b9177c5de22e05dd17705db17688b717645d822d85d717588b517545d422d05d317485d122cc5d0173c5ce17345cc172c8b217285c922c45c8171c8b017185c522bc5c4170c8ae17085c122b45c0

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        0x601017c405e10174405c1016c405a1016620581815a60559015240531814660501813a604d90132404b9012a40499012420488811c6046101108042201026040080fd303ec80f8303d100f2203c080ec4039d40e07036980d64034180c880314c0c32030480bf202ed00b7402c580ad402a500a36027d009a5024dc08f40234808b20219407f701e94076401c9006c601a8806460188805e40161805440141004d30128c04820118804330100c03c400e88036400ccc030300b8802860098802330084801d40068c0182005880124003900086001100004
      else
        0xba102e440b8882e020b7882dc20b6882d820b5882d330b3d02cb40b1d02c340af582b940ad502b140ab502a940a9502a140a75029670a41828c40a21028440a01027c409e88278209d1026e609a1826440979825860949824e40929024640909023e408e90238208d88232408c0822c408a1022440881021c40861021440841020c408210204408088200207f881fc207e881f8207d881f4207c881f0207b881ec207a881e82079881e42078881de4076901d64074181cc4072101c53070501bb606dd01b3406bd01a870682019a60651818e6062181844
    else
      if x < 3 then
        0x1139044a411190442410f9043a410d90432410b9042a410a0842621090842041071041841051041221040840c4102104044100103fc40fe103f530fbd83eb40f9d03e340f7d03db40f5d03d340f3d03c960f1503c140ef503b940ed503b140ead83a560e7d839a50e51839040e31038840e11038040df1037840dd1037220dc0836e20da9036460d81035c40d68835640d49034d50d25034450cfd433b40cd5833140cb5032940c95032140c7c831d20c65031540c45030d40c28c30640c10830220c0082fe20bf082fa20be082f620bd082f220bc082ec4
      else
        0x16c105ac416a4c5a541685059d41665059451639858a416190584215f20576615c1856a61599056241579055a41559055421548854a8150a053a814d1852e614a9052641489051c61459851241439050c2142885064140904ff313ed04f7413cd04ef413ad04e92139c84e52138c84e12137c84dd2136c84d92135c84d52134c84d12133c84cd2132c84c92131c84c52130c84c1212fc84bd212ec84b9212dc84b3412bd04ab4129d04a1612750499412550491412350489412150481411f50479411d50471411b504694119c846341184845c5115d44525
  else
    if x < 6 then
      if x < 5 then
        0x1ccd072f41cb4872b21c9d072341c7d071b41c55871141c2d870561c0506fd41be506f541bcc86f121bb506e941b9506e141b7c86db41b5d06d341b3946c861b1106c041af106b931ad506b321abd06aa51a9186a131a75069941a4d868e51a29068641a09067e419e90676419c9066e419a906646197d46596195506514193506494191c864521905063d418dd8633418bd062b4189d06234187d061b4185d06152184c860f4182d0607418148600517f105f7517c945ee417a905e64178905de4176905d64174905ce4172905c46170105bc416e105b44
      else
        0x23c908ee423a908e64238908da8235188d04233108c84230988be422e908b6422c908b0222b888a862289889c62261089262239088a422190880621e5c874521b9886a42199086242171885932155084f6211e0841620ed8837420cd082f420ad0821a206d88138203588058200507fd41fdd87f161fad87e561f8507dd41f6507d541f4507ca71f0a07be41ee907b821ed887ae81ea187a441e88879e41e69079641e49078e41e29078641e09077d51de5077541dc5076c51da1076621d90876041d6d475741d4d074e51d29074551d05073d41ce507372
    else
      if x < 7 then
        0x2b090abe42ae54ab542ac50aab62a9d0aa342a7d0a9b42a558a9142a2d8a8562a050a7d429e50a75429b60a6942989ca60229788a5c229610a54429488a50229388a46829108a40428f10a36628c90a2e428a90a24628888a20228788a1862845ca0b628194a02427f189f7527cd09ed627a509e542788c9dc6276109d44274109ca6271189be626e909b4626c109ad326a509a54267d899782645898b626158981425f50977625cd096d6259d895f825658955425324944824ee4934724b9892772489491c62459891242439090a424190900623e988f64
      else
        0x2ea90ba732e8d0b9f42e6d0b9832e510b9042e310b8842e098b7e42de90b7642dc90b6b72d9d0b6342d7d0b5b42d5d0b5342d3d0b4962d150b3f62ce58b3452cc10b2c42ca88b2822c910b2042c710b1842c510b0e62c290b0642c090afe42be90af552bbd8ae872b898ade42b690ad642b490ace42b218ac62

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x104cb8826543b6b42083f1041e8821203b7021dac20ed71876ce0406b2203530ed8908081c4040a1db080ed798807bc403da1d8e60ed6f8769883b56e20027100128763284003e2001d0ed5007fac43fd561dac20ec5d876a983b57a1fe9f0ff4e87fa5c3fd2a1da7e0ed32876a283f8ee1fc750ed3907996c3cb201d9e70fa2f87d1743e8b01f2d70f96a8766f83cbfe1ef2c0eca28765603b2aa1eeef0f77687bba03dcf21ee730ec738764f83b27a1ee710f73587b9a43dcc61d8d00ec7987ac643d6261d8b00ec6987aafc3d57a1d8e6
        else
          0xf2c808fda447ec623f5911fa988fd7047c1223e0311f0088f7ec47bf223df30eee3077a6447b9e23dcd0ec9207761c3bd2c1de990eec408ad7c456ba22b57115aa8777504567e22b3d1159b88acd44565e22b2d0eee308ac644562622b11115858776883bb1222b09115818762e83ce9e225a1112cd8796603ba462225911129888944444961db7c0f3848797983b86621107108828843fc421fa1dab60edf18765983cd8a20a09105018796403b71e209c1104dd8826e4413661dad6104cf8826743b2821db7a0edbe88267c4133a1d93e
      else
        if x < 3 then
          0xf1118a1d8450eb61dad6142a78a153450a7e2853d142a10a149c50a4a2851f1428e8a145c50a2a1e250142808a13ec3bbaa284f9142798788d03c41e284f114275876b083c41227fd113fe589ff244ff861dd9a0f11189fee44ff6627fb113fd589fea44ff461e1b213ea489f50c3c41c1dd890f0f90787d43bb0c1da730f0ba0784d44e6222730b0ed2d0782b44bc5e25e2d0ef1d07a06c4b80e25c0512dff896ff43d00025387129c287666c3bfa41dfd5129c3894e143b3381e7d71221489108c488422441b0f397079f344845e2422d
        else
          0x728b87845c3b62e1d9170e98762a83b1562e1cf170e6800360000f22e151170a58762a8000da2e149170a18762a8000622e111170858762a80004a2e109170818762a8000321d8aa0ec558000603c7ba2a9a7154d28aa67c5533a1df4c0f19f8a7f1c53f8a1db7c14ddf8a6ef45376e29bb50f1128a6ebc5375a1e3520f1aa8a6efc5377a29bb714dda8a6ebc5375a1e2220f19f8a6e645372629b9114dc5877ac83c6861e20e14c638a63143c6881e34314c610a561c52b0a1e32c0f1368a427c5213a1e2f40ed84878aa03b5c61e26c
    else
      if x < 6 then
        if x < 5 then
          0x173f98762b83b1622e801173fd8b9fe45cfe6001ba173ef8b9f74003461d8b0173e48b9f0c009161d8ae0ec588b9f245cf860018a1734f8b9a74003461d8b00ec588b9a845cd36001a20ec578b94bc5ca5a003520001d8b945c5ca2a1d8b00ec578b945c5ca2a0033a000118762c0002122e411172058b90245c8061d8aa0007e8b90045c7f62e3f9171f98762a8001b22e3d1171e58762a80019a2e3c9171e18762a8002122e211171058b88245c4061d8aa0007e8b88045c3f62e1f9170f98762a8001e22e1f1170f58b87a45c3c61d8aa
        else
          0x186068763403b19e30b27185928012e80032e30b07185828763403b1a2309d1184e58c2724613860003a002168c1d9c60eca1d8cc0ec658c1d9c60eca0012c0ec668003f460e4c000d9183848c1c0c3b1941d8cb183178c18b460c4e30625000360004b4609d2304e30ec65000394609223048b0ec65076334609223048b001f20bce9c5e74a2f39f179ce8bce5c5e72a1d8b80ec588ba2a45d1462e8a11744d8ba2645d1260021a174288ba12c009d62e849174218762b83b1622e851174258ba1245d086001ea174008b9fec009762e7f9
      else
        if x < 7 then
          0xec698c377c61bba0026c0ec698c373c61b9a002540ec698c36fc61b7a0029c0ec698c36dc61b6a002900ec698c369c61b4a002780ec698c367c61b3a0026c0ec698c365c61b2a002600ec698c363c61b1a002540ec698c361c61b0a002480ec698c347c61a3a001ac0ec698c343c61a1a001940ec698004703b1a600110000828763483b1a6001040007c8763483b1a6000f80ec698003b03b1a6000e00ec698003503b1a6000c80ec698001703b1a6000500ec698001103b1a6000380ec698000b03b1a6000200ec698000500034630c0f
        else
          0xec7a8c966464b260039a000418763c83b1ea003820003b8c962464b061d8f218f608c7aec004f231eb918f5987639863d6231eab001368c7aa463d461d8e618f448c7a0c004921d8e618f288c792c0050a31e4918f2187639863c8231e3b0013c8c78e463c661d8e618f108c786c004c231e1918f0987639863c2231e0b0012a8763983b1ce31e0f18f0680095063c1231e03001248763983b1ce31e0718f028009200035a31dd118ee58763980034231dc918ee18763980032a1d8e60ec738006506362231b0b0000a8763983b1c200078
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xec9f0009546ed52376a30ec9f0009546ec92376430ec9f0764fc6ea0e37505000c40dcfa46e7c6000e11b9f08dcf6c3b27c001f71b8d38dc6943b2780021b1b8638dc3143b2781d93b1b8638dc31400a341d93d1b8588dc2ac0040436f671b7b28001ac3b278001391b6548db28c3b26c1d9391b6048db00c00798001451b5188da8ac3b26c32ee9197718cbb8465db632ed9197698763e83b1e6328bf1945e8ca2dc6516a0021a194508ca26c004061d8f2194438ca214009d61d8f40ec798ca21c6510a001ea193b08c9d6c004061d8f2
        else
          0xeca507652c000901d9451bbf08ddf6c005941d9451bbe48ddf0c0054c1d9451bbcc8dde4c004bc1d9451bbc88dde2c004a41d945002a38dde103b28a377891bbc18009183b28a0020a000ff8765103b28a001fe000f98765103b28a001f20eca28007983b28a001aa000cf8765103b28a0019e0eca28006483b28a001860eca28ddd646eea60013e0eca28ddd246ee86001260eca28ddc646ee26000de0eca28002283b28a0007e0eca28001c83b28a000660eca28000a83b28a0001e0eca28000483b282002791bb630009846ed62376ab
      else
        if x < 11 then
          0xecb3800378726423931b0000f8765983b2c238fc11c7dd8e3ee471f660021a0ecb08e3c6471e26001ba000238e33dc719ea1d960000298765803b2b2388e11c46d800b283b2aa386991c3498e1a7870d1e3868d1c3438e1a143b2a81d9551c3448e1a0c70d1c383ef1c1f68e0f9c707ca1d9541c1ef8e0f74707ae383d50ecaa07655470732383931c1cf07652c6fd7e37ebd1bf5b8dfad4002b8001091bf108df86c3b294000fd1bf0c8df84c3b294001091be108df06c3b294000611bda08decec3b294000551bd9c8deccc3b29400049
        else
          0x1e4e78f27343b3381d99b1e4e78f273400828001091e4e38f27143b3381d99d1e4e48f270c002101d99d1e4088f202c790123c8030000607659c72d7e396bd1cb5b8e5ad40054c3966f1cb368e599c72cca005a70ecb407659c72cce39665002d38e59a83b2ce3966f1cb368e599c72cca002a61cb288e592c004be1d9661cb1c8e58cc0048e1d9660ecb48e58e472c66005460ecb38e58dc72c6a002460ecb38e587c72c3a0025e1cb038e581400a8e1d9680ecb38e581c72c0a002460ecb38e503c7281a000ea0006f8765983b2d2003de
    else
      if x < 14 then
        if x < 13 then
          0x2af8f81c47c0d61d9ae0ecd88f81c47c0d60025e001298f819c7c0ca1d9b00012f8f813c7c09a1d9b0001298f811c7c08a1d9b00ecd78f811c7c08a005520ecd780094c7c0841d9b11ef148f788c7bc423de1b0006f0f781c7bc0a000c70ecd80766c47bc123de03000630766bc7bb8e3ddc5001e300071c7a2923d1430eccf00062c7a2123d1030eccf076674799923ccc3000ae0004247988e3cc450ecce076674795d23cae30001e0005d4794ce3ca651e52f8f29743b3380015d1e5238f29143b3381d99b1e5238f2914008b800115
        else
          0x2065d9032e4819661d9e6206189030ac8185240c230ecf31030848183640c19206098767983b3ce40bd7205ea902f683b3ce40bc7205e2902f283b3ce40a972054a902a683b3ce40a8720542902a283b3ba3ffe11ffed800a107ffae3ffd50013c8767703b3ba3ffd91ffe98009e03b3ba3ff611ffad800a10003ba3feff1ff7e876770003a23fef71ff7a8767700038a1d9dc0ecee8007103b3b6004c4000b48fe3847f1b61d9d2000ae8fe3647f1a61d9d2000608fd7047eb761d9d20005a8fd6e47eb661d9d2000548767483b3a6000a8
      else
        if x < 15 then
          0xed30000acc9198e48cc50ed3007697c9198e48cc5002d9076984915d248ae324570922b6c0027c00291243f8921fac3b4b41da5d243f8921fac00b2000285243f4921f8c3b4b41da5b243c3921e14005081da5b24383921c14003700022724173920b943b4b01da59240f89207ac004640016923ef491f78c3b4a4000fd23eb491f58c3b4a40017523db891edac3b4a41da09213ec909f4c0054c427bf213de800afc3b4101da09213d4909e8c0054c1da09212b89095ac002940013f0ed040767f4839b241cd30010d0002cc3b3f840cc1
        else
          0x246e612372491b86002a50ed311236c491b56002810ed311236a491b46002750ed3107699491b5248da3002ba12364491b16002510ed310005843b4c4001550ed31076994008a8001310ed3107699400860001250ed3107699400848001010ed310003d43b4c41da65001fa0003443b4c41da65001e80003143b4c41da65001e20002843b4c41da65001d00002543b4c41da65001ca0001c43b4c4000650ed310001043b4c41da65001a00000d43b4c41da650019a0000443b4c41da6500188076984919e248ceb0015f000acc919ce48ce5

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x24e3692719c938ca49c5f24e2e800400938ae49c5524e279271349388e49c45001fa8769e03b4ee49c5724e2a92713c9389a49c4724e228003d03b4d249181248bd9245e4922e6001440008a9244bc9225a49127248928769a03b4d2490e9248718003903b4d249071248358002403b4d24906924831800210002a248f8f247c6923e1c91f0a1da680008a923cbc91e5a48f27247928769a0001e248eef247768769a0001ca48ee7247728769a0000621da680ed348000c03b4d248e11247058000603b4c648dff246fe800b803b4ca002b1
        else
          0x26dc7936e34002881dab726c43936214001984c7012637d931be498de61daa20ed3f9293fc949fa4a4f72527a8006e8000d64a249251218769f83b5024a21925109800ce83b5020030a0ed3b927adc93d6a49eaf24f56927a9c93d4a002d40ed3b92793c93c9a49e4724f228009d03b4ee49e3f24f1e9278dc93c6a002800ed3b9278bc93c5a49e2724f128009d093c4249e1b001288769d893c3249e13001228769d83b4ee49e1724f0a8009103b4ee49e0724f028009103b4ee49daf24ed68007c0003221da760ed3c8012403b4ee49c6f
      else
        if x < 19 then
          0x152876b583b5ae4fc6f27e368009d0004a24fc5127e25876b583b5ae4fc4f27e268009403b5ae4fc4727e228009409f6424fb1b000c2876b583b5ae4fb1f27d8e8006103b5ae4f9df27cee800310009a64e05127025876ae83b57a4e051270258007483b57a4e031270159380a49c046001ba000d793807c9c03a1dabc0ed5e9380249c0060018a0ed5d93801c9c00a0048a000e9937d3c9be9a1dabc0ed5d937d3c9be9a004d2000d7937c7c9be3a1dabc0ed5d8006bc9be340018b26f83937c143b5784ddaf26ed680008c3b5781dab7
        else
          0x28ec28006143b608510f128875800a44a21d2510e30ed791442c4a21560026d0ed791442a4a2146002610ed79076bcca214e510a500130076bcca205e5102d001361440a4a2046002610ed79076bcca204e5102500130076bcca1f9e50fcd000ca076bcca1f8e50fc5000c40006b43b5e41daf3000d6000654a1f2250f8b0ed79000544a0f5e507ad0ed76000514a0f4e507a50ed760002443b5d8503012817d940be4a05e61dae20ed72940be4a05e6502fe2810f940874a042e502150ed7214083ca041a5020728102876b909f9124fc83
    else
      if x < 22 then
        if x < 21 then
          0x2c9e1964f38004da593bf2c9de876df03b6fa593912c9c5800a40b245e5922d000d0876df000a1e58ebf2c75e876de00046658df12c6f5876dd83b6f258df12c6f58014c8003d658da92c6d1876dd8002a2589bf2c4de876dd03b6ea586112c3058002103b6e2584b12c2559612a4b0946584b62c123960914b047e5823d0edb8076c14a3e0251efb28f7c947bcc005c051eb728f5a800a943b60851eaf28f56800ac43b60851ea728f52800a943b6081db0328f53947a9400b48001f10ed82076c0c009e051d8f28ec68006443b60851d87
        else
          0xeddd076ec4b79c25bcdb00165076eacb701e5b80d2dc01076eacb6f9e5b7cd2dbe116d904b6c765b6392db19876ea83b7465b2ef2d97696cb9cb65ca001740008a96c8e4b64661dba20edd196c6dcb636a000b40008a96c0e4b60661dba20edd2800454b606c000b52d7dc96becc3b744000610edd1000d24b5e7e5af3d0edd2076e3c00bc25a6f72d37a969be83b71e5a6ff2d37e969bdcb4dea002e00edc7801754b4de05a6492d3218009143b71c1db8f2d323969914004881db7d2c9e8964f2cb2792593c30013c076df400af2593c9
      else
        if x < 23 then
          0xba0003043b900000c10ee400009acc9d0264e7b0ee2300091cc9cd264e630ee231930c4c9856000df0ee2300077cc7ebe63f5d0ee1c0770ccc73ce639e531cef98e774001680017531c3898e1ac3b8645e96f2f4b697a59cbd2ca005a70edf2076f8cbd2de5e96d2f4b397a5940054c1dbe32f48397a4140048c5e7412f39d8004fc3b7c45e7292f39180049c3b7c4000d32f38c979c4c3b7c41dbe5001e3076f8c0018c1dbbb2e32b971954004e85c64f2e3268016043b7781dbbb2e327971934005001dbbb2e323971914004e8001c1
        else
          0x36cc79b66343b9c01dcd7368539b42940054c001333673c9b39cc3b9ac1dca33527f9a93f4d49e46a491352459a9224d49061dca20ee4d9a6bfcd35fa002e0001108772683b93a0052034ce89a672c003821dc9a349d79a4eb4d274e693a50ee4a07724cd275e693ad349d1077254d25f2692f33497f1a4744d2396691c9348e18772483b92268de1346ed800b28d19de68ced346739a33943b9181dc8d345949a2c8cd165c1dc873437b9a1bd4005201dc87342ff9a17f400388001dd0ee431a0e04d06f60005d0ee43077204cfff267ff3
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x3aa919d5484eaa36755193aa89877538002a273c9139e459cf224e790673c8139e3d8774c80019a73bc939de18774c80006273b1139d858774c80001a1dd320ee998000303ba6273a5139d259ce924e748673a4139d1d800a883ba62739f139cf59ce7a4e73c60027239bdb9cded4001e61dd30000198774c03ba56736ff39b7e800b80e6d32736930013a8774a83ba5a7369939b498015d00054e731e7398f28774a03ba5272ff1397f58004f83ba4672ce7396728009e0e572272b8b000e8877488e54a272a4b00088877488db32e6d995
        else
          0x3b1a49d8d0cec6827633b000fb077564ec672763333b1989d8cacec65276323000f5077564ec5d2762e33b1709d8b6c0038c1dd593b16c9d8b4cec5a2762cb3b1649d8b0c00374762993b14980125c3baac1dd593b14c9d8a4c0032c1dd593b1489d8a2cec51276283000c51d84fcec27a001af3b09b9d84d43bab01dd593b0189d80acec052760230001d07755cebf8e75fc53afdf9d7ef40074c1dd573afbb9d7dd4006ec000473af9b9d7cd43bab01dd573af9b9d7cd40068c75a0f3ad0680000c3baa81dd4f3ac279d6134eb08475529
      else
        if x < 27 then
          0x3d0928006e83bb3a7a0393d0198013183bb3a79e993cf49800c583bb3279c793ce398004e03bb3279c713ce359e71a4f38c60012c0eecb800424f38641dd993ce049e700c001981dd993cda49e6d0cf368279b3b0003c077664f367279b333cd989e6cacf365279b2300036077664f352279a8b3cd449e6a0c00018001513cd0f9e6874f342e79a150eecc0004e4f33ee799f50eecc0003c4f333e7999d0eecc000334f330e799850eecc1de184ef0b6000f30eeb9077564ec7427639b3b1cc9d8e4cec7227638b3b1c49d8e0c004341dd59
        else
          0x12a87785100e0e80705001248778500035a806cf4036687785000342806c740362877850003121de140ef0a80062100a1e8050d40283a01414001921de1440217a010b40005a80427402128778510083e8041d00010a0105d0082a1de1440203a01014000121de140eefc9fb604fdaf67ed793f6b9800a88fd6b27eb53002298777d8fcabe7e55d001398777b0fc81e7e40d000c18777b03bbae7cb4f3e5a69f2d1cf968a7cb3a3e5849f2c0cf96027cafb3e57c9f2bcc3bbac7c7613e3ad9f1d64f8ea61ddd60eecd9e84bcf425a7a127
    else
      if x < 30 then
        if x < 29 then
          0x45c2e8009b03bd668b84745c2280092116e328b713000ca877ac916c028b5fb00076a2d7e516be61deb20ef58a2cf45167968b3c9459e18008680044e8b2d74596a877ac03bd5e8b2d74596a801498003d68b2a745952877ac1162ee8b1750003b877ac03bd568aea7457528004b0002a28ac414561d877aa83bc9a848b942459a122c509156848a9424518008683bc9a8487142435a121a5090c6001ea41b48a0da2c005461de3a0ef1da0da3d06d1a002a20ef1ea0da2506d06005a24039fa01cf4004f2807374039a87785100e1e8070d
        else
          0x10d077d8d2bbde95ded4aef3a57794003741df4d4a290a5146c004e49403f4a01ea500dd2806a9402f4a016a5009d2804a1df480efa3a500dd2806a9402f4a016a5009d2804a9403a4a00fa500752802e940154a007a500352800e940050efa424fdbd27eda93f6749fb2a4fd7d27eba1df480efa3a4fdbd27eda93f6749fb2a4fd6927eae93f5549fa7a4fd3527e8e93f450efa424f1052787693c3949e19877d183bdf68ffef47ff6a3ff9d1ffca0027247f70a3fb6d1fdb28fed3000e5877be91ef9e8f7cd000f1877bc03bd668b85f
      else
        if x < 31 then
          0xefea800f653792c984794c23980042c3bf241df934c223a6111400184983114c185a60c2530606000030efc9077db52cd72966b34b358a59aad2cd52966a3001532599a52ccc6966614b32d8016cc3bed41df6d4b334a5998d2ccc29665b001592598fd2cc7a0026b4b31ba598d43bed8966174b30a80094c3bed81df6d4b30ca5984c004a41df6d4b308a5982d2cc129660300123077db52cbb2965d300129077db52cba2965cb4b2e4a5970c0048c000df4b1aba58d552c69e9634d0efb6077d8d2bd6e95eb54af57a57ab52bd4e95ea5
        else
          0x54932aa497d524baa926a547a0aa3ced51e72a8f330f05329735d4b9aa002790f03c0781e54b942a5c9b52e4ca9724c004a8001dd52dffa96ff43c0f0001d152dfba96fd43c0f0a3c0751e028781603c092a2b81515bda8ade5456e6002a2514aba8a554002a61e048505b0a82d6c003661e01e000cba71065388261dfd60efeaa6ff4537f969bfc94dfe18005703bfaa9bf894dfc1a6fe0537ef6001380efeaa6fb2537d869bec14df5d8002a0002d29bd574deaa877f500022a9bcd74de6aa6f33d3799a1dfd40007ea6f31d3798a1dfd4

private def payloadPage2 (x : Nat) : Nat :=
  if x < 35 then
    if x < 33 then
      0xf0b38000903c2b2b62015b0fdad87e56c3e6b61f15b0f5800ba8000961e1580f09aacda2566d06002780f09aacd86566c26001c459b07acd83400372b360759b028784d16686eb3435000828784d03c25ab2a69595318005715dbf2aedf3000b58783e83c1aaac3d1561e5ab0f2558786002a60f0658004703c196001100f0658003803c192ab6d155b65aadb2556d860021a54f37aa79b553ccea9e6554f2faa79743c1601e0af54f37aa79b553ccea9e6554f2d2a780553bf6a9df954ef98782b952fbea97dd001698782b03c14ea9267
    else
      if x < 34 then
        0xf11107888d8605ec302d000c807888d8604ec30256180fb0c07400308001a360a0fb050743c4101e2036084bb042558211ec108d000a207880d81efec0f7d607bbb03dd4001200015160710b0386c3c404000e5606d0b0366c3c4041e203606cbb03654001b01e2036061fb030f4000601e1a95dd00aee7ed773f2bb9f35dcf8aee7ac0047cbb8bf5dc5e8006bc3c350bb3d95d9e9aecf4576796bb3c95d9e1878688003221e178000c28785e03c2f20018400078adbbc56ddd61e16600072adbba56ddc61e166000128785983c2d200324
      else
        0x11f334fa59a7c6cd3e1669edb34f659a7a61e2be0f15db333fd999facccf76667a800ba999952ccca30015d878ae83c57accca9666518016e993f62c9fab00136878a483c52ac9fb164fd58015b0002a2c96af64b56878a303c4dec7bff63dfeb1efdd8f7ea002ea000558789b83c4bac6a2963511b1a8b98b05ec582d000cd87893187e22c3f0b61f84b0fc0c3c46c1e23761dcfb0ee7587724c31b1618d5800ac43c444c3191618c5800a9586312c31830f11107888d862fec317d0014007888d8629ec314d0012230c0c58605600191
  else
    if x < 36 then
      0x11f078fddc3fcee1fe570fefb87f75c3fa4e1f2170f8db87c65c3e261e3f60f1fcb87c65c3e26e1f1e0f1fbb87bbdc3ddae1ee2000e0878ef83c77e001b40012ab582e5ac1661e33e00130b58185ac0b61e33e0012ab58165ac0a61e33e0f19fb57f7dabfba001ac6afa0b57cec0035a1e33e6af9cb57ccc00342d5f316af95878cf83c67ad5c016adfd8008f80028ad54416aa1d878cd83c66ed54376aa1a8004e03c66ed531f6a98e8002403c666d51f76a8fab547e9a9ec2d4f5b6a7acb53d4c3c6641e2d7677ffb3bff59dfeeceff5
    else
      if x < 37 then
        0xf2bebf4e85fa736005907e950bf4a6c003ba1e57a7e94cbf4a4c003a2fd2917e9458795e8002eafc7817e3bd8795c83ca82f87017c37d800b283ca6af7a017bcfd8008f83ca62f74c97ba61bdd339ee91ef748d7ba43bdd215ee8fef747d0f29807948debffef5ffd00175079235d70d2eb8630026000097dd54beeaa5d0f2400791b5d2e02e96fb000c0000455d2cbee965d0f236000455d27bee93dd0f23607908dc9c3ee4e1d7270907901dc67fee33fd719fbb8cfd400594e33017197d8009ac3c80c1e40171600b8afedc57f2e2bf3
      else
        0x1fbbe2fddeb001588796083cb0a002b17eef73f76a5fbb46002810f2c1000afdfb1befd8dd0f2c00795fdfb1befd8dd002df0795fc0057efd8e000136bf4f85fa7b61e57a00148bf4e85fa7361e57a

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

def leftover : Clauses := (List.range 726).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1517 then (item (selector i)).2
  else remaining ((selector i - 1517) % 726)

def suffix : Clauses := (List.range 2243).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 726 ∧ suffix.length = 2243 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1517) % 726,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 726)),rfl⟩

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
    [[(62814,false),(60501,true)],
     [(62815,false)],
     [(60531,false),(62814,true),(62815,true),(60521,true)],
     [(62857,false),(60521,true)],
     [(62860,false)],
     [(60504,false),(62857,true),(62860,true),(60537,true)],
     [(63281,false),(60531,true)],
     [(63284,false)],
     [(63285,false),(60541,true)],
     [(63288,false)],
     [(60520,false),(63281,true),(63284,true),(63285,true),(63288,true),(60574,true)],
     [(63289,false)],
     [(63292,false),(62152,true)],
     [(60575,false),(60531,true),(63289,true),(63292,true)],
     [(63348,true),(60501,false),(62195,false)],
     [(63350,false),(60578,true)],
     [(63351,false)],
     [(63348,false),(63350,true),(63351,true),(60586,true)],
     [(60588,false),(60578,true)],
     [(63382,true),(62156,false),(62195,false)],
     [(63382,false),(62207,true)],
     [(63850,false),(60578,true)],
     [(63851,false)],
     [(60639,false),(63850,true),(63851,true)],
     [(64044,true),(60531,false),(62195,false)],
     [(64046,false),(60639,true)],
     [(64047,false)],
     [(64044,false),(64046,true),(64047,true),(60659,true)],
     [(62152,false),(62253,true)],
     [(65082,false),(60722,true)],
     [(65083,false)],
     [(60729,false),(65082,true),(65083,true)],
     [(60741,false),(60722,true)],
     [(65354,false)],
     [(65355,false),(60508,true)],
     [(65358,false)],
     [(65359,false),(60724,true)],
     [(60735,false),(65354,true),(65355,true),(65358,true),(65359,true),(60766,true)],
     [(60755,false),(60509,true)],
     [(65365,false),(60509,true)],
     [(65368,false)],
     [(60769,false),(65365,true),(65368,true)],
     [(65550,false),(60729,true)],
     [(65551,false)],
     [(60752,false),(65550,true),(65551,true)],
     [(65554,false),(60741,true)],
     [(65555,false)],
     [(60517,false),(65554,true),(65555,true),(60763,true)],
     [(60721,false),(60783,true)],
     [(65782,false),(60785,true)],
     [(65783,false)],
     [(60531,false),(65782,true),(65783,true),(60793,true)],
     [(65794,false),(60785,true)],
     [(65795,false)],
     [(60804,false),(65794,true),(65795,true)],
     [(65961,false)],
     [(65964,false),(60785,true)],
     [(60809,false),(65961,true),(65964,true)],
     [(60828,false),(60785,true)],
     [(60769,false),(60864,true)],
     [(66590,false)],
     [(66591,false),(60566,true)],
     [(66596,true),(60769,false),(62169,false)],
     [(66596,false),(66590,true),(66591,true)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1441

-- cert35 section SumBatch1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1441 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
open Maths.Counterexample
open MinorDictionary1441 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1441 (db)
open ProductTrace1441 (selector remaining)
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
  4656 ≤ q.core ∧ q.core ≤ 6898 ∧ q.index < 726 ∧
    selector (q.core - 4656) = 1517 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4656 ≤ n ∧ n ≤ 6898 ∧ selector (n - 4656) = 1517 + k ∧
    ProductTrace1441.row (n - 4656) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1441.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 726))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1441.truth base B r) ProductTrace1441.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1441.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1441.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumOrder1441
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1441

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 2)) ++ (List.range' 4 2 ++ (List.range' 6 1 ++ List.range' 7 1))) ++ ((List.range' 8 1 ++ (List.range' 9 1 ++ List.range' 10 1)) ++ (List.range' 11 1 ++ (List.range' 12 1 ++ List.range' 13 2)))) ++ (((List.range' 15 2 ++ (List.range' 17 1 ++ List.range' 18 2)) ++ (List.range' 20 2 ++ (List.range' 22 2 ++ List.range' 24 4))) ++ ((List.range' 28 1 ++ (List.range' 29 1 ++ List.range' 30 1)) ++ (List.range' 31 1 ++ (List.range' 32 1 ++ List.range' 33 1)))))

def packet1 : List Nat :=
  ((((List.range' 34 4 ++ (List.range' 38 2 ++ List.range' 40 2)) ++ (List.range' 42 1 ++ (List.range' 43 1 ++ List.range' 44 1))) ++ ((List.range' 45 2 ++ (List.range' 47 1 ++ List.range' 48 1)) ++ (List.range' 49 1 ++ (List.range' 50 1 ++ List.range' 51 3)))) ++ (((List.range' 54 1 ++ (List.range' 55 1 ++ List.range' 56 4)) ++ (List.range' 60 1 ++ (List.range' 61 1 ++ List.range' 62 1))) ++ ((List.range' 63 1 ++ (List.range' 64 1 ++ List.range' 65 2)) ++ (List.range' 67 1 ++ (List.range' 68 3 ++ List.range' 71 1)))))

def packet2 : List Nat :=
  ((((List.range' 72 1 ++ (List.range' 73 15 ++ List.range' 88 14)) ++ (List.range' 102 1 ++ (List.range' 103 8 ++ List.range' 111 4))) ++ ((List.range' 115 28 ++ (List.range' 143 1 ++ List.range' 144 15)) ++ (List.range' 159 9 ++ (List.range' 168 1 ++ List.range' 169 3)))) ++ (((List.range' 172 5 ++ (List.range' 177 6 ++ List.range' 183 27)) ++ (List.range' 210 8 ++ (List.range' 218 6 ++ List.range' 224 1))) ++ ((List.range' 225 4 ++ (List.range' 229 16 ++ List.range' 245 11)) ++ (List.range' 256 2 ++ (List.range' 258 11 ++ List.range' 269 6)))))

def packet3 : List Nat :=
  ((((List.range' 275 9 ++ (List.range' 284 7 ++ List.range' 291 2)) ++ (List.range' 293 5 ++ (List.range' 298 3 ++ List.range' 301 2))) ++ ((List.range' 303 5 ++ (List.range' 308 5 ++ List.range' 313 33)) ++ (List.range' 346 12 ++ (List.range' 358 14 ++ List.range' 372 4)))) ++ (((List.range' 376 1 ++ (List.range' 377 2 ++ List.range' 379 12)) ++ (List.range' 391 8 ++ (List.range' 399 4 ++ List.range' 403 3))) ++ ((List.range' 406 12 ++ (List.range' 418 9 ++ List.range' 427 2)) ++ (List.range' 429 2 ++ (List.range' 431 4 ++ List.range' 435 5)))))

def packet4 : List Nat :=
  ((((List.range' 440 5 ++ (List.range' 445 8 ++ List.range' 453 3)) ++ (List.range' 456 1 ++ (List.range' 457 5 ++ List.range' 462 8))) ++ ((List.range' 470 2 ++ (List.range' 472 1 ++ List.range' 473 3)) ++ (List.range' 476 3 ++ (List.range' 479 4 ++ List.range' 483 2)))) ++ (((List.range' 485 1 ++ (List.range' 486 4 ++ List.range' 490 4)) ++ (List.range' 494 2 ++ (List.range' 496 2 ++ List.range' 498 1))) ++ ((List.range' 499 3 ++ (List.range' 502 2 ++ List.range' 504 3)) ++ (List.range' 507 4 ++ (List.range' 511 5 ++ List.range' 516 2)))))

def packet5 : List Nat :=
  ((((List.range' 518 1 ++ (List.range' 519 14 ++ List.range' 533 1)) ++ (List.range' 534 11 ++ (List.range' 545 3 ++ List.range' 548 3))) ++ ((List.range' 551 2 ++ (List.range' 553 2 ++ List.range' 555 11)) ++ (List.range' 566 3 ++ (List.range' 569 2 ++ List.range' 571 2)))) ++ (((List.range' 573 5 ++ (List.range' 578 4 ++ List.range' 582 1)) ++ (List.range' 583 2 ++ (List.range' 585 7 ++ List.range' 592 1))) ++ ((List.range' 593 2 ++ (List.range' 595 10 ++ List.range' 605 3)) ++ (List.range' 608 7 ++ (List.range' 615 1 ++ List.range' 616 1)))))

def packet6 : List Nat :=
  ((((List.range' 617 2 ++ (List.range' 619 1 ++ List.range' 620 4)) ++ (List.range' 624 2 ++ (List.range' 626 1 ++ List.range' 627 3))) ++ ((List.range' 630 1 ++ (List.range' 631 3 ++ List.range' 634 1)) ++ (List.range' 635 1 ++ (List.range' 636 1 ++ List.range' 637 4)))) ++ (((List.range' 641 2 ++ (List.range' 643 5 ++ List.range' 648 3)) ++ (List.range' 651 1 ++ (List.range' 652 2 ++ List.range' 654 6))) ++ ((List.range' 660 1 ++ (List.range' 661 7 ++ List.range' 668 2)) ++ (List.range' 670 1 ++ (List.range' 671 1 ++ List.range' 672 2)))))

def packet7 : List Nat :=
  ((((List.range' 674 1 ++ (List.range' 675 2 ++ List.range' 677 3)) ++ (List.range' 680 1 ++ (List.range' 681 1 ++ List.range' 682 2))) ++ ((List.range' 684 3 ++ (List.range' 687 1 ++ List.range' 688 6)) ++ (List.range' 694 2 ++ (List.range' 696 4 ++ List.range' 700 1)))) ++ (((List.range' 701 2 ++ (List.range' 703 1 ++ List.range' 704 3)) ++ (List.range' 707 1 ++ (List.range' 708 1 ++ List.range' 709 1))) ++ ((List.range' 710 2 ++ (List.range' 712 1 ++ List.range' 713 1)) ++ (List.range' 714 1 ++ (List.range' 715 5 ++ List.range' 720 3)))))

def packet8 : List Nat :=
  List.range' 723 3

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ (packet7 ++ packet8))))

theorem partition : ordered = List.range 726 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumColumns1441
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1441

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62357,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62150,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62154,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62358,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62155,![0,1,2,3,5,4]⟩,⟨62151,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,2,3,4,5]⟩]
        else ![⟨62359,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62360,![5,0,1,2,3,4]⟩,⟨62250,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumPilot1441
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1441

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 5,[⟨0,4658,6,false,false,60531⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60522,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨60539,![0,1,2,3,5,4]⟩,⟨60541,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60521,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨60540,![0,1,2,3,5,4]⟩,⟨60542,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 3,[⟨1,4661,3,true,true,60504⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,2,4,5,3]⟩,⟨60532,![0,1,2,4,5,3]⟩,⟨60542,![0,1,2,4,5,3]⟩,⟨60552,![0,1,2,4,5,3]⟩,⟨60560,![0,1,2,4,5,3]⟩,⟨60570,![0,1,2,4,5,3]⟩,⟨60574,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,4,5,3]⟩,⟨60531,![0,1,2,4,5,3]⟩,⟨60541,![0,1,2,4,5,3]⟩,⟨60551,![0,1,2,4,5,3]⟩,⟨60559,![0,1,2,4,5,3]⟩,⟨60569,![0,1,2,4,5,3]⟩,⟨60573,![0,1,2,4,5,3]⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 3,[⟨2,4666,3,true,true,60520⟩]⟩,
   ⟨.column 4,[⟨3,4669,6,true,true,60575⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 2) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60579,![0,1,2,3,5,4]⟩,⟨60581,![0,1,2,3,5,4]⟩,⟨60583,![0,1,2,3,5,4]⟩,⟨60585,![0,1,2,3,5,4]⟩,⟨60587,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60580,![0,1,2,3,5,4]⟩,⟨60582,![0,1,2,3,5,4]⟩,⟨60584,![0,1,2,3,5,4]⟩,⟨60586,![0,1,2,3,5,4]⟩,⟨60588,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 4,[⟨4,4673,2,false,true,63348⟩]⟩,
   ⟨.column 5,[⟨5,4674,6,true,true,60588⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 4 2) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,4,5]⟩,⟨62150,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62152,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 1,[⟨73,4888,5,false,false,12⟩,⟨74,4889,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨75,4892,6,true,true,60501⟩]⟩,
   ⟨.face 3,[⟨76,4895,6,true,true,60501⟩]⟩,
   ⟨.face 8,[⟨77,4898,6,true,true,60501⟩]⟩,
   ⟨.face 9,[⟨78,4901,6,true,true,60501⟩]⟩,
   ⟨.face 17,[⟨79,4904,5,false,false,108⟩]⟩,
   ⟨.face 18,[⟨80,4909,6,true,true,60501⟩]⟩,
   ⟨.face 19,[⟨81,4914,6,true,true,60501⟩]⟩,
   ⟨.face 20,[⟨82,4919,6,true,true,60501⟩]⟩,
   ⟨.face 21,[⟨83,4924,6,true,true,60501⟩]⟩,
   ⟨.face 48,[⟨84,4927,6,true,true,60501⟩]⟩,
   ⟨.face 49,[⟨85,4930,6,true,true,60501⟩]⟩,
   ⟨.face 52,[⟨86,4935,6,true,true,60501⟩]⟩,
   ⟨.face 53,[⟨87,4940,6,true,true,60501⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 73 15) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover3, ``cover49] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumStress1441
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1441

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame80 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,4,5]⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 1,[⟨313,5540,1,true,false,392⟩,⟨314,5541,6,true,true,60721⟩]⟩,
   ⟨.face 4,[⟨315,5542,1,true,false,410⟩,⟨316,5543,6,true,true,60721⟩]⟩,
   ⟨.face 5,[⟨317,5544,1,true,false,416⟩,⟨318,5545,6,true,true,60721⟩]⟩,
   ⟨.face 8,[⟨319,5546,6,true,true,60721⟩]⟩,
   ⟨.face 9,[⟨320,5547,6,true,true,60721⟩]⟩,
   ⟨.face 12,[⟨321,5548,1,true,false,458⟩,⟨322,5549,6,true,true,60721⟩]⟩,
   ⟨.face 13,[⟨323,5550,1,true,false,464⟩,⟨324,5551,6,true,true,60721⟩]⟩,
   ⟨.face 16,[⟨325,5552,1,true,false,482⟩,⟨326,5553,6,true,true,60721⟩]⟩,
   ⟨.face 17,[⟨327,5554,1,true,false,488⟩,⟨328,5555,6,true,true,60721⟩]⟩,
   ⟨.face 20,[⟨329,5556,1,true,false,506⟩,⟨330,5557,6,true,true,60721⟩]⟩,
   ⟨.face 21,[⟨331,5558,6,true,true,60721⟩]⟩,
   ⟨.face 24,[⟨332,5559,1,true,false,530⟩,⟨333,5560,6,true,true,60721⟩]⟩,
   ⟨.face 25,[⟨334,5561,1,true,false,536⟩,⟨335,5562,6,true,true,60721⟩]⟩,
   ⟨.face 28,[⟨336,5563,1,true,false,554⟩,⟨337,5564,6,true,true,60721⟩]⟩,
   ⟨.face 29,[⟨338,5565,6,true,true,60721⟩]⟩,
   ⟨.face 49,[⟨339,5568,6,true,true,60721⟩]⟩,
   ⟨.face 52,[⟨340,5571,1,true,false,698⟩,⟨341,5572,6,true,true,60721⟩]⟩,
   ⟨.face 53,[⟨342,5575,6,true,true,60721⟩]⟩,
   ⟨.face 56,[⟨343,5578,6,true,true,60721⟩]⟩,
   ⟨.face 57,[⟨344,5580,5,true,false,149222⟩]⟩,
   ⟨.face 63,[⟨345,5583,1,false,false,368⟩]⟩]

theorem match80 : passed cols frame80 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 313 33) :=
  (batch columns_checked frame80_checked match80).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨62356,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61857,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62598,![1,2,3,4,5,0]⟩,⟨62603,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨61858,![1,2,3,4,5,0]⟩,⟨62584,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 53,[⟨723,6893,6,true,true,62145⟩]⟩,
   ⟨.face 59,[⟨724,6897,2,true,true,519927⟩,⟨725,6898,6,true,true,62145⟩]⟩]

theorem match192 : passed cols frame184 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 723 3) :=
  (batch columns_checked frame184_checked match192).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover80, ``cover192] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumPacked1441_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1441

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 4,[⟨6,4676,2,true,false,63382⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 6 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,3,4,5,2]⟩,⟨60577,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,5,4]⟩,⟨60635,![0,1,2,3,5,4]⟩,⟨60637,![0,1,2,3,5,4]⟩,⟨60639,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60522,![0,1,3,4,5,2]⟩,⟨60578,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60634,![0,1,2,3,5,4]⟩,⟨60636,![0,1,2,3,5,4]⟩,⟨60638,![0,1,2,3,5,4]⟩,⟨60640,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 5,[⟨7,4679,6,false,false,60639⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,3,4,5,2]⟩,⟨60587,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60640,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60648,![0,1,2,4,5,3]⟩,⟨60654,![0,1,2,4,5,3]⟩,⟨60658,![0,1,2,4,5,3]⟩,⟨60660,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,3,4,5,2]⟩,⟨60588,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60639,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60647,![0,1,2,4,5,3]⟩,⟨60653,![0,1,2,4,5,3]⟩,⟨60657,![0,1,2,4,5,3]⟩,⟨60659,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 4,[⟨8,4683,2,false,true,64044⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62253,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 4,[⟨9,4684,5,false,true,62152⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 9 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def groups81 : List Group :=
  [⟨.face 1,[⟨346,5586,5,true,true,12⟩]⟩,
   ⟨.face 3,[⟨347,5587,5,true,true,24⟩,⟨348,5588,6,false,false,60724⟩]⟩,
   ⟨.face 18,[⟨349,5591,6,false,false,60724⟩]⟩,
   ⟨.face 19,[⟨350,5594,6,false,false,60724⟩]⟩,
   ⟨.face 22,[⟨351,5599,6,false,false,60724⟩]⟩,
   ⟨.face 27,[⟨352,5604,6,false,false,60724⟩]⟩,
   ⟨.face 42,[⟨353,5607,5,true,true,66⟩]⟩,
   ⟨.face 43,[⟨354,5610,5,true,true,72⟩]⟩,
   ⟨.face 50,[⟨355,5614,5,true,true,114⟩]⟩,
   ⟨.face 54,[⟨356,5619,6,false,false,60724⟩]⟩,
   ⟨.face 58,[⟨357,5624,5,true,true,162⟩]⟩]

theorem match81 : passed cols frame7 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 346 12) :=
  (batch columns_checked frame7_checked match81).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60721,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60723,![0,1,2,3,5,4]⟩,⟨60725,![0,1,2,3,5,4]⟩,⟨60727,![0,1,2,3,5,4]⟩,⟨60729,![0,1,2,3,5,4]⟩,⟨60731,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60724,![0,1,2,3,5,4]⟩,⟨60726,![0,1,2,3,5,4]⟩,⟨60728,![0,1,2,3,5,4]⟩,⟨60730,![0,1,2,3,5,4]⟩,⟨60732,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 4,[⟨10,4687,6,false,false,60729⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 10 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,2,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60733,![0,1,2,3,5,4]⟩,⟨60735,![0,1,2,3,5,4]⟩,⟨60737,![0,1,2,3,5,4]⟩,⟨60739,![0,1,2,3,5,4]⟩,⟨60741,![0,1,2,3,5,4]⟩,⟨60743,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60721,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60734,![0,1,2,3,5,4]⟩,⟨60736,![0,1,2,3,5,4]⟩,⟨60738,![0,1,2,3,5,4]⟩,⟨60740,![0,1,2,3,5,4]⟩,⟨60742,![0,1,2,3,5,4]⟩,⟨60744,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 4,[⟨11,4688,6,false,false,60741⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 11 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,2,3,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60724,![0,1,2,4,5,3]⟩,⟨60736,![0,1,2,4,5,3]⟩,⟨60746,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60757,![0,1,2,3,5,4]⟩,⟨60761,![0,1,2,3,5,4]⟩,⟨60763,![0,1,2,3,5,4]⟩,⟨60765,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60507,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,4,5,3]⟩,⟨60735,![0,1,2,4,5,3]⟩,⟨60745,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60758,![0,1,2,3,5,4]⟩,⟨60762,![0,1,2,3,5,4]⟩,⟨60764,![0,1,2,3,5,4]⟩,⟨60766,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 5,[⟨12,4693,5,false,false,60735⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 12 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,2,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨60510,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60756,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩,⟨60772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60509,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60755,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60769,![0,1,2,3,4,5]⟩,⟨60771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 1,[⟨13,4694,6,true,true,60755⟩]⟩,
   ⟨.column 5,[⟨14,4697,6,true,true,60769⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 13 2) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60518,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60730,![0,1,2,4,5,3]⟩,⟨60742,![0,1,2,4,5,3]⟩,⟨60752,![0,1,2,4,5,3]⟩,⟨60764,![0,1,2,4,5,3]⟩,⟨60772,![0,1,2,4,5,3]⟩,⟨60776,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60779,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60729,![0,1,2,4,5,3]⟩,⟨60741,![0,1,2,4,5,3]⟩,⟨60751,![0,1,2,4,5,3]⟩,⟨60763,![0,1,2,4,5,3]⟩,⟨60771,![0,1,2,4,5,3]⟩,⟨60775,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60780,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 0,[⟨15,4700,6,false,false,60752⟩]⟩,
   ⟨.column 1,[⟨16,4703,1,false,false,60517⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 15 2) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60522,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60721,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60781,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60783,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60785,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60521,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60722,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60782,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60784,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60786,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 3,[⟨17,4704,3,true,true,60721⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 17 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60532,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60731,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60786,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60794,![0,1,2,4,5,3]⟩,⟨60798,![0,1,2,4,5,3]⟩,⟨60802,![0,1,2,4,5,3]⟩,⟨60804,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60531,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60732,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60785,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60793,![0,1,2,4,5,3]⟩,⟨60797,![0,1,2,4,5,3]⟩,⟨60801,![0,1,2,4,5,3]⟩,⟨60803,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 1,[⟨18,4707,1,false,false,60531⟩]⟩,
   ⟨.column 4,[⟨19,4710,6,false,false,60804⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 18 2) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60542,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60743,![0,1,3,4,5,2]⟩,⟨60785,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60810,![0,1,2,4,5,3]⟩,⟨60818,![0,1,2,4,5,3]⟩,⟨60822,![0,1,2,4,5,3]⟩,⟨60826,![0,1,2,4,5,3]⟩,⟨60828,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60541,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60744,![0,1,3,4,5,2]⟩,⟨60786,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60809,![0,1,2,4,5,3]⟩,⟨60817,![0,1,2,4,5,3]⟩,⟨60821,![0,1,2,4,5,3]⟩,⟨60825,![0,1,2,4,5,3]⟩,⟨60827,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 0,[⟨20,4713,6,true,true,60809⟩]⟩,
   ⟨.column 4,[⟨21,4714,6,false,false,60828⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 20 2) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60566,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60769,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60851,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60864,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60565,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60770,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60852,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60863,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 3,[⟨22,4715,3,true,true,60769⟩]⟩,
   ⟨.column 5,[⟨23,4719,3,false,true,66596⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 22 2) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,2,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60576,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60779,![0,1,3,4,5,2]⟩,⟨60803,![0,1,3,4,5,2]⟩,⟨60827,![0,1,3,4,5,2]⟩,⟨60845,![0,1,3,4,5,2]⟩,⟨60861,![0,1,3,4,5,2]⟩,⟨60869,![0,1,3,4,5,2]⟩,⟨60871,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60575,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60780,![0,1,3,4,5,2]⟩,⟨60804,![0,1,3,4,5,2]⟩,⟨60828,![0,1,3,4,5,2]⟩,⟨60846,![0,1,3,4,5,2]⟩,⟨60862,![0,1,3,4,5,2]⟩,⟨60870,![0,1,3,4,5,2]⟩,⟨60872,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 0,[⟨24,4722,6,false,false,60845⟩]⟩,
   ⟨.column 1,[⟨25,4725,1,false,false,60575⟩,⟨26,4726,6,false,false,60861⟩]⟩,
   ⟨.column 3,[⟨27,4731,3,true,true,60779⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 24 4) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60882,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62196,![0,2,3,4,5,1]⟩,⟨62251,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60881,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 4,[⟨28,4734,5,true,false,62152⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 28 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def groups97 : List Group :=
  [⟨.face 5,[⟨445,5902,6,false,false,60882⟩]⟩,
   ⟨.face 7,[⟨446,5903,6,true,true,60881⟩]⟩,
   ⟨.face 14,[⟨447,5906,6,true,true,60881⟩]⟩,
   ⟨.face 22,[⟨448,5910,4,true,true,186395⟩,⟨449,5911,6,true,true,60881⟩]⟩,
   ⟨.face 46,[⟨450,5914,5,false,false,90⟩]⟩,
   ⟨.face 54,[⟨451,5917,6,true,true,60881⟩]⟩,
   ⟨.face 62,[⟨452,5922,5,false,false,186⟩]⟩]

theorem match97 : passed cols frame18 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 445 8) :=
  (batch columns_checked frame18_checked match97).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,3,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60596,![0,2,3,4,5,1]⟩,⟨60742,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60877,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60906,![0,1,2,4,5,3]⟩,⟨60914,![0,1,2,4,5,3]⟩,⟨60920,![0,1,2,4,5,3]⟩,⟨60924,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60927,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60595,![0,2,3,4,5,1]⟩,⟨60741,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60878,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60905,![0,1,2,4,5,3]⟩,⟨60913,![0,1,2,4,5,3]⟩,⟨60919,![0,1,2,4,5,3]⟩,⟨60923,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60928,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 1,[⟨29,4735,1,false,false,60595⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 29 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,3,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60614,![0,2,3,4,5,1]⟩,⟨60764,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60885,![0,1,3,4,5,2]⟩,⟨60913,![0,1,3,4,5,2]⟩,⟨60933,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60954,![0,1,2,4,5,3]⟩,⟨60960,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60963,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60613,![0,2,3,4,5,1]⟩,⟨60763,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60886,![0,1,3,4,5,2]⟩,⟨60914,![0,1,3,4,5,2]⟩,⟨60934,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60953,![0,1,2,4,5,3]⟩,⟨60959,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60964,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 2,[⟨30,4740,2,false,false,60763⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 30 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61000,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60999,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 4,[⟨31,4741,2,false,true,62195⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 31 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def groups108 : List Group :=
  [⟨.face 59,[⟨485,6016,2,true,true,357⟩]⟩]

theorem match108 : passed cols frame21 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 485 1) :=
  (batch columns_checked frame21_checked match108).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,7,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60712,![0,2,3,4,5,1]⟩,⟨60862,![0,2,3,4,5,1]⟩,⟨60964,![0,2,3,4,5,1]⟩,⟨61002,![0,2,3,4,5,1]⟩,⟨61040,![0,2,3,4,5,1]⟩,⟨61060,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61073,![0,1,3,4,5,2]⟩,⟨61075,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60711,![0,2,3,4,5,1]⟩,⟨60861,![0,2,3,4,5,1]⟩,⟨60963,![0,2,3,4,5,1]⟩,⟨61001,![0,2,3,4,5,1]⟩,⟨61039,![0,2,3,4,5,1]⟩,⟨61059,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61074,![0,1,3,4,5,2]⟩,⟨61076,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 2,[⟨32,4746,2,true,true,60862⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 32 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨62153,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62373,![0,1,2,3,4,5]⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62375,![0,1,2,3,4,5]⟩,⟨61100,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 5,[⟨33,4749,4,true,true,62156⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 33 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def groups121 : List Group :=
  [⟨.face 5,[⟨519,6130,4,false,true,419⟩,⟨520,6131,6,false,false,61100⟩]⟩,
   ⟨.face 9,[⟨521,6134,4,false,true,443⟩]⟩,
   ⟨.face 13,[⟨522,6139,4,false,true,467⟩]⟩,
   ⟨.face 20,[⟨523,6144,4,true,true,29⟩]⟩,
   ⟨.face 35,[⟨524,6149,6,false,false,61100⟩]⟩,
   ⟨.face 48,[⟨525,6154,4,true,true,197⟩]⟩,
   ⟨.face 49,[⟨526,6157,4,true,true,203⟩,⟨527,6158,6,true,true,61099⟩]⟩,
   ⟨.face 52,[⟨528,6165,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨529,6170,4,true,true,227⟩]⟩,
   ⟨.face 56,[⟨530,6177,4,true,true,245⟩]⟩,
   ⟨.face 57,[⟨531,6182,4,true,true,251⟩]⟩,
   ⟨.face 60,[⟨532,6191,4,true,true,269⟩]⟩]

theorem match121 : passed cols frame23 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 519 14) :=
  (batch columns_checked frame23_checked match121).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,2,3,8,10],
   fun i b => (if b then ![⟨60509,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,4,5,3]⟩,⟨61138,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61155,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61162,![0,1,2,3,4,5]⟩,⟨61164,![0,1,2,3,4,5]⟩]
        else ![⟨60510,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62368,![0,1,2,4,5,3]⟩,⟨62381,![0,1,2,4,5,3]⟩,⟨61123,![0,1,2,4,5,3]⟩,⟨61137,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61156,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61161,![0,1,2,3,4,5]⟩,⟨61163,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 0,[⟨34,4752,0,true,true,60509⟩]⟩,
   ⟨.column 1,[⟨35,4757,6,true,true,61137⟩]⟩,
   ⟨.column 3,[⟨36,4764,6,false,false,61155⟩]⟩,
   ⟨.column 5,[⟨37,4769,6,false,false,61162⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 34 4) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def groups125 : List Group :=
  [⟨.face 20,[⟨548,6254,6,true,true,61163⟩]⟩,
   ⟨.face 54,[⟨549,6261,6,true,true,61163⟩]⟩,
   ⟨.face 57,[⟨550,6267,0,false,false,255389⟩]⟩]

theorem match125 : passed cols frame24 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 548 3) :=
  (batch columns_checked frame24_checked match125).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,2,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61123,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61259,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61264,![0,1,2,3,4,5]⟩,⟨61266,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61260,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61263,![0,1,2,3,4,5]⟩,⟨61265,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 3,[⟨38,4770,3,false,false,61124⟩,⟨39,4771,6,false,false,61259⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 38 2) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,8,9,10],
   fun i b => (if b then ![⟨60561,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61155,![0,1,3,4,5,2]⟩,⟨62404,![0,1,3,4,5,2]⟩,⟨62419,![0,1,3,4,5,2]⟩,⟨61259,![0,1,3,4,5,2]⟩,⟨61275,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61296,![0,1,2,3,4,5]⟩,⟨61298,![0,1,2,3,4,5]⟩]
        else ![⟨60562,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61156,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61260,![0,1,3,4,5,2]⟩,⟨61276,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61295,![0,1,2,3,4,5]⟩,⟨61297,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 0,[⟨40,4774,0,false,false,60562⟩]⟩,
   ⟨.column 3,[⟨41,4781,3,true,true,61155⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 40 2) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,8,10,11],
   fun i b => (if b then ![⟨60565,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61161,![0,1,3,4,5,2]⟩,⟨62406,![0,1,3,4,5,2]⟩,⟨62421,![0,1,3,4,5,2]⟩,⟨61263,![0,1,3,4,5,2]⟩,⟨61281,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61296,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61302,![0,1,2,3,4,5]⟩]
        else ![⟨60566,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61162,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61264,![0,1,3,4,5,2]⟩,⟨61282,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61295,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61301,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 5,[⟨42,4787,3,true,false,73646⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 42 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62362,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61320,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62435,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61319,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 4,[⟨43,4790,5,false,true,62152⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 43 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61330,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61343,![0,1,2,3,5,4]⟩,⟨62443,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61350,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62369,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62432,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61329,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61344,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61349,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 4,[⟨44,4795,0,true,true,62359⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 44 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def groups137 : List Group :=
  [⟨.face 53,[⟨592,6431,0,true,true,313⟩]⟩]

theorem match137 : passed cols frame29 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 592 1) :=
  (batch columns_checked frame29_checked match137).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,3,8,10,12],
   fun i b => (if b then ![⟨60621,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61164,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61347,![0,1,3,4,5,2]⟩,⟨61385,![0,1,3,4,5,2]⟩,⟨61417,![0,1,3,4,5,2]⟩,⟨61437,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61452,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61455,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60622,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61163,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61348,![0,1,3,4,5,2]⟩,⟨61386,![0,1,3,4,5,2]⟩,⟨61418,![0,1,3,4,5,2]⟩,⟨61438,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61451,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61456,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨45,4798,0,false,false,60622⟩,⟨46,4799,6,false,false,61417⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 45 2) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,4,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61524,![0,1,2,3,4,5]⟩]
        else ![⟨62228,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62404,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,1,3,4,5,2]⟩,⟨62472,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,4,5]⟩,⟨61523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 5,[⟨47,4804,5,false,false,62464⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 47 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def groups147 : List Group :=
  [⟨.face 28,[⟨624,6560,6,true,true,61523⟩]⟩,
   ⟨.face 57,[⟨625,6566,5,false,false,346421⟩]⟩]

theorem match147 : passed cols frame31 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 624 2) :=
  (batch columns_checked frame31_checked match147).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,4,9,11,12],
   fun i b => (if b then ![⟨60657,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61214,![0,2,3,4,5,1]⟩,⟨61356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61483,![0,1,3,4,5,2]⟩,⟨61503,![0,1,3,4,5,2]⟩,⟨61519,![0,1,3,4,5,2]⟩,⟨61525,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61530,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60658,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61213,![0,2,3,4,5,1]⟩,⟨61355,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61484,![0,1,3,4,5,2]⟩,⟨61504,![0,1,3,4,5,2]⟩,⟨61520,![0,1,3,4,5,2]⟩,⟨61526,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61529,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 2,[⟨48,4807,2,false,false,61213⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 48 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,8,10,11,12],
   fun i b => (if b then ![⟨60717,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61302,![0,2,3,4,5,1]⟩,⟨61456,![0,2,3,4,5,1]⟩,⟨61528,![0,2,3,4,5,1]⟩,⟨61570,![0,2,3,4,5,1]⟩,⟨61594,![0,2,3,4,5,1]⟩,⟨61604,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61607,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60718,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61301,![0,2,3,4,5,1]⟩,⟨61455,![0,2,3,4,5,1]⟩,⟨61527,![0,2,3,4,5,1]⟩,⟨61569,![0,2,3,4,5,1]⟩,⟨61593,![0,2,3,4,5,1]⟩,⟨61603,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61608,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 0,[⟨49,4810,0,true,true,60717⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 49 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![2,3,4,10,12],
   fun i b => (if b then ![⟨60729,![1,2,3,4,5,0]⟩,⟨61095,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61616,![0,1,2,4,5,3]⟩,⟨61626,![0,1,2,4,5,3]⟩,⟨61636,![0,1,2,4,5,3]⟩,⟨61642,![0,1,2,4,5,3]⟩,⟨61646,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61649,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60730,![1,2,3,4,5,0]⟩,⟨61096,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61615,![0,1,2,4,5,3]⟩,⟨61625,![0,1,2,4,5,3]⟩,⟨61635,![0,1,2,4,5,3]⟩,⟨61641,![0,1,2,4,5,3]⟩,⟨61645,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61650,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 0,[⟨50,4811,6,false,false,61626⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 50 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![2,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨61123,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61704,![0,1,2,3,4,5]⟩,⟨61706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61124,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61689,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61703,![0,1,2,3,4,5]⟩,⟨61705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 1,[⟨51,4812,1,true,true,61123⟩,⟨52,4813,6,true,true,61689⟩]⟩,
   ⟨.column 5,[⟨53,4816,6,true,true,61703⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 51 3) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![2,3,6,10,12],
   fun i b => (if b then ![⟨60751,![1,2,3,4,5,0]⟩,⟨61131,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61625,![0,1,3,4,5,2]⟩,⟨61657,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61698,![0,1,2,4,5,3]⟩,⟨61706,![0,1,2,4,5,3]⟩,⟨61710,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61713,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60752,![1,2,3,4,5,0]⟩,⟨61132,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61626,![0,1,3,4,5,2]⟩,⟨61658,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61697,![0,1,2,4,5,3]⟩,⟨61705,![0,1,2,4,5,3]⟩,⟨61709,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61714,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 5,[⟨54,4823,5,true,true,61657⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 54 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover7, ``cover81, ``cover8, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover97, ``cover19, ``cover20, ``cover21, ``cover108, ``cover22, ``cover23, ``cover121, ``cover24, ``cover125, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover137, ``cover30, ``cover31, ``cover147, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame37 : Frame :=
  ⟨![2,3,6,11,12],
   fun i b => (if b then ![⟨60753,![1,2,3,4,5,0]⟩,⟨61133,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61627,![0,1,3,4,5,2]⟩,⟨61659,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61700,![0,1,2,4,5,3]⟩,⟨61708,![0,1,2,4,5,3]⟩,⟨61712,![0,1,2,4,5,3]⟩,⟨61714,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60754,![1,2,3,4,5,0]⟩,⟨61134,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61628,![0,1,3,4,5,2]⟩,⟨61660,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61699,![0,1,2,4,5,3]⟩,⟨61707,![0,1,2,4,5,3]⟩,⟨61711,![0,1,2,4,5,3]⟩,⟨61713,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 1,[⟨55,4828,1,true,true,61133⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 55 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![2,3,8,10,11],
   fun i b => (if b then ![⟨60769,![1,2,3,4,5,0]⟩,⟨61161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61703,![0,1,3,4,5,2]⟩,⟨61721,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61736,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61742,![0,1,2,3,4,5]⟩]
        else ![⟨60770,![1,2,3,4,5,0]⟩,⟨61162,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62509,![0,1,3,4,5,2]⟩,⟨62521,![0,1,3,4,5,2]⟩,⟨61704,![0,1,3,4,5,2]⟩,⟨61722,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61735,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61741,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 0,[⟨56,4831,0,true,true,60769⟩]⟩,
   ⟨.column 1,[⟨57,4836,6,true,true,61722⟩]⟩,
   ⟨.column 3,[⟨58,4843,6,false,false,61736⟩]⟩,
   ⟨.column 5,[⟨59,4849,1,false,false,82593⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 56 4) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def groups166 : List Group :=
  [⟨.face 54,[⟨671,6719,1,true,true,406807⟩]⟩]

theorem match166 : passed cols frame38 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 671 1) :=
  (batch columns_checked frame38_checked match166).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![2,3,10,11,12],
   fun i b => (if b then ![⟨60779,![1,2,3,4,5,0]⟩,⟨61173,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61649,![0,1,3,4,5,2]⟩,⟨61687,![0,1,3,4,5,2]⟩,⟨61713,![0,1,3,4,5,2]⟩,⟨61733,![0,1,3,4,5,2]⟩,⟨61741,![0,1,3,4,5,2]⟩,⟨61743,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60780,![1,2,3,4,5,0]⟩,⟨61174,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61650,![0,1,3,4,5,2]⟩,⟨61688,![0,1,3,4,5,2]⟩,⟨61714,![0,1,3,4,5,2]⟩,⟨61734,![0,1,3,4,5,2]⟩,⟨61742,![0,1,3,4,5,2]⟩,⟨61744,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 0,[⟨60,4852,0,true,true,60779⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 60 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![2,4,5,11,12],
   fun i b => (if b then ![⟨60785,![1,2,3,4,5,0]⟩,⟨61183,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61618,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61750,![0,1,2,4,5,3]⟩,⟨61756,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61760,![0,1,2,4,5,3]⟩,⟨61762,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60786,![1,2,3,4,5,0]⟩,⟨61184,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61617,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61749,![0,1,2,4,5,3]⟩,⟨61755,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61759,![0,1,2,4,5,3]⟩,⟨61761,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 0,[⟨61,4853,6,false,false,61750⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 61 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![2,4,10,11,12],
   fun i b => (if b then ![⟨60803,![1,2,3,4,5,0]⟩,⟨61215,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61650,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61761,![0,1,3,4,5,2]⟩,⟨61779,![0,1,3,4,5,2]⟩,⟨61791,![0,1,3,4,5,2]⟩,⟨61797,![0,1,3,4,5,2]⟩,⟨61799,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60804,![1,2,3,4,5,0]⟩,⟨61216,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61649,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61762,![0,1,3,4,5,2]⟩,⟨61780,![0,1,3,4,5,2]⟩,⟨61792,![0,1,3,4,5,2]⟩,⟨61798,![0,1,3,4,5,2]⟩,⟨61800,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 0,[⟨62,4854,6,true,true,61780⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 62 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![2,5,6,11,12],
   fun i b => (if b then ![⟨60809,![1,2,3,4,5,0]⟩,⟨61225,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61660,![0,2,3,4,5,1]⟩,⟨61750,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61808,![0,1,2,4,5,3]⟩,⟨61812,![0,1,2,4,5,3]⟩,⟨61816,![0,1,2,4,5,3]⟩,⟨61818,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60810,![1,2,3,4,5,0]⟩,⟨61226,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61659,![0,2,3,4,5,1]⟩,⟨61749,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61807,![0,1,2,4,5,3]⟩,⟨61811,![0,1,2,4,5,3]⟩,⟨61815,![0,1,2,4,5,3]⟩,⟨61817,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 4,[⟨63,4857,6,false,false,61818⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 63 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61841,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61846,![0,1,2,3,4,5]⟩,⟨61848,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61689,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61842,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61845,![0,1,2,3,4,5]⟩,⟨61847,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 5,[⟨64,4860,6,false,false,61846⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 64 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![2,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨61259,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61841,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61858,![0,1,2,3,4,5]⟩,⟨61860,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61260,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61842,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61857,![0,1,2,3,4,5]⟩,⟨61859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 5,[⟨65,4864,1,false,false,85089⟩,⟨66,4865,6,false,false,61858⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 65 2) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![2,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61263,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61704,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61845,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61858,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61864,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61264,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61703,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61846,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61857,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61863,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 3,[⟨67,4866,3,false,false,61703⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 67 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![2,6,10,11,12],
   fun i b => (if b then ![⟨60845,![1,2,3,4,5,0]⟩,⟨61273,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61714,![0,2,3,4,5,1]⟩,⟨61780,![0,2,3,4,5,1]⟩,⟨61818,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61855,![0,1,3,4,5,2]⟩,⟨61863,![0,1,3,4,5,2]⟩,⟨61865,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60846,![1,2,3,4,5,0]⟩,⟨61274,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61713,![0,2,3,4,5,1]⟩,⟨61779,![0,2,3,4,5,1]⟩,⟨61817,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61856,![0,1,3,4,5,2]⟩,⟨61864,![0,1,3,4,5,2]⟩,⟨61866,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 1,[⟨68,4871,1,true,true,61273⟩]⟩,
   ⟨.column 3,[⟨69,4878,3,false,false,61713⟩,⟨70,4879,6,false,false,61865⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 68 3) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![2,7,10,11,12],
   fun i b => (if b then ![⟨60861,![1,2,3,4,5,0]⟩,⟨61293,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61734,![0,2,3,4,5,1]⟩,⟨61792,![0,2,3,4,5,1]⟩,⟨61832,![0,2,3,4,5,1]⟩,⟨61856,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61873,![0,1,3,4,5,2]⟩,⟨61875,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60862,![1,2,3,4,5,0]⟩,⟨61294,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61733,![0,2,3,4,5,1]⟩,⟨61791,![0,2,3,4,5,1]⟩,⟨61831,![0,2,3,4,5,1]⟩,⟨61855,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61874,![0,1,3,4,5,2]⟩,⟨61876,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.column 0,[⟨71,4882,0,false,false,60862⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 71 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![3,4,8,11,12],
   fun i b => (if b then ![⟨60893,![1,2,3,4,5,0]⟩,⟨61349,![1,2,3,4,5,0]⟩,⟨61643,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61899,![0,1,3,4,5,2]⟩,⟨61919,![0,1,3,4,5,2]⟩,⟨61933,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61946,![0,1,2,4,5,3]⟩,⟨61948,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60894,![1,2,3,4,5,0]⟩,⟨61350,![1,2,3,4,5,0]⟩,⟨61644,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61900,![0,1,3,4,5,2]⟩,⟨61920,![0,1,3,4,5,2]⟩,⟨61934,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61945,![0,1,2,4,5,3]⟩,⟨61947,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.column 1,[⟨72,4887,1,false,false,61350⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 72 1) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,3,4,5]⟩,⟨62155,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62156,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 2,[⟨88,4941,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨89,4944,4,false,true,413⟩,⟨90,4945,6,false,false,60504⟩]⟩,
   ⟨.face 6,[⟨91,4948,4,false,true,425⟩]⟩,
   ⟨.face 34,[⟨92,4953,4,true,true,209⟩,⟨93,4954,6,false,false,60504⟩]⟩,
   ⟨.face 48,[⟨94,4957,4,true,true,197⟩,⟨95,4958,6,true,true,60503⟩]⟩,
   ⟨.face 50,[⟨96,4962,6,false,false,60504⟩]⟩,
   ⟨.face 52,[⟨97,4967,4,true,true,221⟩,⟨98,4968,6,true,true,60503⟩]⟩,
   ⟨.face 56,[⟨99,4973,4,true,true,245⟩,⟨100,4974,6,true,true,60503⟩]⟩,
   ⟨.face 60,[⟨101,4981,4,true,true,269⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 88 14) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,3,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,4,5]⟩,⟨62163,![0,1,2,3,4,5]⟩,⟨62164,![0,1,2,3,4,5]⟩,⟨62165,![0,1,2,3,4,5]⟩,⟨60507,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 52,[⟨102,4988,6,false,false,60508⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 102 1) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,3,5,4]⟩,⟨62164,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨62168,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 18,[⟨103,4991,5,true,false,498⟩,⟨104,4992,6,true,true,60517⟩]⟩,
   ⟨.face 24,[⟨105,4995,6,true,true,60517⟩]⟩,
   ⟨.face 40,[⟨106,5000,5,false,false,54⟩]⟩,
   ⟨.face 49,[⟨107,5003,6,true,true,60517⟩]⟩,
   ⟨.face 52,[⟨108,5005,2,true,true,99219⟩]⟩,
   ⟨.face 56,[⟨109,5008,5,false,false,150⟩,⟨110,5009,6,false,false,60518⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 103 8) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62165,![0,1,2,3,5,4]⟩,⟨62167,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,3,5,4]⟩,⟨62161,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 20,[⟨111,5014,4,true,true,29⟩]⟩,
   ⟨.face 33,[⟨112,5017,6,false,false,60520⟩]⟩,
   ⟨.face 36,[⟨113,5020,4,false,true,605⟩]⟩,
   ⟨.face 50,[⟨114,5023,6,false,false,60520⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 111 4) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,3,4,5]⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 1,[⟨115,5024,3,false,false,10⟩]⟩,
   ⟨.face 2,[⟨116,5025,3,false,false,16⟩]⟩,
   ⟨.face 3,[⟨117,5026,3,false,false,22⟩]⟩,
   ⟨.face 4,[⟨118,5027,3,false,false,28⟩]⟩,
   ⟨.face 5,[⟨119,5028,3,false,false,34⟩]⟩,
   ⟨.face 6,[⟨120,5029,3,false,false,40⟩]⟩,
   ⟨.face 7,[⟨121,5030,3,false,false,46⟩]⟩,
   ⟨.face 16,[⟨122,5031,3,false,false,100⟩]⟩,
   ⟨.face 17,[⟨123,5032,3,false,false,106⟩]⟩,
   ⟨.face 18,[⟨124,5033,3,false,false,112⟩]⟩,
   ⟨.face 19,[⟨125,5034,3,false,false,118⟩]⟩,
   ⟨.face 20,[⟨126,5035,3,false,false,124⟩,⟨127,5036,6,true,true,60521⟩]⟩,
   ⟨.face 21,[⟨128,5037,3,false,false,130⟩,⟨129,5038,6,true,true,60521⟩]⟩,
   ⟨.face 22,[⟨130,5039,3,false,false,136⟩]⟩,
   ⟨.face 23,[⟨131,5040,3,false,false,142⟩]⟩,
   ⟨.face 33,[⟨132,5043,3,false,false,202⟩]⟩,
   ⟨.face 35,[⟨133,5046,3,false,false,214⟩]⟩,
   ⟨.face 48,[⟨134,5049,3,false,false,292⟩]⟩,
   ⟨.face 49,[⟨135,5052,3,false,false,298⟩]⟩,
   ⟨.face 50,[⟨136,5055,3,false,false,304⟩]⟩,
   ⟨.face 51,[⟨137,5058,3,false,false,310⟩]⟩,
   ⟨.face 52,[⟨138,5061,3,false,false,316⟩]⟩,
   ⟨.face 54,[⟨139,5064,3,false,false,328⟩]⟩,
   ⟨.face 55,[⟨140,5067,3,false,false,334⟩]⟩,
   ⟨.face 57,[⟨141,5070,3,false,false,298⟩]⟩,
   ⟨.face 59,[⟨142,5073,3,false,false,310⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 115 28) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨62172,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62174,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 9,[⟨143,5074,5,true,true,60⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 143 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,2,3,5,4]⟩,⟨62173,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62175,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62169,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 1,[⟨144,5077,6,true,true,60531⟩]⟩,
   ⟨.face 33,[⟨145,5078,3,false,false,202⟩,⟨146,5079,6,true,true,60531⟩]⟩,
   ⟨.face 42,[⟨147,5082,6,true,true,60531⟩]⟩,
   ⟨.face 43,[⟨148,5085,6,true,true,60531⟩]⟩,
   ⟨.face 48,[⟨149,5090,3,false,false,292⟩,⟨150,5091,6,true,true,60531⟩]⟩,
   ⟨.face 49,[⟨151,5096,3,false,false,298⟩,⟨152,5097,6,true,true,60531⟩]⟩,
   ⟨.face 50,[⟨153,5102,6,true,true,60531⟩]⟩,
   ⟨.face 52,[⟨154,5107,6,true,true,60531⟩]⟩,
   ⟨.face 53,[⟨155,5112,6,true,true,60531⟩]⟩,
   ⟨.face 56,[⟨156,5115,6,true,true,60531⟩]⟩,
   ⟨.face 59,[⟨157,5120,6,true,true,60531⟩]⟩,
   ⟨.face 60,[⟨158,5125,6,true,true,60531⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 144 15) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60538,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62178,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62180,![0,1,2,3,4,5]⟩,⟨60537,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 9,[⟨159,5128,6,true,true,60537⟩]⟩,
   ⟨.face 10,[⟨160,5129,4,true,false,449⟩,⟨161,5130,6,true,true,60537⟩]⟩,
   ⟨.face 12,[⟨162,5133,4,true,false,461⟩]⟩,
   ⟨.face 42,[⟨163,5136,6,true,true,60537⟩]⟩,
   ⟨.face 56,[⟨164,5139,4,false,false,245⟩,⟨165,5140,6,false,false,60538⟩]⟩,
   ⟨.face 58,[⟨166,5143,6,true,true,60537⟩]⟩,
   ⟨.face 60,[⟨167,5148,4,false,false,269⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 159 9) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,4,5,3]⟩,⟨62169,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62179,![0,1,2,3,5,4]⟩,⟨62180,![0,1,2,3,5,4]⟩,⟨62181,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60542,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60541,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 52,[⟨168,5155,6,true,true,60541⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 168 1) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,2,4,5,3]⟩,⟨62191,![0,1,2,4,5,3]⟩,⟨60562,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60572,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60561,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60571,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 26,[⟨169,5158,6,true,true,60571⟩]⟩,
   ⟨.face 48,[⟨170,5161,5,true,false,486⟩]⟩,
   ⟨.face 57,[⟨171,5164,6,true,true,60571⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 169 3) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,4,5,3]⟩,⟨62194,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62180,![0,1,2,4,5,3]⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 24,[⟨172,5167,6,false,false,60574⟩]⟩,
   ⟨.face 42,[⟨173,5170,4,true,true,257⟩]⟩,
   ⟨.face 44,[⟨174,5173,4,false,true,653⟩,⟨175,5174,6,false,false,60574⟩]⟩,
   ⟨.face 57,[⟨176,5177,6,false,false,60574⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 172 5) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,2,4,5,3]⟩,⟨62193,![0,1,2,4,5,3]⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62175,![0,1,2,4,5,3]⟩,⟨62181,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 18,[⟨177,5182,6,true,true,60575⟩]⟩,
   ⟨.face 32,[⟨178,5185,3,false,false,196⟩]⟩,
   ⟨.face 49,[⟨179,5188,6,true,true,60575⟩]⟩,
   ⟨.face 57,[⟨180,5191,6,true,true,60575⟩]⟩,
   ⟨.face 58,[⟨181,5194,6,true,true,60575⟩]⟩,
   ⟨.face 60,[⟨182,5196,2,true,true,113507⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 177 6) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover37, ``cover38, ``cover166, ``cover39, ``cover40, ``cover41, ``cover42, ``cover43, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame62 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 1,[⟨183,5197,2,true,true,9⟩]⟩,
   ⟨.face 2,[⟨184,5198,2,true,true,15⟩]⟩,
   ⟨.face 3,[⟨185,5199,2,true,true,21⟩]⟩,
   ⟨.face 8,[⟨186,5200,2,true,true,51⟩]⟩,
   ⟨.face 9,[⟨187,5201,2,true,true,57⟩]⟩,
   ⟨.face 10,[⟨188,5202,2,true,true,63⟩]⟩,
   ⟨.face 11,[⟨189,5203,2,true,true,69⟩]⟩,
   ⟨.face 18,[⟨190,5206,2,true,true,111⟩]⟩,
   ⟨.face 24,[⟨191,5209,2,true,true,147⟩]⟩,
   ⟨.face 26,[⟨192,5212,2,true,true,159⟩]⟩,
   ⟨.face 32,[⟨193,5213,2,true,true,195⟩]⟩,
   ⟨.face 33,[⟨194,5214,2,true,true,201⟩]⟩,
   ⟨.face 34,[⟨195,5215,2,true,true,207⟩,⟨196,5216,6,false,false,60578⟩]⟩,
   ⟨.face 35,[⟨197,5217,2,true,true,213⟩]⟩,
   ⟨.face 40,[⟨198,5218,2,true,true,243⟩]⟩,
   ⟨.face 41,[⟨199,5219,2,true,true,249⟩,⟨200,5220,6,false,false,60578⟩]⟩,
   ⟨.face 42,[⟨201,5221,2,true,true,255⟩,⟨202,5222,6,false,false,60578⟩]⟩,
   ⟨.face 43,[⟨203,5223,2,true,true,261⟩]⟩,
   ⟨.face 48,[⟨204,5227,2,true,true,291⟩,⟨205,5228,4,true,false,113602⟩]⟩,
   ⟨.face 49,[⟨206,5231,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨207,5234,2,true,true,303⟩]⟩,
   ⟨.face 56,[⟨208,5237,2,true,true,339⟩]⟩,
   ⟨.face 59,[⟨209,5240,2,true,true,357⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 183 27) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62199,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62150,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 5,[⟨210,5241,5,false,false,36⟩,⟨211,5242,6,true,true,60581⟩]⟩,
   ⟨.face 6,[⟨212,5245,6,true,true,60581⟩]⟩,
   ⟨.face 7,[⟨213,5248,6,true,true,60581⟩]⟩,
   ⟨.face 21,[⟨214,5251,6,true,true,60581⟩]⟩,
   ⟨.face 52,[⟨215,5254,6,true,true,60581⟩]⟩,
   ⟨.face 53,[⟨216,5257,6,true,true,60581⟩]⟩,
   ⟨.face 60,[⟨217,5262,5,false,false,174⟩]⟩]

theorem match63 : passed cols frame63 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 210 8) :=
  (batch columns_checked frame63_checked match63).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,3,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,3,5,4]⟩,⟨62199,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 17,[⟨218,5266,5,true,true,115151⟩]⟩,
   ⟨.face 20,[⟨219,5271,6,false,false,60586⟩]⟩,
   ⟨.face 21,[⟨220,5276,6,false,false,60586⟩]⟩,
   ⟨.face 48,[⟨221,5284,5,true,true,115527⟩,⟨222,5285,6,false,false,60586⟩]⟩,
   ⟨.face 49,[⟨223,5289,5,true,true,115535⟩]⟩]

theorem match64 : passed cols frame64 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 218 6) :=
  (batch columns_checked frame64_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 59,[⟨224,5292,2,true,true,357⟩]⟩]

theorem match65 : passed cols frame65 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 224 1) :=
  (batch columns_checked frame65_checked match65).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62205,![0,1,2,3,4,5]⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 6,[⟨225,5293,6,false,false,60592⟩]⟩,
   ⟨.face 21,[⟨226,5296,6,false,false,60592⟩]⟩,
   ⟨.face 52,[⟨227,5299,4,true,true,221⟩]⟩,
   ⟨.face 60,[⟨228,5304,4,true,true,269⟩]⟩]

theorem match66 : passed cols frame66 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 225 4) :=
  (batch columns_checked frame66_checked match66).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60596,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62195,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62206,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62207,![0,1,2,3,4,5]⟩,⟨60595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 2,[⟨229,5307,6,true,true,60595⟩]⟩,
   ⟨.face 18,[⟨230,5308,2,false,false,111⟩,⟨231,5309,2,true,false,495⟩,⟨232,5310,6,true,true,60595⟩]⟩,
   ⟨.face 19,[⟨233,5313,2,false,false,117⟩]⟩,
   ⟨.face 48,[⟨234,5316,2,false,false,291⟩,⟨235,5317,6,false,false,60596⟩]⟩,
   ⟨.face 50,[⟨236,5320,2,false,false,303⟩]⟩,
   ⟨.face 52,[⟨237,5325,2,false,false,291⟩,⟨238,5326,2,true,false,675⟩,⟨239,5327,6,true,true,60595⟩]⟩,
   ⟨.face 54,[⟨240,5330,6,true,true,60595⟩]⟩,
   ⟨.face 56,[⟨241,5336,2,false,false,339⟩,⟨242,5337,5,false,false,117557⟩,⟨243,5338,6,false,false,60596⟩]⟩,
   ⟨.face 60,[⟨244,5343,2,false,false,339⟩]⟩]

theorem match67 : passed cols frame67 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 229 16) :=
  (batch columns_checked frame67_checked match67).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62199,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60622,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,4,5,3]⟩,⟨62216,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60621,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 0,[⟨245,5348,5,true,true,6⟩]⟩,
   ⟨.face 21,[⟨246,5353,5,true,true,132⟩,⟨247,5354,6,false,false,60622⟩]⟩,
   ⟨.face 22,[⟨248,5357,5,false,true,522⟩,⟨249,5358,6,false,false,60622⟩]⟩,
   ⟨.face 28,[⟨250,5361,5,false,true,558⟩,⟨251,5362,6,false,false,60622⟩]⟩,
   ⟨.face 30,[⟨252,5367,6,false,false,60622⟩]⟩,
   ⟨.face 36,[⟨253,5370,5,true,true,30⟩]⟩,
   ⟨.face 53,[⟨254,5373,6,false,false,60622⟩]⟩,
   ⟨.face 60,[⟨255,5376,5,true,true,174⟩]⟩]

theorem match68 : passed cols frame68 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 245 11) :=
  (batch columns_checked frame68_checked match68).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62167,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,4,5,3]⟩,⟨62212,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60617,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60624,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60618,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60623,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 48,[⟨256,5379,6,true,true,60623⟩]⟩,
   ⟨.face 53,[⟨257,5382,6,true,true,60623⟩]⟩]

theorem match69 : passed cols frame69 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 256 2) :=
  (batch columns_checked frame69_checked match69).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62201,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60626,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,2,4,5,3]⟩,⟨62214,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60625,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 16,[⟨258,5385,2,false,true,483⟩]⟩,
   ⟨.face 20,[⟨259,5390,2,true,true,99⟩,⟨260,5391,6,false,false,60632⟩]⟩,
   ⟨.face 22,[⟨261,5396,2,true,true,111⟩]⟩,
   ⟨.face 49,[⟨262,5401,0,false,false,127009⟩,⟨263,5402,2,false,true,681⟩,⟨264,5403,6,false,false,60632⟩]⟩,
   ⟨.face 50,[⟨265,5406,6,false,false,60632⟩]⟩,
   ⟨.face 53,[⟨266,5409,6,false,false,60632⟩]⟩,
   ⟨.face 54,[⟨267,5412,2,true,true,303⟩,⟨268,5413,6,true,true,60631⟩]⟩]

theorem match70 : passed cols frame70 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 258 11) :=
  (batch columns_checked frame70_checked match70).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62224,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 13,[⟨269,5414,5,false,false,84⟩,⟨270,5415,6,true,true,60649⟩]⟩,
   ⟨.face 14,[⟨271,5418,6,true,true,60649⟩]⟩,
   ⟨.face 15,[⟨272,5421,6,true,true,60649⟩]⟩,
   ⟨.face 60,[⟨273,5424,6,true,true,60649⟩]⟩,
   ⟨.face 61,[⟨274,5427,6,true,true,60649⟩]⟩]

theorem match71 : passed cols frame71 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 269 6) :=
  (batch columns_checked frame71_checked match71).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62221,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62229,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 37,[⟨275,5428,3,false,true,610⟩,⟨276,5429,3,true,true,226⟩,⟨277,5430,6,false,false,60654⟩]⟩,
   ⟨.face 46,[⟨278,5433,6,false,false,60654⟩]⟩,
   ⟨.face 47,[⟨279,5436,6,false,false,60654⟩]⟩,
   ⟨.face 53,[⟨280,5439,3,true,true,322⟩]⟩,
   ⟨.face 60,[⟨281,5444,3,true,true,316⟩,⟨282,5445,6,false,false,60654⟩]⟩,
   ⟨.face 61,[⟨283,5448,3,true,true,322⟩]⟩]

theorem match72 : passed cols frame72 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 275 9) :=
  (batch columns_checked frame72_checked match72).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62227,![0,1,2,4,5,3]⟩,⟨62229,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60660,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62223,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60659,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 32,[⟨284,5452,3,false,false,132421⟩]⟩,
   ⟨.face 33,[⟨285,5456,3,false,false,132429⟩]⟩,
   ⟨.face 48,[⟨286,5460,3,false,false,132581⟩]⟩,
   ⟨.face 49,[⟨287,5464,3,false,false,132589⟩]⟩,
   ⟨.face 52,[⟨288,5469,6,true,true,60659⟩]⟩,
   ⟨.face 53,[⟨289,5474,6,true,true,60659⟩]⟩,
   ⟨.face 60,[⟨290,5479,6,true,true,60659⟩]⟩]

theorem match73 : passed cols frame73 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 284 7) :=
  (batch columns_checked frame73_checked match73).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62235,![0,1,2,3,4,5]⟩,⟨60670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62178,![0,1,3,4,5,2]⟩,⟨62204,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 14,[⟨291,5480,6,false,false,60670⟩]⟩,
   ⟨.face 60,[⟨292,5483,4,true,true,269⟩]⟩]

theorem match74 : passed cols frame74 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 291 2) :=
  (batch columns_checked frame74_checked match74).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62222,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,3,4,5]⟩,⟨60676,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 26,[⟨293,5484,6,false,false,60676⟩]⟩,
   ⟨.face 27,[⟨294,5487,2,true,true,165⟩]⟩,
   ⟨.face 56,[⟨295,5490,2,true,true,339⟩]⟩,
   ⟨.face 58,[⟨296,5493,6,false,false,60676⟩]⟩,
   ⟨.face 60,[⟨297,5496,2,true,true,339⟩]⟩]

theorem match75 : passed cols frame75 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 293 5) :=
  (batch columns_checked frame75_checked match75).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60561,![0,1,3,4,5,2]⟩,⟨62220,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,3,4,5,2]⟩,⟨62246,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60562,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62228,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 30,[⟨298,5499,6,true,true,60713⟩]⟩,
   ⟨.face 52,[⟨299,5502,6,true,true,60713⟩]⟩,
   ⟨.face 61,[⟨300,5505,6,true,true,60713⟩]⟩]

theorem match76 : passed cols frame76 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 298 3) :=
  (batch columns_checked frame76_checked match76).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60617,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60716,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨60618,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62235,![0,1,3,4,5,2]⟩,⟨62243,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60715,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 46,[⟨301,5508,4,true,true,281⟩]⟩,
   ⟨.face 61,[⟨302,5511,6,false,false,60716⟩]⟩]

theorem match77 : passed cols frame77 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 301 2) :=
  (batch columns_checked frame77_checked match77).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,3,4,5,2]⟩,⟨62248,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62229,![0,1,3,4,5,2]⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 44,[⟨303,5514,3,false,false,220⟩]⟩,
   ⟨.face 53,[⟨304,5517,3,false,false,322⟩]⟩,
   ⟨.face 61,[⟨305,5520,6,true,true,60717⟩]⟩,
   ⟨.face 62,[⟨306,5523,3,true,false,712⟩,⟨307,5524,6,true,true,60717⟩]⟩]

theorem match78 : passed cols frame78 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 303 5) :=
  (batch columns_checked frame78_checked match78).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60625,![0,1,3,4,5,2]⟩,⟨62230,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60720,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60626,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62237,![0,1,3,4,5,2]⟩,⟨62245,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60719,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 30,[⟨308,5529,2,true,true,159⟩]⟩,
   ⟨.face 57,[⟨309,5532,2,false,true,729⟩,⟨310,5533,6,false,false,60720⟩]⟩,
   ⟨.face 61,[⟨311,5536,6,false,false,60720⟩]⟩,
   ⟨.face 62,[⟨312,5539,2,true,true,351⟩]⟩]

theorem match79 : passed cols frame79 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 308 5) :=
  (batch columns_checked frame79_checked match79).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60732,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62254,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62256,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60731,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 20,[⟨358,5631,1,false,false,122⟩,⟨359,5632,6,false,false,60732⟩]⟩,
   ⟨.face 21,[⟨360,5639,1,false,false,128⟩]⟩,
   ⟨.face 33,[⟨361,5640,1,true,false,584⟩,⟨362,5641,6,true,true,60731⟩]⟩,
   ⟨.face 41,[⟨363,5644,1,false,false,248⟩]⟩,
   ⟨.face 48,[⟨364,5647,1,false,false,290⟩]⟩,
   ⟨.face 50,[⟨365,5652,1,false,false,290⟩,⟨366,5653,6,true,true,60731⟩]⟩,
   ⟨.face 51,[⟨367,5656,6,true,true,60731⟩]⟩,
   ⟨.face 52,[⟨368,5661,1,false,false,314⟩]⟩,
   ⟨.face 53,[⟨369,5666,1,false,false,320⟩]⟩,
   ⟨.face 54,[⟨370,5671,1,false,false,314⟩]⟩,
   ⟨.face 60,[⟨371,5678,1,false,false,362⟩]⟩]

theorem match82 : passed cols frame81 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 358 14) :=
  (batch columns_checked frame81_checked match82).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62261,![0,1,2,3,4,5]⟩,⟨60735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 0,[⟨372,5679,4,true,false,389⟩]⟩,
   ⟨.face 4,[⟨373,5682,4,true,false,413⟩]⟩,
   ⟨.face 8,[⟨374,5685,6,true,true,60735⟩]⟩,
   ⟨.face 52,[⟨375,5690,4,false,false,221⟩]⟩]

theorem match83 : passed cols frame82 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 372 4) :=
  (batch columns_checked frame82_checked match83).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62161,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,5,4]⟩,⟨62269,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62271,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60754,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60753,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 41,[⟨376,5695,6,true,true,60753⟩]⟩]

theorem match84 : passed cols frame83 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 376 1) :=
  (batch columns_checked frame83_checked match84).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover62, ``cover63, ``cover64, ``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover82, ``cover83, ``cover84] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumPacked1441_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1441

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame84 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62267,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60755,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60764,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62164,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60756,![0,1,2,3,5,4]⟩,⟨62274,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60763,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 16,[⟨377,5698,5,false,false,102⟩]⟩,
   ⟨.face 58,[⟨378,5701,5,false,false,162⟩]⟩]

theorem match85 : passed cols frame84 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 377 2) :=
  (batch columns_checked frame84_checked match85).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,3,5,4]⟩,⟨60759,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62165,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,4,5,3]⟩,⟨62268,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60760,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 18,[⟨379,5704,6,false,false,60766⟩]⟩,
   ⟨.face 32,[⟨380,5707,6,false,false,60766⟩]⟩,
   ⟨.face 35,[⟨381,5712,0,false,false,159629⟩,⟨382,5713,6,false,false,60766⟩]⟩,
   ⟨.face 38,[⟨383,5716,4,false,true,617⟩,⟨384,5717,6,false,false,60766⟩]⟩,
   ⟨.face 48,[⟨385,5722,4,false,true,581⟩,⟨386,5723,4,true,true,197⟩]⟩,
   ⟨.face 51,[⟨387,5726,6,false,false,60766⟩]⟩,
   ⟨.face 52,[⟨388,5731,4,true,true,221⟩]⟩,
   ⟨.face 54,[⟨389,5734,4,true,true,233⟩,⟨390,5735,6,true,true,60765⟩]⟩]

theorem match86 : passed cols frame85 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 379 12) :=
  (batch columns_checked frame85_checked match86).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,2,4,5,3]⟩,⟨62264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,4,5,3]⟩,⟨62276,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60780,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60769,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60779,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 18,[⟨391,5738,1,false,false,98⟩]⟩,
   ⟨.face 34,[⟨392,5743,1,false,false,194⟩,⟨393,5744,6,true,true,60779⟩]⟩,
   ⟨.face 49,[⟨394,5747,1,false,false,296⟩]⟩,
   ⟨.face 51,[⟨395,5752,1,false,false,296⟩,⟨396,5753,6,true,true,60779⟩]⟩,
   ⟨.face 54,[⟨397,5756,1,false,false,314⟩]⟩,
   ⟨.face 56,[⟨398,5759,6,true,true,60779⟩]⟩]

theorem match87 : passed cols frame86 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 391 8) :=
  (batch columns_checked frame86_checked match87).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62169,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62277,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62278,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60786,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60785,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 48,[⟨399,5764,6,false,false,60786⟩]⟩,
   ⟨.face 49,[⟨400,5769,6,false,false,60786⟩]⟩,
   ⟨.face 63,[⟨401,5775,3,true,true,164223⟩,⟨402,5776,6,true,true,60785⟩]⟩]

theorem match88 : passed cols frame87 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 399 4) :=
  (batch columns_checked frame87_checked match88).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62170,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60790,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62279,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62281,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60789,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 11,[⟨403,5777,6,false,false,60790⟩]⟩,
   ⟨.face 26,[⟨404,5780,6,false,false,60790⟩]⟩,
   ⟨.face 27,[⟨405,5783,6,false,false,60790⟩]⟩]

theorem match89 : passed cols frame88 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 403 3) :=
  (batch columns_checked frame88_checked match89).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62280,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62282,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60794,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62171,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62277,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60793,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 33,[⟨406,5786,6,true,true,60793⟩]⟩,
   ⟨.face 35,[⟨407,5787,3,false,false,214⟩,⟨408,5788,6,true,true,60793⟩]⟩,
   ⟨.face 40,[⟨409,5791,3,false,false,196⟩]⟩,
   ⟨.face 41,[⟨410,5794,3,false,false,202⟩]⟩,
   ⟨.face 50,[⟨411,5800,3,false,false,304⟩,⟨412,5801,6,true,true,60793⟩]⟩,
   ⟨.face 51,[⟨413,5804,3,false,false,310⟩]⟩,
   ⟨.face 58,[⟨414,5809,3,false,false,304⟩,⟨415,5810,6,true,true,60793⟩]⟩,
   ⟨.face 59,[⟨416,5813,6,true,true,60793⟩]⟩,
   ⟨.face 62,[⟨417,5818,6,true,true,60793⟩]⟩]

theorem match90 : passed cols frame89 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 406 12) :=
  (batch columns_checked frame89_checked match90).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62283,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62284,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 32,[⟨418,5821,6,false,false,60802⟩]⟩,
   ⟨.face 33,[⟨419,5824,6,false,false,60802⟩]⟩,
   ⟨.face 41,[⟨420,5825,1,false,true,632⟩,⟨421,5826,6,false,false,60802⟩]⟩,
   ⟨.face 56,[⟨422,5829,1,false,true,722⟩,⟨423,5830,6,false,false,60802⟩]⟩,
   ⟨.face 57,[⟨424,5833,6,false,false,60802⟩]⟩,
   ⟨.face 58,[⟨425,5836,6,false,false,60802⟩]⟩,
   ⟨.face 63,[⟨426,5841,1,true,true,368⟩]⟩]

theorem match91 : passed cols frame90 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 418 9) :=
  (batch columns_checked frame90_checked match91).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,2,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62190,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨62280,![0,1,3,4,5,2]⟩,⟨62289,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,2,3,5,4]⟩,⟨60851,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60856,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60852,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60855,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 34,[⟨427,5846,6,false,false,60856⟩]⟩,
   ⟨.face 60,[⟨428,5852,4,true,true,180827⟩]⟩]

theorem match92 : passed cols frame91 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 427 2) :=
  (batch columns_checked frame91_checked match92).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62191,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60848,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60858,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60847,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60857,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 10,[⟨429,5855,5,true,true,66⟩]⟩,
   ⟨.face 59,[⟨430,5858,6,false,false,60858⟩]⟩]

theorem match93 : passed cols frame92 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 429 2) :=
  (batch columns_checked frame92_checked match93).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62192,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60759,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨62297,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60860,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60760,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 40,[⟨431,5861,6,true,true,60859⟩]⟩,
   ⟨.face 46,[⟨432,5864,4,true,false,665⟩,⟨433,5865,6,true,true,60859⟩]⟩,
   ⟨.face 59,[⟨434,5868,6,false,false,60860⟩]⟩]

theorem match94 : passed cols frame93 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 431 4) :=
  (batch columns_checked frame93_checked match94).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62193,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62282,![0,1,3,4,5,2]⟩,⟨62291,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60852,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60862,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60851,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60861,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 34,[⟨435,5871,6,false,false,60862⟩]⟩,
   ⟨.face 54,[⟨436,5874,3,true,true,328⟩]⟩,
   ⟨.face 59,[⟨437,5877,6,false,false,60862⟩]⟩,
   ⟨.face 60,[⟨438,5883,2,true,true,182759⟩,⟨439,5884,3,true,true,316⟩]⟩]

theorem match95 : passed cols frame94 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 435 5) :=
  (batch columns_checked frame94_checked match95).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,3,4,5,2]⟩,⟨62293,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60863,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60872,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62276,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨60864,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 48,[⟨440,5889,1,false,false,290⟩,⟨441,5890,6,true,true,60871⟩]⟩,
   ⟨.face 62,[⟨442,5892,2,false,true,185208⟩]⟩,
   ⟨.face 63,[⟨443,5898,1,false,false,368⟩,⟨444,5899,2,false,false,185213⟩]⟩]

theorem match96 : passed cols frame95 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 440 5) :=
  (batch columns_checked frame95_checked match96).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,3,4,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62307,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62308,![0,1,2,3,4,5]⟩,⟨60886,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62253,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 2,[⟨453,5927,6,true,true,60885⟩]⟩,
   ⟨.face 19,[⟨454,5931,2,false,false,187361⟩]⟩,
   ⟨.face 22,[⟨455,5935,2,false,false,187393⟩]⟩]

theorem match98 : passed cols frame96 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 453 3) :=
  (batch columns_checked frame96_checked match98).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60887,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 59,[⟨456,5938,2,true,true,357⟩]⟩]

theorem match99 : passed cols frame97 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 456 1) :=
  (batch columns_checked frame97_checked match99).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62254,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60894,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60893,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 37,[⟨457,5939,6,true,true,60893⟩]⟩,
   ⟨.face 52,[⟨458,5942,1,false,false,314⟩]⟩,
   ⟨.face 53,[⟨459,5945,1,false,false,320⟩,⟨460,5946,6,false,false,60894⟩]⟩,
   ⟨.face 54,[⟨461,5949,1,false,false,314⟩]⟩]

theorem match100 : passed cols frame98 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 457 5) :=
  (batch columns_checked frame98_checked match100).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60914,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62302,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62318,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62319,![0,1,2,3,4,5]⟩,⟨60913,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 16,[⟨462,5950,2,false,false,99⟩,⟨463,5951,2,true,false,483⟩]⟩,
   ⟨.face 21,[⟨464,5954,6,true,true,60913⟩]⟩,
   ⟨.face 24,[⟨465,5957,6,true,true,60913⟩]⟩,
   ⟨.face 26,[⟨466,5960,6,true,true,60913⟩]⟩,
   ⟨.face 48,[⟨467,5963,2,false,false,291⟩]⟩,
   ⟨.face 56,[⟨468,5968,2,false,false,339⟩,⟨469,5969,6,false,false,60914⟩]⟩]

theorem match101 : passed cols frame99 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 462 8) :=
  (batch columns_checked frame99_checked match101).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60756,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60954,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62216,![0,2,3,4,5,1]⟩,⟨60755,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62306,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60953,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 30,[⟨470,5972,6,true,true,60953⟩]⟩,
   ⟨.face 46,[⟨471,5977,5,false,false,90⟩]⟩]

theorem match102 : passed cols frame100 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 470 2) :=
  (batch columns_checked frame100_checked match102).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60949,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60956,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62217,![0,2,3,4,5,1]⟩,⟨62273,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,3,4,5,2]⟩,⟨62325,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60950,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60955,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 55,[⟨472,5980,6,false,false,60956⟩]⟩]

theorem match103 : passed cols frame101 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 472 1) :=
  (batch columns_checked frame101_checked match103).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62219,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,3,4,5,2]⟩,⟨62327,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60958,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60964,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62308,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60957,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60963,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 22,[⟨473,5983,6,true,true,60963⟩]⟩,
   ⟨.face 52,[⟨474,5986,6,true,true,60963⟩]⟩,
   ⟨.face 55,[⟨475,5989,6,true,true,60963⟩]⟩]

theorem match104 : passed cols frame102 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 473 3) :=
  (batch columns_checked frame102_checked match104).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62224,![0,2,3,4,5,1]⟩,⟨62279,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 15,[⟨476,5990,6,false,false,60992⟩]⟩,
   ⟨.face 47,[⟨477,5991,6,false,false,60992⟩]⟩,
   ⟨.face 62,[⟨478,5994,5,true,true,186⟩]⟩]

theorem match105 : passed cols frame103 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 476 3) :=
  (batch columns_checked frame103_checked match105).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62225,![0,2,3,4,5,1]⟩,⟨62280,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62333,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 7,[⟨479,5997,6,true,true,60995⟩]⟩,
   ⟨.face 39,[⟨480,5998,6,true,true,60995⟩]⟩,
   ⟨.face 45,[⟨481,6001,3,false,false,226⟩]⟩,
   ⟨.face 62,[⟨482,6004,3,false,false,328⟩]⟩]

theorem match106 : passed cols frame104 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 479 4) :=
  (batch columns_checked frame104_checked match106).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,4,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62226,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62334,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,2,3,4,5]⟩,⟨60998,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62281,![0,2,3,4,5,1]⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60997,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 43,[⟨483,6008,5,true,true,214423⟩]⟩,
   ⟨.face 62,[⟨484,6013,6,false,false,60998⟩]⟩]

theorem match107 : passed cols frame105 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 483 2) :=
  (batch columns_checked frame105_checked match107).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,4,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62227,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62335,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61002,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62282,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61001,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 35,[⟨486,6021,6,true,true,61001⟩]⟩,
   ⟨.face 50,[⟨487,6025,3,true,true,215423⟩]⟩,
   ⟨.face 59,[⟨488,6031,2,false,false,215505⟩,⟨489,6032,6,false,false,61002⟩]⟩]

theorem match109 : passed cols frame106 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 486 4) :=
  (batch columns_checked frame106_checked match109).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62283,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61006,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62309,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61005,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 37,[⟨490,6035,6,true,true,61005⟩]⟩,
   ⟨.face 45,[⟨491,6036,1,true,false,656⟩,⟨492,6037,6,true,true,61005⟩]⟩,
   ⟨.face 63,[⟨493,6040,1,false,false,368⟩]⟩]

theorem match110 : passed cols frame107 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 490 4) :=
  (batch columns_checked frame107_checked match110).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,4,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61010,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62230,![0,2,3,4,5,1]⟩,⟨62284,![0,2,3,4,5,1]⟩,⟨62311,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,3,4,5,2]⟩,⟨62341,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61009,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 56,[⟨494,6045,6,true,true,61009⟩]⟩,
   ⟨.face 63,[⟨495,6049,1,false,false,217721⟩]⟩]

theorem match111 : passed cols frame108 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 494 2) :=
  (batch columns_checked frame108_checked match111).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62344,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62334,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,3,4,5]⟩,⟨61035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 29,[⟨496,6052,6,true,true,61035⟩]⟩,
   ⟨.face 56,[⟨497,6055,2,false,false,339⟩]⟩]

theorem match112 : passed cols frame109 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 496 2) :=
  (batch columns_checked frame109_checked match112).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,5,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61040,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62291,![0,2,3,4,5,1]⟩,⟨62319,![0,2,3,4,5,1]⟩,⟨62335,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,4,5,3]⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61039,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 58,[⟨498,6060,6,false,false,61040⟩]⟩]

theorem match113 : passed cols frame110 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 498 1) :=
  (batch columns_checked frame110_checked match113).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60852,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62248,![0,2,3,4,5,1]⟩,⟨60851,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62339,![0,2,3,4,5,1]⟩,⟨62349,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 22,[⟨499,6063,6,true,true,61073⟩]⟩,
   ⟨.face 38,[⟨500,6066,6,true,true,61073⟩]⟩,
   ⟨.face 60,[⟨501,6069,3,false,false,316⟩]⟩]

theorem match114 : passed cols frame111 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 499 3) :=
  (batch columns_checked frame111_checked match114).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame112 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60958,![0,2,3,4,5,1]⟩,⟨62340,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61076,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62249,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60957,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62350,![0,2,3,4,5,1]⟩,⟨62355,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61075,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 30,[⟨502,6072,2,true,true,159⟩]⟩,
   ⟨.face 60,[⟨503,6075,6,false,false,61076⟩]⟩]

theorem match115 : passed cols frame112 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 502 2) :=
  (batch columns_checked frame112_checked match115).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60864,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62341,![0,2,3,4,5,1]⟩,⟨62351,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61078,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60863,![0,2,3,4,5,1]⟩,⟨62332,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61077,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 52,[⟨504,6078,1,true,false,698⟩,⟨505,6079,6,true,true,61077⟩]⟩,
   ⟨.face 63,[⟨506,6082,1,false,false,368⟩]⟩]

theorem match116 : passed cols frame113 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 504 3) :=
  (batch columns_checked frame113_checked match116).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62358,![0,1,2,3,4,5]⟩,⟨62359,![0,1,2,3,4,5]⟩,⟨62360,![0,1,2,3,4,5]⟩,⟨61080,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62357,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61079,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 4,[⟨507,6083,6,false,false,61080⟩]⟩,
   ⟨.face 20,[⟨508,6086,6,false,false,61080⟩]⟩,
   ⟨.face 53,[⟨509,6091,0,true,true,313⟩]⟩,
   ⟨.face 57,[⟨510,6098,0,true,true,337⟩]⟩]

theorem match117 : passed cols frame114 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 507 4) :=
  (batch columns_checked frame114_checked match117).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62361,![0,1,2,3,4,5]⟩,⟨62362,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62364,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61082,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 0,[⟨511,6099,5,false,false,6⟩,⟨512,6100,6,true,true,61081⟩]⟩,
   ⟨.face 3,[⟨513,6103,6,true,true,61081⟩]⟩,
   ⟨.face 16,[⟨514,6106,6,true,true,61081⟩]⟩,
   ⟨.face 27,[⟨515,6113,6,true,true,61081⟩]⟩]

theorem match118 : passed cols frame115 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 511 5) :=
  (batch columns_checked frame115_checked match118).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,3,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,3,5,4]⟩,⟨62368,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61096,![0,1,2,3,4,5]⟩]
        else ![⟨62152,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,2,3,5,4]⟩,⟨62364,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62370,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62371,![0,1,2,3,4,5]⟩,⟨61095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 20,[⟨516,6120,6,true,true,61095⟩]⟩,
   ⟨.face 48,[⟨517,6124,0,false,false,240673⟩]⟩]

theorem match119 : passed cols frame116 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 516 2) :=
  (batch columns_checked frame116_checked match119).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61085,![0,1,2,3,5,4]⟩,⟨62369,![0,1,2,3,5,4]⟩,⟨61091,![0,1,2,3,5,4]⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62360,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61086,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61092,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 1,[⟨518,6127,6,false,false,61098⟩]⟩]

theorem match120 : passed cols frame117 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 518 1) :=
  (batch columns_checked frame117_checked match120).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,2,3,5,4]⟩,⟨62381,![0,1,2,3,5,4]⟩,⟨61105,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61112,![0,1,2,3,4,5]⟩,⟨61114,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61111,![0,1,2,3,4,5]⟩,⟨61113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 21,[⟨533,6194,6,true,true,61113⟩]⟩]

theorem match122 : passed cols frame118 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 533 1) :=
  (batch columns_checked frame118_checked match122).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61123,![0,1,2,3,5,4]⟩,⟨62387,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61132,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,3,5,4]⟩,⟨61124,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 16,[⟨534,6197,6,false,false,61132⟩]⟩,
   ⟨.face 19,[⟨535,6200,6,false,false,61132⟩]⟩,
   ⟨.face 25,[⟨536,6203,6,false,false,61132⟩]⟩,
   ⟨.face 27,[⟨537,6208,6,false,false,61132⟩]⟩,
   ⟨.face 32,[⟨538,6213,5,true,true,6⟩]⟩,
   ⟨.face 40,[⟨539,6220,5,true,true,54⟩]⟩,
   ⟨.face 41,[⟨540,6225,5,true,true,60⟩]⟩,
   ⟨.face 48,[⟨541,6228,5,true,true,102⟩]⟩,
   ⟨.face 53,[⟨542,6230,2,false,false,249369⟩]⟩,
   ⟨.face 56,[⟨543,6235,5,true,true,150⟩]⟩,
   ⟨.face 57,[⟨544,6238,5,true,true,156⟩]⟩]

theorem match123 : passed cols frame119 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 534 11) :=
  (batch columns_checked frame119_checked match123).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61119,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61127,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61134,![0,1,2,3,4,5]⟩]
        else ![⟨62161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,2,3,5,4]⟩,⟨62386,![0,1,2,3,5,4]⟩,⟨61128,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61133,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 17,[⟨545,6241,4,true,false,395⟩]⟩,
   ⟨.face 37,[⟨546,6244,4,true,false,611⟩]⟩,
   ⟨.face 52,[⟨547,6249,4,false,false,221⟩]⟩]

theorem match124 : passed cols frame120 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 545 3) :=
  (batch columns_checked frame120_checked match124).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61112,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨61150,![0,1,2,4,5,3]⟩,⟨61162,![0,1,2,4,5,3]⟩,⟨61168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61174,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,4,5,3]⟩,⟨61111,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61149,![0,1,2,4,5,3]⟩,⟨61161,![0,1,2,4,5,3]⟩,⟨61167,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61173,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 33,[⟨551,6270,6,false,false,61174⟩]⟩,
   ⟨.face 53,[⟨552,6273,6,false,false,61174⟩]⟩]

theorem match126 : passed cols frame121 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 551 2) :=
  (batch columns_checked frame121_checked match126).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62391,![0,1,2,3,4,5]⟩,⟨62392,![0,1,2,3,4,5]⟩,⟨61180,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62358,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62389,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61179,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 28,[⟨553,6276,6,true,true,61179⟩]⟩,
   ⟨.face 57,[⟨554,6281,0,true,true,337⟩]⟩]

theorem match127 : passed cols frame122 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 553 2) :=
  (batch columns_checked frame122_checked match127).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62388,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61194,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,5,4]⟩,⟨62397,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62399,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61193,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 0,[⟨555,6284,6,false,false,61194⟩]⟩,
   ⟨.face 2,[⟨556,6289,6,false,false,61194⟩]⟩,
   ⟨.face 3,[⟨557,6294,6,false,false,61194⟩]⟩,
   ⟨.face 16,[⟨558,6299,6,false,false,61194⟩]⟩,
   ⟨.face 32,[⟨559,6300,3,true,true,196⟩,⟨560,6301,6,false,false,61194⟩]⟩,
   ⟨.face 42,[⟨561,6304,6,false,false,61194⟩]⟩,
   ⟨.face 43,[⟨562,6307,6,false,false,61194⟩]⟩,
   ⟨.face 48,[⟨563,6310,6,false,false,61194⟩]⟩,
   ⟨.face 49,[⟨564,6313,6,false,false,61194⟩]⟩,
   ⟨.face 52,[⟨565,6318,6,false,false,61194⟩]⟩]

theorem match128 : passed cols frame123 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 555 11) :=
  (batch columns_checked frame123_checked match128).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61091,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62392,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61198,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61214,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61092,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61197,![0,1,2,4,5,3]⟩,⟨62405,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62407,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61213,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 56,[⟨566,6321,0,true,false,721⟩]⟩,
   ⟨.face 57,[⟨567,6326,0,false,false,337⟩,⟨568,6327,6,true,true,61213⟩]⟩]

theorem match129 : passed cols frame124 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 566 3) :=
  (batch columns_checked frame124_checked match129).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,2,5,6,9],
   fun i b => (if b then ![⟨62176,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62412,![0,1,2,3,4,5]⟩,⟨61222,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62408,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61221,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 56,[⟨569,6332,4,true,true,245⟩]⟩,
   ⟨.face 60,[⟨570,6339,4,true,true,269⟩]⟩]

theorem match130 : passed cols frame125 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 569 2) :=
  (batch columns_checked frame125_checked match130).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,4,5,3]⟩,⟨61260,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61270,![0,1,2,3,4,5]⟩]
        else ![⟨62186,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61259,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61269,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 27,[⟨571,6342,6,true,true,61269⟩]⟩,
   ⟨.face 56,[⟨572,6345,5,false,false,150⟩]⟩]

theorem match131 : passed cols frame126 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 571 2) :=
  (batch columns_checked frame126_checked match131).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨62187,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61252,![0,1,2,4,5,3]⟩,⟨62426,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61272,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62412,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61251,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61271,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 25,[⟨573,6348,6,false,false,61272⟩]⟩,
   ⟨.face 40,[⟨574,6351,6,false,false,61272⟩]⟩,
   ⟨.face 45,[⟨575,6354,4,false,true,659⟩,⟨576,6355,6,false,false,61272⟩]⟩,
   ⟨.face 60,[⟨577,6360,4,true,true,269⟩]⟩]

theorem match132 : passed cols frame127 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 573 5) :=
  (batch columns_checked frame127_checked match132).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,2,4,5,3]⟩,⟨61264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61274,![0,1,2,3,4,5]⟩]
        else ![⟨62188,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62399,![0,1,3,4,5,2]⟩,⟨62413,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61263,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61273,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 19,[⟨578,6365,6,true,true,61273⟩]⟩,
   ⟨.face 33,[⟨579,6368,6,true,true,61273⟩]⟩,
   ⟨.face 48,[⟨580,6371,3,false,false,292⟩]⟩,
   ⟨.face 51,[⟨581,6374,3,false,false,310⟩]⟩]

theorem match133 : passed cols frame128 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 578 4) :=
  (batch columns_checked frame128_checked match133).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61167,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61241,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨61287,![0,1,3,4,5,2]⟩,⟨61295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61304,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61168,![0,1,3,4,5,2]⟩,⟨62407,![0,1,3,4,5,2]⟩,⟨61242,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61288,![0,1,3,4,5,2]⟩,⟨61296,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61303,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 41,[⟨582,6377,6,false,false,61304⟩]⟩]

theorem match134 : passed cols frame129 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 582 1) :=
  (batch columns_checked frame129_checked match134).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61310,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,1,2,3,4,5]⟩,⟨62431,![0,1,2,3,4,5]⟩,⟨62432,![0,1,2,3,4,5]⟩,⟨61309,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 39,[⟨583,6382,6,true,true,61309⟩]⟩,
   ⟨.face 53,[⟨584,6387,0,false,false,313⟩]⟩]

theorem match135 : passed cols frame130 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 583 2) :=
  (batch columns_checked frame130_checked match135).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,3,4,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61348,![0,1,2,3,4,5]⟩]
        else ![⟨62199,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62368,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,2,4,5,3]⟩,⟨62438,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62443,![0,1,2,3,4,5]⟩,⟨61347,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 20,[⟨585,6392,6,true,true,61347⟩]⟩,
   ⟨.face 48,[⟨586,6399,6,false,false,61348⟩]⟩,
   ⟨.face 49,[⟨587,6407,0,false,false,303021⟩,⟨588,6408,6,false,false,61348⟩]⟩,
   ⟨.face 56,[⟨589,6417,6,false,false,61348⟩]⟩,
   ⟨.face 57,[⟨590,6427,5,false,false,303133⟩,⟨591,6428,6,false,false,61348⟩]⟩]

theorem match136 : passed cols frame131 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 585 7) :=
  (batch columns_checked frame131_checked match136).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62373,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61362,![0,1,2,3,4,5]⟩]
        else ![⟨62202,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62447,![0,1,2,3,4,5]⟩,⟨61361,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 52,[⟨593,6436,4,false,false,221⟩]⟩,
   ⟨.face 60,[⟨594,6443,4,false,false,269⟩]⟩]

theorem match138 : passed cols frame132 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 593 2) :=
  (batch columns_checked frame132_checked match138).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨62203,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62448,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62449,![0,1,2,3,4,5]⟩,⟨61366,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61365,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 18,[⟨595,6448,6,false,false,61366⟩]⟩,
   ⟨.face 48,[⟨596,6453,2,true,true,291⟩]⟩,
   ⟨.face 49,[⟨597,6456,2,true,true,297⟩]⟩,
   ⟨.face 52,[⟨598,6461,2,true,true,291⟩]⟩,
   ⟨.face 53,[⟨599,6466,2,true,true,297⟩,⟨600,6467,6,false,false,61366⟩]⟩,
   ⟨.face 55,[⟨601,6472,6,false,false,61366⟩]⟩,
   ⟨.face 57,[⟨602,6477,2,true,true,345⟩,⟨603,6478,6,true,true,61365⟩]⟩,
   ⟨.face 60,[⟨604,6485,2,true,true,339⟩]⟩]

theorem match139 : passed cols frame133 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 595 10) :=
  (batch columns_checked frame133_checked match139).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62451,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61377,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61384,![0,1,2,3,4,5]⟩,⟨61386,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62381,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61378,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61383,![0,1,2,3,4,5]⟩,⟨61385,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 0,[⟨605,6490,6,true,true,61385⟩]⟩,
   ⟨.face 16,[⟨606,6493,0,false,false,97⟩]⟩,
   ⟨.face 22,[⟨607,6496,6,true,true,61385⟩]⟩]

theorem match140 : passed cols frame134 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 605 3) :=
  (batch columns_checked frame134_checked match140).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62211,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61124,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62438,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62456,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61418,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61123,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62455,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61417,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 17,[⟨608,6498,2,true,true,319051⟩]⟩,
   ⟨.face 20,[⟨609,6501,6,false,false,61418⟩]⟩,
   ⟨.face 22,[⟨610,6506,6,false,false,61418⟩]⟩,
   ⟨.face 29,[⟨611,6509,6,false,false,61418⟩]⟩,
   ⟨.face 45,[⟨612,6514,5,true,true,84⟩]⟩,
   ⟨.face 57,[⟨613,6519,5,true,true,156⟩]⟩,
   ⟨.face 60,[⟨614,6524,5,true,true,174⟩]⟩]

theorem match141 : passed cols frame135 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 608 7) :=
  (batch columns_checked frame135_checked match141).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62386,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61400,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61413,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61420,![0,1,2,3,4,5]⟩]
        else ![⟨62212,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61414,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61419,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 49,[⟨615,6527,6,true,true,61419⟩]⟩]

theorem match142 : passed cols frame136 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 615 1) :=
  (batch columns_checked frame136_checked match142).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62443,![0,1,3,4,5,2]⟩,⟨61383,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61435,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61450,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61456,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61161,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61384,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨61436,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61449,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61455,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 37,[⟨616,6530,6,true,true,61455⟩]⟩]

theorem match143 : passed cols frame137 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 616 1) :=
  (batch columns_checked frame137_checked match143).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,4,5,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,1,2,3,4,5]⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨61476,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62460,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61475,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 28,[⟨617,6533,6,false,false,61476⟩]⟩,
   ⟨.face 57,[⟨618,6538,0,true,true,337⟩]⟩]

theorem match144 : passed cols frame138 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 617 2) :=
  (batch columns_checked frame138_checked match144).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,4,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61484,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62467,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61483,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 0,[⟨619,6541,6,false,false,61484⟩]⟩]

theorem match145 : passed cols frame139 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 619 1) :=
  (batch columns_checked frame139_checked match145).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62397,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62457,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61500,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62473,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61499,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 46,[⟨620,6544,6,false,false,61500⟩]⟩,
   ⟨.face 47,[⟨621,6547,6,false,false,61500⟩]⟩,
   ⟨.face 57,[⟨622,6552,3,true,true,298⟩]⟩,
   ⟨.face 60,[⟨623,6555,6,false,false,61500⟩]⟩]

theorem match146 : passed cols frame140 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 620 4) :=
  (batch columns_checked frame140_checked match146).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61344,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61507,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62405,![0,2,3,4,5,1]⟩,⟨61343,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62465,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61508,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 61,[⟨626,6569,6,false,false,61526⟩]⟩]

theorem match148 : passed cols frame141 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 626 1) :=
  (batch columns_checked frame141_checked match148).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover115, ``cover116, ``cover117, ``cover118, ``cover119, ``cover120, ``cover122, ``cover123, ``cover124, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover148] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame142 : Frame :=
  ⟨![1,4,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62476,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61528,![0,1,2,3,4,5]⟩]
        else ![⟨62229,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62406,![0,2,3,4,5,1]⟩,⟨62443,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62466,![0,1,3,4,5,2]⟩,⟨62473,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 52,[⟨627,6574,6,true,true,61527⟩]⟩,
   ⟨.face 57,[⟨628,6582,0,false,false,347949⟩,⟨629,6583,6,false,false,61528⟩]⟩]

theorem match149 : passed cols frame142 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 627 3) :=
  (batch columns_checked frame142_checked match149).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨62231,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62482,![0,1,2,3,4,5]⟩,⟨61540,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62410,![0,2,3,4,5,1]⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61539,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 60,[⟨630,6588,4,true,true,269⟩]⟩]

theorem match150 : passed cols frame143 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 630 1) :=
  (batch columns_checked frame143_checked match150).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,2,3,4,5]⟩,⟨61542,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61541,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 18,[⟨631,6589,3,false,false,112⟩]⟩,
   ⟨.face 22,[⟨632,6590,3,false,false,136⟩]⟩,
   ⟨.face 23,[⟨633,6591,3,false,false,142⟩]⟩]

theorem match151 : passed cols frame144 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 631 3) :=
  (batch columns_checked frame144_checked match151).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨62233,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62458,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62484,![0,1,2,3,4,5]⟩,⟨61546,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62448,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62480,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61545,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 60,[⟨634,6596,2,true,true,339⟩]⟩]

theorem match152 : passed cols frame145 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 634 1) :=
  (batch columns_checked frame145_checked match152).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61378,![0,2,3,4,5,1]⟩,⟨62464,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62485,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61564,![0,1,2,3,4,5]⟩,⟨61566,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62419,![0,2,3,4,5,1]⟩,⟨61377,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61563,![0,1,2,3,4,5]⟩,⟨61565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 30,[⟨635,6599,6,true,true,61565⟩]⟩]

theorem match153 : passed cols frame146 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 635 1) :=
  (batch columns_checked frame146_checked match153).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62242,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61260,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62472,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61590,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61259,![0,2,3,4,5,1]⟩,⟨62456,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62489,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 28,[⟨636,6602,5,true,true,174⟩]⟩]

theorem match154 : passed cols frame147 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 636 1) :=
  (batch columns_checked frame147_checked match154).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨62244,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61264,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62473,![0,2,3,4,5,1]⟩,⟨62483,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61594,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61263,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62490,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61593,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 21,[⟨637,6605,6,false,false,61594⟩]⟩,
   ⟨.face 44,[⟨638,6610,6,false,false,61594⟩]⟩,
   ⟨.face 45,[⟨639,6613,3,true,true,226⟩]⟩,
   ⟨.face 52,[⟨640,6616,3,true,true,316⟩]⟩]

theorem match155 : passed cols frame148 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 637 4) :=
  (batch columns_checked frame148_checked match155).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![2,3,4,5,7],
   fun i b => (if b then ![⟨1,id⟩,⟨62357,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,1,2,3,4,5]⟩,⟨62493,![0,1,2,3,4,5]⟩,⟨62494,![0,1,2,3,4,5]⟩,⟨61612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 6,[⟨641,6617,6,false,false,61612⟩]⟩,
   ⟨.face 63,[⟨642,6624,0,true,true,373⟩]⟩]

theorem match156 : passed cols frame149 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 641 2) :=
  (batch columns_checked frame149_checked match156).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62499,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62361,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 2,[⟨643,6625,5,false,false,18⟩,⟨644,6626,5,true,false,402⟩,⟨645,6627,6,true,true,61619⟩]⟩,
   ⟨.face 18,[⟨646,6630,6,true,true,61619⟩]⟩,
   ⟨.face 19,[⟨647,6633,6,true,true,61619⟩]⟩]

theorem match157 : passed cols frame150 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 643 5) :=
  (batch columns_checked frame150_checked match157).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62500,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62502,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61628,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62501,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61627,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 32,[⟨648,6634,1,true,true,194⟩,⟨649,6635,6,false,false,61628⟩]⟩,
   ⟨.face 35,[⟨650,6636,6,false,false,61628⟩]⟩]

theorem match158 : passed cols frame151 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 648 3) :=
  (batch columns_checked frame151_checked match158).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![2,3,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62371,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62507,![0,1,2,4,5,3]⟩,⟨62509,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61650,![0,1,2,3,4,5]⟩]
        else ![⟨62256,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62496,![0,1,2,4,5,3]⟩,⟨62502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62510,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 52,[⟨651,6643,6,true,true,61649⟩]⟩]

theorem match159 : passed cols frame152 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 651 1) :=
  (batch columns_checked frame152_checked match159).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨62257,![1,2,3,4,5,0]⟩,⟨62372,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62511,![0,1,2,3,4,5]⟩,⟨62512,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62513,![0,1,2,3,4,5]⟩,⟨61652,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61651,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 51,[⟨652,6646,6,false,false,61652⟩]⟩,
   ⟨.face 63,[⟨653,6653,4,true,true,287⟩]⟩]

theorem match160 : passed cols frame153 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 652 2) :=
  (batch columns_checked frame153_checked match160).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61689,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61698,![0,1,2,3,4,5]⟩]
        else ![⟨62267,![1,2,3,4,5,0]⟩,⟨62384,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62499,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,1,2,3,5,4]⟩,⟨62524,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61697,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 3,[⟨654,6656,5,false,false,24⟩]⟩,
   ⟨.face 17,[⟨655,6659,5,false,false,108⟩]⟩,
   ⟨.face 18,[⟨656,6662,6,true,true,61697⟩]⟩,
   ⟨.face 27,[⟨657,6665,6,true,true,61697⟩]⟩,
   ⟨.face 43,[⟨658,6670,5,false,false,72⟩]⟩,
   ⟨.face 58,[⟨659,6675,5,false,false,162⟩]⟩]

theorem match161 : passed cols frame154 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 654 6) :=
  (batch columns_checked frame154_checked match161).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨62268,![1,2,3,4,5,0]⟩,⟨61119,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62523,![0,1,2,3,5,4]⟩,⟨61693,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61700,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62513,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61694,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61699,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 34,[⟨660,6678,6,false,false,61700⟩]⟩]

theorem match162 : passed cols frame155 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 660 1) :=
  (batch columns_checked frame155_checked match162).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨62271,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,1,3,4,5,2]⟩,⟨62516,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61704,![0,1,2,4,5,3]⟩,⟨62526,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61703,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 34,[⟨661,6683,1,false,false,194⟩]⟩,
   ⟨.face 35,[⟨662,6688,1,false,false,200⟩,⟨663,6689,6,true,true,61713⟩]⟩,
   ⟨.face 50,[⟨664,6692,1,false,false,290⟩]⟩,
   ⟨.face 55,[⟨665,6695,1,false,false,320⟩]⟩,
   ⟨.face 56,[⟨666,6700,6,true,true,61713⟩]⟩,
   ⟨.face 59,[⟨667,6703,6,true,true,61713⟩]⟩]

theorem match163 : passed cols frame156 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 661 7) :=
  (batch columns_checked frame156_checked match163).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,3,7,8,10],
   fun i b => (if b then ![⟨60755,![1,2,3,4,5,0]⟩,⟨61137,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61689,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61715,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61722,![0,1,2,3,4,5]⟩,⟨61724,![0,1,2,3,4,5]⟩]
        else ![⟨60756,![1,2,3,4,5,0]⟩,⟨61138,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62504,![0,1,3,4,5,2]⟩,⟨62518,![0,1,3,4,5,2]⟩,⟨61690,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61716,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61721,![0,1,2,3,4,5]⟩,⟨61723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 23,[⟨668,6707,0,false,false,400841⟩]⟩,
   ⟨.face 54,[⟨669,6712,6,true,true,61723⟩]⟩]

theorem match164 : passed cols frame157 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 668 2) :=
  (batch columns_checked frame157_checked match164).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61149,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61669,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61722,![0,1,2,4,5,3]⟩,⟨61728,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61150,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62507,![0,1,3,4,5,2]⟩,⟨61670,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61721,![0,1,2,4,5,3]⟩,⟨61727,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 35,[⟨670,6715,6,false,false,61734⟩]⟩]

theorem match165 : passed cols frame158 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 670 1) :=
  (batch columns_checked frame158_checked match165).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61752,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62389,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62529,![0,1,2,3,4,5]⟩,⟨62530,![0,1,2,3,4,5]⟩,⟨61751,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 14,[⟨672,6720,6,true,true,61751⟩]⟩,
   ⟨.face 63,[⟨673,6725,0,false,false,373⟩]⟩]

theorem match167 : passed cols frame159 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 672 2) :=
  (batch columns_checked frame159_checked match167).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62394,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62535,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 27,[⟨674,6728,6,false,false,61766⟩]⟩]

theorem match168 : passed cols frame160 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 674 1) :=
  (batch columns_checked frame160_checked match168).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62534,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62536,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62395,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62527,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 59,[⟨675,6731,3,true,false,694⟩,⟨676,6732,6,true,true,61769⟩]⟩]

theorem match169 : passed cols frame161 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 675 2) :=
  (batch columns_checked frame161_checked match169).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61197,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61632,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62530,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61790,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨61198,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61631,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62540,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62542,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61789,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 58,[⟨677,6735,0,true,false,733⟩,⟨678,6736,6,true,true,61789⟩]⟩,
   ⟨.face 63,[⟨679,6741,0,false,false,373⟩]⟩]

theorem match170 : passed cols frame162 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 677 3) :=
  (batch columns_checked frame162_checked match170).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![2,4,7,10,11],
   fun i b => (if b then ![⟨62282,![1,2,3,4,5,0]⟩,⟨62403,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62507,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62531,![0,1,3,4,5,2]⟩,⟨62536,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62542,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62541,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 62,[⟨680,6748,6,true,true,61791⟩]⟩]

theorem match171 : passed cols frame163 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 680 1) :=
  (batch columns_checked frame163_checked match171).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![2,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62512,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61804,![0,1,2,3,4,5]⟩]
        else ![⟨62285,![1,2,3,4,5,0]⟩,⟨62408,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62546,![0,1,2,3,4,5]⟩,⟨61803,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 63,[⟨681,6753,4,false,false,287⟩]⟩]

theorem match172 : passed cols frame164 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 681 1) :=
  (batch columns_checked frame164_checked match172).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![2,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61845,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61850,![0,1,2,3,4,5]⟩]
        else ![⟨62295,![1,2,3,4,5,0]⟩,⟨62423,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62523,![0,2,3,4,5,1]⟩,⟨62534,![0,2,3,4,5,1]⟩,⟨62545,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,3,5,4]⟩,⟨61846,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 35,[⟨682,6758,6,true,true,61849⟩]⟩,
   ⟨.face 63,[⟨683,6762,4,false,false,436477⟩]⟩]

theorem match173 : passed cols frame165 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 682 2) :=
  (batch columns_checked frame165_checked match173).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62524,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61842,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61852,![0,1,2,3,4,5]⟩]
        else ![⟨62296,![1,2,3,4,5,0]⟩,⟨62424,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62535,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61841,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61851,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 11,[⟨684,6765,5,false,false,72⟩]⟩,
   ⟨.face 25,[⟨685,6768,5,false,false,156⟩]⟩,
   ⟨.face 26,[⟨686,6771,6,true,true,61851⟩]⟩]

theorem match174 : passed cols frame166 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 684 3) :=
  (batch columns_checked frame166_checked match174).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨62297,![1,2,3,4,5,0]⟩,⟨61251,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61694,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61854,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61252,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61693,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62546,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61853,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 63,[⟨687,6774,4,true,true,287⟩]⟩]

theorem match175 : passed cols frame167 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 687 1) :=
  (batch columns_checked frame167_checked match175).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61846,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61856,![0,1,2,3,4,5]⟩]
        else ![⟨62298,![1,2,3,4,5,0]⟩,⟨62425,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62536,![0,2,3,4,5,1]⟩,⟨62547,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61845,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61855,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 34,[⟨688,6779,6,true,true,61855⟩]⟩,
   ⟨.face 35,[⟨689,6782,6,true,true,61855⟩]⟩,
   ⟨.face 43,[⟨690,6785,3,false,false,214⟩]⟩,
   ⟨.face 49,[⟨691,6788,6,true,true,61855⟩]⟩,
   ⟨.face 50,[⟨692,6791,6,true,true,61855⟩]⟩,
   ⟨.face 57,[⟨693,6794,6,true,true,61855⟩]⟩]

theorem match176 : passed cols frame168 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 688 6) :=
  (batch columns_checked frame168_checked match176).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62500,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62556,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62570,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61920,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62571,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 36,[⟨694,6795,1,false,false,218⟩]⟩,
   ⟨.face 39,[⟨695,6796,6,true,true,61919⟩]⟩]

theorem match177 : passed cols frame169 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 694 2) :=
  (batch columns_checked frame169_checked match177).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![3,4,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62443,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62574,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61948,![0,1,2,3,4,5]⟩]
        else ![⟨62310,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62509,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62564,![0,1,3,4,5,2]⟩,⟨62571,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62575,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61947,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 52,[⟨696,6800,0,false,false,462705⟩]⟩,
   ⟨.face 55,[⟨697,6806,1,true,true,462735⟩,⟨698,6807,6,true,true,61947⟩]⟩,
   ⟨.face 62,[⟨699,6813,0,false,false,462825⟩]⟩]

theorem match178 : passed cols frame170 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 696 4) :=
  (batch columns_checked frame170_checked match178).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![3,5,6,7,8],
   fun i b => (if b then ![⟨62312,![1,2,3,4,5,0]⟩,⟨62444,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62576,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62577,![0,1,2,3,4,5]⟩,⟨61952,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62511,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61951,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 63,[⟨700,6818,4,true,true,287⟩]⟩]

theorem match179 : passed cols frame171 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 700 1) :=
  (batch columns_checked frame171_checked match179).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61956,![0,1,2,3,4,5]⟩]
        else ![⟨62313,![1,2,3,4,5,0]⟩,⟨62445,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62555,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62578,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62579,![0,1,2,3,4,5]⟩,⟨61955,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 51,[⟨701,6821,6,true,true,61955⟩]⟩,
   ⟨.face 63,[⟨702,6826,2,false,false,357⟩]⟩]

theorem match180 : passed cols frame172 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 701 2) :=
  (batch columns_checked frame172_checked match180).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![3,5,6,10,11],
   fun i b => (if b then ![⟨62315,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62516,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62557,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62581,![0,1,2,4,5,3]⟩,⟨62582,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61970,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62449,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62579,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61969,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 55,[⟨703,6830,1,false,false,468745⟩]⟩]

theorem match181 : passed cols frame173 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 703 1) :=
  (batch columns_checked frame173_checked match181).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨62324,![1,2,3,4,5,0]⟩,⟨62455,![1,2,3,4,5,0]⟩,⟨61689,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62567,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62583,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62006,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61690,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62005,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 22,[⟨704,6833,6,false,false,62006⟩]⟩,
   ⟨.face 54,[⟨705,6836,6,false,false,62006⟩]⟩,
   ⟨.face 63,[⟨706,6839,5,true,true,192⟩]⟩]

theorem match182 : passed cols frame174 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 704 3) :=
  (batch columns_checked frame174_checked match182).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨62327,![1,2,3,4,5,0]⟩,⟨61407,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62569,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62010,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62016,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61408,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62579,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62009,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 50,[⟨707,6842,6,false,false,62016⟩]⟩]

theorem match183 : passed cols frame175 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 707 1) :=
  (batch columns_checked frame175_checked match183).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨62329,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61703,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62571,![0,2,3,4,5,1]⟩,⟨62581,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62584,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨61704,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 37,[⟨708,6845,1,true,false,608⟩]⟩]

theorem match184 : passed cols frame176 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 708 1) :=
  (batch columns_checked frame176_checked match184).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame177 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61507,![1,2,3,4,5,0]⟩,⟨62540,![1,2,3,4,5,0]⟩,⟨61927,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62591,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨61508,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61928,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62599,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 63,[⟨709,6848,0,false,false,373⟩]⟩]

theorem match185 : passed cols frame177 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 709 1) :=
  (batch columns_checked frame177_checked match185).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![4,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62477,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62575,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62599,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,3,4,5]⟩]
        else ![⟨62341,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62543,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62594,![0,2,3,4,5,1]⟩,⟨62598,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 57,[⟨710,6855,6,false,false,62104⟩]⟩,
   ⟨.face 60,[⟨711,6859,1,true,true,506471⟩]⟩]

theorem match186 : passed cols frame178 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 710 2) :=
  (batch columns_checked frame178_checked match186).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![5,6,7,8,9],
   fun i b => (if b then ![⟨62342,![1,2,3,4,5,0]⟩,⟨62478,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62600,![0,1,2,3,4,5]⟩,⟨62106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62544,![1,2,3,4,5,0]⟩,⟨62576,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 63,[⟨712,6862,4,true,true,287⟩]⟩]

theorem match187 : passed cols frame179 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 712 1) :=
  (batch columns_checked frame179_checked match187).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨62344,![1,2,3,4,5,0]⟩,⟨62480,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62586,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62602,![0,1,2,3,4,5]⟩,⟨62112,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62578,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 63,[⟨713,6865,2,true,true,357⟩]⟩]

theorem match188 : passed cols frame180 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 713 1) :=
  (batch columns_checked frame180_checked match188).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61841,![1,2,3,4,5,0]⟩,⟨62583,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,3,4,5]⟩]
        else ![⟨62352,![1,2,3,4,5,0]⟩,⟨62489,![1,2,3,4,5,0]⟩,⟨61842,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62595,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62137,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 30,[⟨714,6868,6,true,true,62137⟩]⟩]

theorem match189 : passed cols frame181 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 714 1) :=
  (batch columns_checked frame181_checked match189).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61845,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,3,4,5]⟩]
        else ![⟨62354,![1,2,3,4,5,0]⟩,⟨62490,![1,2,3,4,5,0]⟩,⟨61846,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62596,![1,2,3,4,5,0]⟩,⟨62601,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 38,[⟨715,6873,6,true,true,62141⟩]⟩,
   ⟨.face 39,[⟨716,6876,6,true,true,62141⟩]⟩,
   ⟨.face 54,[⟨717,6879,3,true,false,712⟩,⟨718,6880,6,true,true,62141⟩]⟩,
   ⟨.face 59,[⟨719,6883,6,true,true,62141⟩]⟩]

theorem match190 : passed cols frame182 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 715 5) :=
  (batch columns_checked frame182_checked match190).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62355,![1,2,3,4,5,0]⟩,⟨61581,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62009,![1,2,3,4,5,0]⟩,⟨62597,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62144,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61582,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62010,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62602,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups191 : List Group :=
  [⟨.face 58,[⟨720,6888,0,false,true,519280⟩,⟨721,6889,2,false,true,735⟩,⟨722,6890,6,false,false,62144⟩]⟩]

theorem match191 : passed cols frame183 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 720 3) :=
  (batch columns_checked frame183_checked match191).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover185, ``cover186, ``cover187, ``cover188, ``cover189, ``cover190, ``cover191] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section SumComplete1441
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1441_00
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1441_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1441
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
  cover192

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered (Covers.append packet7_covered packet8_covered))))

theorem complete : Covers (List.range 726) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1441

-- cert35 section MultiArith1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1441

/-! Interpret the four determinant blocks of the point 1441 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1441 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1441.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1441.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1441.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1441.bindings base B r
  have low' : Trace414.Low (MinorProducts1441.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1441.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1441.truth base B r,MinorProducts1441.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1441.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1441.sound prod
    (SumBatch1441.all SumBatch1441.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section MultiEnd1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1441

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1441
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x6e5c70850,0x4c1c50000) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1441

-- cert35 section Point1441Section
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1441Keys
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1441

/-! Qualitative permanence for all 11 signed applications of point 1441.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1441Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1441Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1441.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem eleven :
    keys.length = 11 ∧ keys.Nodup ∧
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
  for decl in #[``resolved, ``end_to_end, ``eleven, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1441Section

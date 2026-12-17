import Maths.SixSpeciesClassification.Hybrid.NestedRefute1725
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

-- cert29 section MultiRefute1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1725 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section MultiPrefix1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4637
def cramer : Clauses := (raw.drop 4637).take 210
def walls : Clauses := (raw.drop 4847).take 149
def columns : Clauses := (raw.drop 4996).take 181
def incidence : Clauses := (raw.drop 5177).take 2001
def gains : Clauses := (raw.drop 7178).take 768
def ordered : Clauses := (raw.drop 7946).take 148
def connected : Clauses := (raw.drop 8094).take 1431
def saturation : Clauses := (raw.drop 9525).take 124
def portfolios : Clauses := raw.drop 9649
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9650 ∧
    weak.length = 4637 ∧
    cramer.length = 210 ∧
    walls.length = 149 ∧
    columns.length = 181 ∧
    incidence.length = 2001 ∧
    gains.length = 768 ∧
    ordered.length = 148 ∧
    connected.length = 1431 ∧
    saturation.length = 124 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9650 := by decide +kernel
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
  refine join 4637 h0 ?_
  refine join 210 h1 ?_
  rw [List.drop_drop]
  refine join 149 h2 ?_
  rw [List.drop_drop]
  refine join 181 h3 ?_
  rw [List.drop_drop]
  refine join 2001 h4 ?_
  rw [List.drop_drop]
  refine join 768 h5 ?_
  rw [List.drop_drop]
  refine join 148 h6 ?_
  rw [List.drop_drop]
  refine join 1431 h7 ?_
  rw [List.drop_drop]
  refine join 124 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section MultiGraph1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1725.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section MultiPortfolio1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1725 excludes subsets of the given
9-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1725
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioNestedResident.group .p1725))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioNestedResident.key .p1725) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioNestedResident.not_saturated .p1725 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioNestedResident.key .p1725) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioNestedResident.key .p1725) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1725

-- cert29 section MultiTrace1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1725

/-! One group of 9 faces at point 1725. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62537,504034,551917,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1762,3022,4282,20662,23182,24442,30742,32022,1802,3062,4322,20702,23222,30782,33302,1822,3082,4342,20722,23242,24502,30802,
    33322,1862,3122,4382,20762,23282,24542,30842,33362,1942,3202,4462,20842,23362,24622,30922,33442,1962,3222,4482,20862,23382,
    24642,30942,33462,32462,34982,36242,38762,43802,45062,2242,3502,4762,21142,23662,24922,31222,33742,61462,21162,23682,24942,31242,
    33762,61482,2462,3722,4982,21362,23882,25142,31442,33962,61682,503,1763,3023,4283,5543,6803,8063,9323,10583,11843,13103,
    14363,15623,16883,18143,19403,20663,21923,23183,24443,25703,26963,28223,29483,30743,33263,34523,352044,352045,352046,272664,272665,272666,
    193284,193285,193286,113904,35783,353304,353305,353306,273924,273925,273926,194544,194545,194546,115164,115165,115166,35784,35785,35787,37043,38303,
    355824,355825,355826,276444,276445,276446,197064,197065,197066,117684,117685,117686,38304,39563,40823,42083,43343,44603,45863,47123,48383,49643,
    50903,52163,53423,54683,55943,57203,58463,59723,60983,62243,63503,64763,66023,67283,68543,69803,71063,72323,73583,74843,76103,77363,
    78623,509,543,1803,3063,4323,5583,6843,8103,9363,10623,11883,13143,14403,15663,16923,18183,19443,20703,21963,23223,24483,
    25743,27003,28263,29523,30783,32043,33303,35823,37083,355864,355865,355866,276484,276485,276486,197104,197105,197106,117724,117725,117726,38344,
    38345,38348,39603,40863,42123,43383,44643,45903,47163,48423,49683,50943,52203,53463,54723,55983,57243,58503,59763,61023,62283,63543,
    64803,66063,67323,68583,69843,71103,72363,73623,74883,76143,77403,78663,549,563,1823,3083,4343,5603,6863,8123,9383,10643,
    11903,13163,14423,15683,16943,18203,19463,20723,21983,23243,24503,25763,27023,28283,29543,30803,32063,33323,34583,37103,38363,355884,
    355885,355886,276504,276505,276506,197124,197125,197126,117744,117745,117746,38364,39623,40883,42143,43403,360924,360925,360926,281544,281545,281546,
    202164,202165,202166,122784,122785,122786,43404,44663,45923,47183,48443,49703,50963,52223,53483,54743,56003,57263,58523,59783,61043,62303,
    63563,381084,381085,381086,301704,301705,301706,222324,222325,222326,142944,142945,142946,63564,64823,66083,67343,68603,69863,71123,72383,73643,
    74903,76163,393684,393685,393686,314304,314305,314306,234924,234925,234926,155544,155545,155546,76164,77423,78683,569,603,1863,3123,4383,
    5643,6903,8163,9423,10683,11943,13203,14463,15723,16983,18243,19503,20763,22023,23283,24543,25803,27063,28323,29583,30843,32103,
    33363,34623,35883,37143,39663,40923,42183,43443,360964,360965,360966,281584,281585,281586,202204,202205,202206,122824,122825,122826,43444,43445,
    43448,44703,45963,47223,48483,49743,51003,52263,53523,54783,56043,57303,58563,59823,61083,62343,63603,381124,381125,381126,301744,301745,
    301746,222364,222365,222366,142984,142985,142986,63604,63605,63607,64863,66123,67383,68643,69903,71163,72423,73683,74943,76203,77463,78723,
    609,683,1943,3203,4463,5723,6983,8243,9503,10763,12023,13283,14543,15803,17063,18323,19583,20843,22103,23363,24623,25883,
    27143,28403,29663,30923,32183,33443,34703,35963,37223,38483,39743,41003,42263,362304,362305,362306,282924,282925,282926,203544,203545,203546,
    124164,124165,124166,44784,44785,44787,46043,47303,48563,49823,51083,52343,53603,54863,56123,57383,58643,59903,61163,62423,63683,64943,
    66203,67463,68723,69983,71243,72503,73763,75023,76283,77543,78803,689,703,1963,3223,4483,5743,7003,8263,9523,10783,12043,
    13303,14563,15823,17083,18343,19603,20863,22123,23383,24643,25903,27163,28423,29683,30943,32203,33463,34723,35983,37243,38503,39763,
    41023,42283,43543,46063,47323,48583,49843,51103,52363,53623,54883,56143,57403,58663,59923,61183,379964,379965,379966,300584,300585,300586,
    221204,221205,221206,141824,141825,141826,62444,62446,62448,63703,64963,66223,67483,68743,70003,71263,72523,73783,75043,76303,77563,78823,
    709,983,2243,3503,4763,6023,7283,8543,9803,11063,12323,13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,
    27443,28703,29963,31223,32483,350004,350005,350006,270624,270625,270626,191244,191245,191246,111864,111865,111866,32484,32485,32486,32487,32488,
    33743,35003,36263,37523,38783,40043,41303,42563,43823,45083,46343,47603,48863,50123,51383,52643,53903,55163,56423,57683,58943,60203,
    61463,63983,65243,66503,67763,69023,70283,71543,72803,74063,75323,76583,77843,79103,989,1003,2263,3523,4783,6043,7303,8563,
    9823,11083,12343,13603,14863,16123,17383,18643,19903,21163,22423,23683,24943,26203,27463,28723,29983,31243,32503,33763,35023,36283,
    37543,38803,40063,41323,42583,43843,45103,46363,47623,48883,50143,51403,52663,53923,55183,56443,57703,58963,60223,61483,380264,380265,
    380266,300884,300885,300886,221504,221505,221506,142124,142125,142126,62744,62745,62746,62748,65263,66523,67783,69043,70303,71563,72823,74083,
    75343,76603,77863,79123,1009,1203,2463,3723,4983,6243,7503,8763,10023,11283,12543,13803,15063,16323,17583,18843,20103,21363,
    22623,23883,25143,26403,27663,28923,30183,31443,32703,33963,35223,36483,37743,39003,40263,41523,42783,44043,361564,361565,361566,282184,
    282185,282186,202804,202805,202806,123424,123425,123426,44044,45303,46563,47823,49083,50343,51603,52863,54123,55383,56643,57903,59163,60423,
    61683,62943,64203,381724,381725,381726,302344,302345,302346,222964,222965,222966,143584,143585,143586,64204,65463,66723,67983,69243,70503,71763,
    73023,74283,75543,78063,79323,1209,33,2553,3813,5073,6333,7593,8853,10113,11373,12633,13893,15153,16413,17673,18933,20193,
    21453,22713,23973,25233,26493,27753,29013,30273,31533,32793,34053,35313,36573,37833,39093,40353,41613,42873,44133,45393,46653,47913,
    49173,50433,51693,52953,54213,55473,56733,57993,59253,60513,61773,63033,64293,65553,66813,68073,69333,70593,71853,73113,74373,75633,
    76893,78153,39,53,1313,3833,5093,6353,7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,
    25253,26513,27773,29033,30293,31553,32813,34073,35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,
    52973,54233,55493,56753,58013,59273,60533,61793,63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,
    73,1333,2593,5113,6373,7633,8893,10153,11413,12673,13933,15193,16453,17713,18973,20233,21493,22753,24013,25273,26533,27793,
    29053,30313,31573,32833,34093,35353,36613,37873,39133,40393,41653,42913,44173,45433,46693,47953,49213,50473,51733,52993,54253,55513,
    56773,58033,59293,60553,61813,63073,64333,65593,66853,68113,69373,70633,71893,73153,74413,75673,76933,78193,79,333,1593,2853,
    4113,5373,6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,26793,28053,29313,30573,31833,
    33093,34353,35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,54513,55773,57033,58293,59553,
    60813,62073,63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,373,1633,2893,4153,5413,6673,
    7933,9193,10453,11713,12973,14233,15493,16753,18013,19273,20533,21793,24313,25573,26833,28093,29353,30613,31873,33133,34393,35653,
    36913,38173,39433,40693,41953,43213,44473,45733,46993,48253,49513,50773,52033,53293,54553,55813,57073,58333,59593,60853,62113,63373,
    64633,65893,67153,68413,69673,70933,72193,73453,74713,75973,77233,78493,379,393,1653,2913,4173,5433,6693,7953,9213,10473,
    11733,12993,14253,15513,16773,18033,19293,20553,21813,23073,25593,26853,28113,29373,30633,31893,33153,34413,35673,36933,38193,39453,
    40713,41973,43233,44493,45753,47013,48273,49533,50793,52053,53313,54573,55833,57093,58353,59613,60873,62133,63393,64653,65913,67173,
    68433,69693,70953,72213,73473,74733,75993,77253,78513,399,493,1753,3013,4273,5533,6793,8053,9313,10573,11833,13093,14353,
    15613,16873,18133,19393,20653,21913,23173,24433,25693,26953,28213,29473,31993,33253,34513,35773,37033,38293,39553,40813,42073,43333,
    44593,45853,47113,48373,49633,50893,52153,53413,54673,55933,57193,58453,59713,60973,62233,63493,64753,66013,67273,68533,69793,71053,
    72313,73573,74833,76093,77353,78613,499,533,1793,3053,4313,5573,6833,8093,9353,10613,11873,13133,14393,15653,16913,18173,
    19433,20693,21953,23213,24473,25733,26993,28253,29513,30773,32033,34553,35813,37073,38333,39593,40853,42113,43373,44633,45893,47153,
    48413,49673,50933,52193,53453,54713,55973,57233,58493,59753,61013,62273,63533,64793,66053,67313,68573,69833,71093,72353,73613,74873,
    76133,77393,78653,539,973,2233,3493,4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,
    23653,24913,26173,27433,28693,29953,31213,32473,33733,34993,36253,37513,38773,40033,41293,42553,43813,45073,46333,47593,48853,50113,
    51373,52633,53893,55153,56413,57673,58933,60193,62713,63973,65233,66493,67753,69013,70273,71533,72793,74053,75313,76573,77833,79093,
    979 ]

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

theorem portfolio_checked : MultiPortfolio1725.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x6e9518850,0x4c1418000) t arithmetic) :
    WallInput.Required (0x6e9518850,0x4c1418000) :=
  MultiPortfolio1725.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section MultiCramer1725
-- Generated by generate.py from the portfolio core at 1725 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1725
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x6e9518850,0x4c1418000)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x92abc2490509923c314895788c91d442eb1b91cca04825e7915d0f47b656805df836b73f92a32d48fc7492339c488ce391c40b481d5291547a47adc190e4e9473e30929a9848f3df922b0748844e8c80aa42d9f191bb764814bd914be547a52c804cce36a615906cc346c60a92920348eb4a922272487bb991b2e1480c28914350479c9790d3bf472d068ff49d464de492896e48e2b59219dd48732491aa4c480393913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x924e0448a74b92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda48962191cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d5906d6c46c6b39292ac48ebf392231b487c6291b38a480cd19143f9479d4090d468472daf8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c8c2ad842841f86807b3cd9c2
        else
          if p < 3 then
            0x92ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d8ca4f942fe4092b652490f999246c148a0088c9c6442f5ab91d73048307792a52848fe6f923597488ede91c606481f4d91567547afbc92c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a8929bea48f531922c594885a091bcc848160f914d3747a67e92c62a491f7192bd954916dc
          else
            0x915dc547b70c92a3e348fd2a923452488d9990e59f473ee6929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a473651906d7946c6c09292b948ec00922328487c6f90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef8ca64b42ff9292b7a44910eb92481348a15a8c9db642f6fd91d8824831c992c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d9483120
      else
        if p < 6 then
          if p < 5 then
            0x923e394897808c93dc42ed2391cea84827ef915f1747b85e80600036b94792a53548fe7c9235a4488eeb91c613481f5a91568247afc990e6f147403892c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c92ad21490668923d904896d791cdff482746915e6e47b7b5929bf748f53e922c664885ad91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec392ac784905bf923ce748962e91cd5648269d
          else
            0x914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d68c2e324287798683d53cdd1c92c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a01591d73d4830848c2ce042862792adca490711
        else
          if p < 7 then
            0x92501948a96092b71549105c92478448a0cb92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe8991c620481f6791568f47afd690e6fe47404592c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7992ad2e490675923d9d4896e491ce0c482753915e7b47b7c2929c0448f54b91bce2481629
          else
            0x92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a18191d8a94831f092c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab292c8e849222f92c05349199a9250c248aa0992b7be49110592482d48a17491d89c4831e392c83f49218692bfaa4918f1
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa238ca67f42ffc692b7d849111f92484748a18e8c9dea42f73191d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d48315492ae9a4907e1923f0948985091cf784828bf915fe747b92e
          else
            0x92457d489ec492ac794905c0923ce848962f8c928b42ebd291cd5748269e8c22fa427c41915dc647b70d8bb369420cb092a3e448fd2b923453488d9a91c4c2481e0991553147ae7890e5a0473ee78b3b4341948a929b4f48f496922bbe4885058c816142daa891bc2d481574914c9c47a5e390dd0b473652906d7a46c6c19292ba48ec01922329487c7090d476472dbd8b2a194183609064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae6
        else
          if p < 11 then
            0x91c614481f5b91568347afca80576c36b0b390e6f247403992c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d92ad22490669923d914896d88c933442ec7b91ce004827478c23a3427cea915e6f47b7b68bb412420d5992a48d48fdd49234fc488e4391c56b481eb29155da47af2190e649473f90929bf848f53f922c674885ae8c820a42db5191bcd648161d914d4547a68c90ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a75992b50e490e55
          else
            0x92b70949105092477848a0bf91d7e748312e8c2d8a4286d186832d3cdc7492ae744907bb923ee348982a8c948642edcd91cf524828998c24f5427e3c915fc147b9088bb564420eab8060aa36b9f192c78a4920d192bef549183c924f6448a8ab8ca50742fe4e92b660490fa79246cf48a0168c9c7242f5b991d73e4830858c2ce14286288682843cdbcb92adcb490712923e3a4897818c93dd42ed2491cea94827f0915f1847b85f80600136b94892a53648fe7d9235a5488eec8c8b4842e48f
      else
        if p < 14 then
          if p < 13 then
            0x8c23b0427cf7915e7c47b7c38bb41f420d6692a49a48fde1923509488e5091c578481ebf9155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b91d8904831d78c2e3342877a8683d63cdd1d92c83349217a92bf9e4918e592500d48a954
          else
            0x91d7f448313b92ae814907c8923ef048983791cf5f4828a68c2502427e49915fce47b9158bb571420eb892c7974920de92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a0238c9c7f42f5c691d74b48309292add849071f923e4748978e91ceb64827fd915f2547b86c92a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f92b5c4490f0b924633489f7a92ad2f490676923d9e4896e591ce0d482754
        else
          if p < 15 then
            0x924f7e48a8c58ca52142fe6892b67a490fc19246e948a0308c9c8c42f5d391d75848309f92ade549072c923e5448979b91cec348280a915f3247b87992a55048fe979235bf488f0691c62e481f7591569d47afe492ca3b49238292c9924922d992c0fd491a4492516c48aab392c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71891d89d4831e48c2e4042878792c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc
          else
            0x92479f48a0e68c9d4242f68991d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac092c8f649223d92c0614919a89250d048aa178ca67342ffba92b7cc49111392483b48a1828c9dde42f72591d8aa4831f18c2e4d42879492c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3915fdb47b92292c7a44920eb92bf0f491856
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x8ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c8c9df842f73f91d8c448320b8c2e674287ae92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b59250dd48aa248ca68042ffc792b7d949112092484848a18f8c9deb42f73291d8b74831fe92c85a4921a192bfc549190c92503448a97b8ca5d742ff1e92b730491077
          else
            0x91cf604828a7915fcf47b91692c7984920df92bf0349184a924f7248a8b992b66e490fb59246dd48a02492add9490720923e4848978f8c93eb42ed3291ceb74827fe915f2647b86d92a54448fe8b9235b3488efa91c622481f6991569147afd890e70047404792c6ef49203692ad30490677923d9f4896e692a49b48fde292350a488e5190e657473f9e929c0648f54d922c754885bc90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae7
        else
          if p < 19 then
            0x923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03192ade649072d923e5548979c8c93f842ed3f91cec448280b915f3347b87a92a55148fe989235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c8ea49223192c05549199c9250c448aa0b92b7c049110792482f48a17692c84149218892bfac4918f392501b48a96292b71749105e92478648a0cd92ae824907c9923ef1489838
          else
            0x92b7da49112192484948a1908c9dec42f73391d8b84831ff8c2e5b4287a28683fe3cdd4592c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f4831568c2db24286f992ae9c4907e3923f0b4898528c94ae42edf591cf7a4828c1915fe947b9308060d236ba1992ca4949239092c9a04922e792c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18392c84e49219592bfb949190092502848a96f92b72449106b92479348a0da92ae8f4907d6
      else
        if p < 22 then
          if p < 21 then
            0x92a55248fe9991c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c8c2e684287af86840b3cdd5292ca5649239d92c9ad4922f492c118491a5f92518748aace8ca72a43007192c90449224b92c06f4919b69250de48aa258ca68142ffc8
          else
            0x92b7324910799247a148a0e891d81048315792ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c8f849223f92c0634919aa9250d248aa1992b7ce49111592483d48a18492c84f49219692bfba49190192502948a97092b72549106c92479448a0db92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a03292ade749072e923e5648979d91cec548280c915f3447b87b
        else
          if p < 23 then
            0x91cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae992ca644923ab92c9bb49230292c126491a6d92519548aadc92c91249225992c07d4919c49250ec48aa3392b7e849112f92485748a19e91d8c648320d92ca5749239e92c9ae4922f592c119491a6092518848aacf92c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a1918c9ded42f73491d8b948320092c85c4921a392bfc749190e92503648a97d
          else
            0x92c134491a7b9251a348aaea92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa278ca68342ffca92b7dc49112392484b48a1928c9dee42f73591d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d489854
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x307afd8ab13c3b60262a610f8a41ab7eecf17942942447218427bd7328a692ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa358ca69142ffd892b7ea49113192485948a1a08c9dfc42f74391d8c848320f92ca7f4923c692ca724923b992c9c9492310
          else
            0x8c2b813cda6b8c22ec86788f420ca23c624536b7e842739e866ffa8baac63c59b0363fc27a3c1e426b093cc0ac8ba231804d7735c79c79c3f88c092d3cb81785ef3f7fd55130843b354f7642f3b08c22438677e68bb2b28608558c893f4272f5866f5142036485ffc08b3a8c85902f363f193094bc426a6041facf3c50728ac26685180935c6f3301c9642d15c3cb76e8b98f33c47dd4182a93bd84c7fd4a87a2a4b8a4a40849fe32fa47042593686559241e9a585e601417a143bcfb736255a
        else
          if p < 27 then
            0x7fe7da7a3d7d42fda442f50f42ec7a3cd28c8bb4113c62fb8c8209426bbf41fc2e418c9d3be2407a343f8ca3b48c9b1f427c4086789c420caf86090b42e33c4194898590e58c81608c11cf8ba23e418bf436373a308cdd411c632a72ef8c78cb3bd90240a43d42876c3cdd0f8ca5a242f6548c2d7c3cdc66427e2e3cd3d18bb556860af936b9e38c2cd34274f03cca938bac188601bb36b0a542fd978c9bbb8681cd8c2395867938420d4b3c62ee805f4a426bb23cc1558ba2da85f87d42fcee
          else
            0x4286f7427e623cd4058bb58a860b2d36ba178ca71b8ca67242f7243cdd3642fe678c9c8b428641427dac3cd34f8bb4d4860a774300558ca6654287868683e28ca5bc42f66e427e48867aa48bb5703c645a42fe5a8c9c7e8c2ced427d9f3cd3428bb4c780600d42750a8bac327fe7e73096d142fdb18c9bd58c23af3cd2998609c1426bcc8ba2f47fdea98c9dc38ca5af8c9d1a8c9485427e3b867a97420eaa860b0642fe4d42f5b8427d92420e013c63a48c8b474274fd42056c4195db3beb7e
      else
        if p < 30 then
          if p < 29 then
            0x7fe7db7a3d7e8ca45e8c9bc93cd28d3c62fc8c8a9f8670b14204c48601208b3bec85918f36407930961c8c127986681c8ba2e885f88b418c9e3be2417fde9d7a34408ac3c6851969301df642fcfc42f46786789d86090c8c1a653cc94f8baad43c59be8590e67fe6897a3c2c426b173cc0ba41fb863c5129418bf53be19836373b308cde8ac31d7f6e6379c4062a72f042d2133bd90385102b7411148a4af784a09a29faca43007c42ffd38c9df74287ad8684098ca7284287a042ff1d8c9d41
          else
            0x867ab2420ec53c64688060c48c2cfb86829e427dad3cd3508bb4d5860a7836b9628c1bd18671744205873c5b2a8ca70f8683e342ff048c2d973cdc81867aa53c645b36b9fe4286353cdbd8427da03cd3438bb4c8860a6b80600e8c1bc486716742057a36b0c07fe7e83096d28ca46b42f51d3cd29a8609c24274628670be3c5a743640867a3ce28c128686682941fc3c3c51df7fdeaa308d9435c86042f662867a98860b07427d933cd336420e023c63a58c1bb78bac268601c94195dc3beb7f
        else
          if p < 31 then
            0x420ed33c64768ca6748c9ddf42ff1242f67d42ede83cd3fa8bb57f3c646942fe6942f5d4427dae3cd351420e1d3c63c042e4aa8c1bd28bac418b3cb08592533096e042ffae42f7198ca5be8c9d29427e4a867aa6420eb9860b158ca5158c9c808c245a8679fd8bb4c9860a6c42e49d42750c42057b8b3ca37fe7e97a3d8c8c934242e3f485919d42db5f8b3365858908411d1b86840a4287a13cdd448c2db1427e633cd4068bb58b860b2e36ba184300633cdd3742ff118c9d358683478c250f
          else
            0x4300818c2e6b8ca74643008042ffd78c9dfb86840d4300738c2e5d86840042ff218c9d454286fb427e663cd4098bb58e860b3143008c8ca73842ffd68c2e693cdd538ca72b4287a33cdd4642ff208c9d448c2db3427e653cd4088bb58d8060d38ca67542f72742ff138c9d378c25113cd3fb860b2342fe6a8c9c8e427daf3cd3528bb4d7860a7a8c1bd342058936413e42f74042ff1f42f68a427e64

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62536 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62536 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1725

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1725 (table)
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

theorem cramer_checked : cramer.length = 210 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section WallGroup1725
-- Generated by generate.py from 1725 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1725

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1725
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1725 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4848 through 4871.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,4],false,5), ⟨60501,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60501,false)]⟩,
   ⟨2,[(835,false),(60501,false)]⟩,
   ⟨5,[(838,false),(60501,false)]⟩,
   ⟨8,[(841,false),(60501,false)]⟩,
   ⟨9,[(842,false),(60501,false)]⟩,
   ⟨10,[(843,false),(60501,false)]⟩,
   ⟨11,[(844,false),(60501,false)]⟩,
   ⟨12,[(845,false),(60501,false)]⟩,
   ⟨13,[(846,false),(60501,false)]⟩,
   ⟨14,[(847,false),(60501,false)]⟩,
   ⟨16,[(849,false),(60501,false)]⟩,
   ⟨17,[(850,false),(60501,false)]⟩,
   ⟨18,[(851,false),(60501,false)]⟩,
   ⟨19,[(852,false),(60501,false)]⟩,
   ⟨20,[(853,false),(60501,false)]⟩,
   ⟨21,[(854,false),(60501,false)]⟩,
   ⟨22,[(855,false),(60501,false)]⟩,
   ⟨24,[(857,false),(60501,false)]⟩,
   ⟨25,[(858,false),(60501,false)]⟩,
   ⟨26,[(859,false),(60501,false)]⟩,
   ⟨27,[(860,false),(60501,false)]⟩,
   ⟨28,[(861,false),(60501,false)]⟩,
   ⟨29,[(862,false),(60501,false)]⟩,
   ⟨30,[(863,false),(60501,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4872 through 4872.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,10],false,5), ⟨60525,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨30,[(863,false),(60525,false),(62109,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4873 through 4902.
def bundle2 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60582,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨1,[(834,false),(60582,false)]⟩,
   ⟨2,[(835,false),(60582,false)]⟩,
   ⟨3,[(836,false),(60582,false)]⟩,
   ⟨8,[(841,false),(60582,false)]⟩,
   ⟨9,[(842,false),(60582,false)]⟩,
   ⟨10,[(843,false),(60582,false)]⟩,
   ⟨11,[(844,false),(60582,false)]⟩,
   ⟨16,[(849,false),(60582,false)]⟩,
   ⟨17,[(850,false),(60582,false)]⟩,
   ⟨18,[(851,false),(60582,false)]⟩,
   ⟨19,[(852,false),(60582,false)]⟩,
   ⟨24,[(857,false),(60582,false)]⟩,
   ⟨25,[(858,false),(60582,false)]⟩,
   ⟨26,[(859,false),(60582,false)]⟩,
   ⟨27,[(860,false),(60582,false)]⟩,
   ⟨32,[(865,false),(60582,false)]⟩,
   ⟨33,[(866,false),(60582,false)]⟩,
   ⟨34,[(867,false),(60582,false)]⟩,
   ⟨35,[(868,false),(60582,false)]⟩,
   ⟨40,[(873,false),(60582,false)]⟩,
   ⟨41,[(874,false),(60582,false)]⟩,
   ⟨42,[(875,false),(60582,false)]⟩,
   ⟨43,[(876,false),(60582,false)]⟩,
   ⟨48,[(881,false),(60582,false)]⟩,
   ⟨49,[(882,false),(60582,false)]⟩,
   ⟨50,[(883,false),(60582,false)]⟩,
   ⟨51,[(884,false),(60582,false)]⟩,
   ⟨56,[(889,false),(60582,false)]⟩,
   ⟨57,[(890,false),(60582,false)]⟩,
   ⟨58,[(891,false),(60582,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4903 through 4909.
def bundle3 : Bundle :=
  ⟨(![0,1,3,10,11],true,2), ⟨60632,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨34,[(867,false),(60632,false)]⟩,
   ⟨42,[(875,false),(60632,false)]⟩,
   ⟨43,[(876,false),(60632,false)]⟩,
   ⟨49,[(882,false),(60632,false)]⟩,
   ⟨50,[(883,false),(60632,false)]⟩,
   ⟨56,[(889,false),(60632,false)]⟩,
   ⟨59,[(892,false),(60632,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4910 through 4923.
def bundle4 : Bundle :=
  ⟨(![0,1,4,5,8],false,3), ⟨60633,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨5,[(838,false),(60633,false)]⟩,
   ⟨6,[(839,false),(60633,false)]⟩,
   ⟨7,[(840,false),(60633,false)]⟩,
   ⟨20,[(853,false),(60633,false)]⟩,
   ⟨21,[(854,false),(60633,false)]⟩,
   ⟨22,[(855,false),(60633,false)]⟩,
   ⟨23,[(856,false),(60633,false)]⟩,
   ⟨36,[(869,false),(60633,false)]⟩,
   ⟨37,[(870,false),(60633,false)]⟩,
   ⟨38,[(871,false),(60633,false)]⟩,
   ⟨39,[(872,false),(60633,false)]⟩,
   ⟨52,[(885,false),(60633,false)]⟩,
   ⟨53,[(886,false),(60633,false)]⟩,
   ⟨54,[(887,false),(60633,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4924 through 4926.
def bundle5 : Bundle :=
  ⟨(![0,1,4,9,10],false,5), ⟨60655,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62168,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨28,[(861,false),(60655,false),(62168,false)]⟩,
   ⟨29,[(862,false),(60655,false),(62168,false)]⟩,
   ⟨30,[(863,false),(60655,false),(62168,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4927 through 4928.
def bundle6 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60729,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,4,5]⟩]⟩

def rows6 : List Row :=
  [⟨49,[(882,false),(60729,false),(62195,true)]⟩,
   ⟨56,[(889,false),(60729,false),(62195,true)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4929 through 4930.
def bundle7 : Bundle :=
  ⟨(![0,2,3,4,11],false,1), ⟨60735,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨49,[(882,false),(60735,false),(62197,true)]⟩,
   ⟨60,[(893,false),(60735,false),(62197,true)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4931 through 4934.
def bundle8 : Bundle :=
  ⟨(![0,3,4,7,11],true,2), ⟨60896,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨11,[(844,false),(60896,false)]⟩,
   ⟨27,[(860,false),(60896,false)]⟩,
   ⟨43,[(876,false),(60896,false)]⟩,
   ⟨49,[(882,false),(60896,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4935 through 4946.
def bundle9 : Bundle :=
  ⟨(![0,3,7,10,11],false,2), ⟨60963,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨3,[(836,false),(60963,false)]⟩,
   ⟨10,[(843,false),(60963,false)]⟩,
   ⟨11,[(844,false),(60963,false)]⟩,
   ⟨27,[(860,false),(60963,false)]⟩,
   ⟨35,[(868,false),(60963,false)]⟩,
   ⟨42,[(875,false),(60963,false)]⟩,
   ⟨43,[(876,false),(60963,false)]⟩,
   ⟨49,[(882,false),(60963,false)]⟩,
   ⟨50,[(883,false),(60963,false)]⟩,
   ⟨51,[(884,false),(60963,false)]⟩,
   ⟨56,[(889,false),(60963,false)]⟩,
   ⟨58,[(891,false),(60963,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4947 through 4947.
def bundle10 : Bundle :=
  ⟨(![0,4,5,7,8],false,3), ⟨60973,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62215,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨4,[(837,false),(60973,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4948 through 4948.
def bundle11 : Bundle :=
  ⟨(![0,4,8,9,11],false,1), ⟨61007,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62280,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62286,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨56,[(889,false),(61007,false),(62286,true)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4949 through 4949.
def bundle12 : Bundle :=
  ⟨(![1,2,3,5,10],false,0), ⟨61109,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61107,![0,1,2,3,4,5]⟩]⟩

def rows12 : List Row :=
  [⟨60,[(893,false),(61109,false),(61107,true)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4950 through 4950.
def bundle13 : Bundle :=
  ⟨(![1,2,3,5,11],false,0), ⟨61111,![0,1,2,3,4,5]⟩,
   ![⟨62096,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61108,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨60,[(893,false),(61111,false),(62096,false),(61108,true)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4951 through 4955.
def bundle14 : Bundle :=
  ⟨(![1,2,4,6,9],false,5), ⟨61167,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨12,[(845,false),(61167,false)]⟩,
   ⟨15,[(848,false),(61167,false)]⟩,
   ⟨16,[(849,false),(61167,false)]⟩,
   ⟨17,[(850,false),(61167,false)]⟩,
   ⟨24,[(857,false),(61167,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4956 through 4956.
def bundle15 : Bundle :=
  ⟨(![1,2,4,6,10],true,5), ⟨61170,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨30,[(863,false),(61170,false),(62333,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4957 through 4972.
def bundle16 : Bundle :=
  ⟨(![1,3,6,10,11],true,2), ⟨61406,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨8,[(841,false),(61406,false)]⟩,
   ⟨9,[(842,false),(61406,false)]⟩,
   ⟨11,[(844,false),(61406,false)]⟩,
   ⟨16,[(849,false),(61406,false)]⟩,
   ⟨18,[(851,false),(61406,false)]⟩,
   ⟨24,[(857,false),(61406,false)]⟩,
   ⟨25,[(858,false),(61406,false)]⟩,
   ⟨26,[(859,false),(61406,false)]⟩,
   ⟨27,[(860,false),(61406,false)]⟩,
   ⟨40,[(873,false),(61406,false)]⟩,
   ⟨41,[(874,false),(61406,false)]⟩,
   ⟨48,[(881,false),(61406,false)]⟩,
   ⟨50,[(883,false),(61406,false)]⟩,
   ⟨51,[(884,false),(61406,false)]⟩,
   ⟨56,[(889,false),(61406,false)]⟩,
   ⟨58,[(891,false),(61406,false)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4973 through 4981.
def bundle17 : Bundle :=
  ⟨(![1,4,6,8,9],false,5), ⟨61473,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨3,[(836,false),(61473,false)]⟩,
   ⟨7,[(840,false),(61473,false)]⟩,
   ⟨11,[(844,false),(61473,false)]⟩,
   ⟨13,[(846,false),(61473,false)]⟩,
   ⟨14,[(847,false),(61473,false)]⟩,
   ⟨15,[(848,false),(61473,false)]⟩,
   ⟨20,[(853,false),(61473,false)]⟩,
   ⟨21,[(854,false),(61473,false)]⟩,
   ⟨22,[(855,false),(61473,false)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4982 through 4982.
def bundle18 : Bundle :=
  ⟨(![2,3,4,5,6],false,1), ⟨61599,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,4,5]⟩]⟩

def rows18 : List Row :=
  [⟨60,[(893,false),(61599,false),(62436,true)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4983 through 4986.
def bundle19 : Bundle :=
  ⟨(![2,3,4,6,11],true,1), ⟨61612,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨49,[(882,false),(61612,false),(62441,true)]⟩,
   ⟨53,[(886,false),(61612,false),(62441,true)]⟩,
   ⟨57,[(890,false),(61612,false),(62441,true)]⟩,
   ⟨60,[(893,false),(61612,false),(62441,true)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4987 through 4989.
def bundle20 : Bundle :=
  ⟨(![2,3,4,10,11],true,1), ⟨61618,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62308,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62197,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨49,[(882,false),(61618,false),(62308,false)]⟩,
   ⟨53,[(886,false),(61618,false),(62308,false)]⟩,
   ⟨57,[(890,false),(61618,false),(62308,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4990 through 4992.
def bundle21 : Bundle :=
  ⟨(![2,3,6,10,11],false,1), ⟨61665,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62208,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,3,4,5,2]⟩,⟨62448,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows21 : List Row :=
  [⟨49,[(882,false),(61665,false)]⟩,
   ⟨53,[(886,false),(61665,false)]⟩,
   ⟨57,[(890,false),(61665,false)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

-- Optional core positions 4993 through 4993.
def bundle22 : Bundle :=
  ⟨(![2,3,9,10,11],true,1), ⟨61680,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62331,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62214,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows22 : List Row :=
  [⟨57,[(890,false),(61680,false),(62331,false)]⟩]

theorem verified22 : checked key table bundle22 = true := by decide +kernel

theorem accepts22 : rows22.all (accepts bundle22) = true := by decide +kernel

theorem decoded22 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows22, Satisfied v w :=
  group diag fit bound active verified22 accepts22

-- Optional core positions 4994 through 4996.
def bundle23 : Bundle :=
  ⟨(![4,5,6,7,8],false,3), ⟨61969,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62463,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows23 : List Row :=
  [⟨23,[(856,false),(61969,false)]⟩,
   ⟨39,[(872,false),(61969,false)]⟩,
   ⟨52,[(885,false),(61969,false)]⟩]

theorem verified23 : checked key table bundle23 = true := by decide +kernel

theorem accepts23 : rows23.all (accepts bundle23) = true := by decide +kernel

theorem decoded23 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows23, Satisfied v w :=
  group diag fit bound active verified23 accepts23

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17, ``decoded18, ``decoded19, ``decoded20, ``decoded21, ``decoded22, ``decoded23] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1725

-- cert29 section WallGroups1725
-- Generated by generate.py from 1725 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1725

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1725
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1725 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17) ++ rows18) ++ rows19) ++ rows20) ++ rows21) ++ rows22) ++ rows23)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1725.free] at h
  exact active s h

theorem rows_length : rows.length = 149 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1725

-- cert29 section MinorProducts1725
-- Generated by generate.py from 1725 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,373 product atoms used by the optional
point-1725 core. A second packed table selects 1,379 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1725
open Maths.Counterexample
open MinorDictionary1725 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 98339 then
    if x < 91622 then
      if x < 70173 then
        if x < 65092 then
          0xf28bed060fe43f290ecdc0fb020000ecb50fb00f29eecb60faff0000ecdb0faf1f28eecdc0faee0000ecb50faedf29cecb60faeaf290f2d80fac4000000000fac30000f2c60fac0f29e00000fabff29ceca50f9140000eca60f913f28eeca60f7b00000eca50f7af0000ec6e0f749f290ec6d0f746f29eec620f7450000ec610f7420000ec6e0f728f28dec6d0f7270000ec660f555f28fec650f552f29eec560f4e50000ec550f4e20000ec650f4d4f28bec660f4d30000f28c0f4c8f29e00000f4c70000ec570f49cf28cec580f49b
        else
          0xee1f1121a0000ed7f105f9f28fed80105f60000ed7f105e8f28ded80105e7f28ced91104850000ed9210482f28df310104750000000010472f29eed3b100a10000ed3c1009e0000ec681009df2f3ec671009af28ded40100150000ed3f10012f290ed3c0ffa40000ed3b0ffa3f2f3ec5c0ffa00000ec5b0ff9f0000ed390feecf28bed3a0feebf2f3f28c0fee0000000000fedff290ecef0fe880000ecf00fe870000ecd30fe84f29eecd40fe83f290f2e10fe60000000000fe5f0000f2d50fe5cf29e00000fe5b0000ed050fe44
      else
        if x < 80271 then
          0xf35fed43138e40000ed44138e3f28ef0a1138dc0000f0a2138db000000001378df2f3f3621378a0000f01413024f28df01313023f29defb812f650000efb712f620000ecfd12f61f35fecfe12f5ef28cf01312bdd0000efa012bd8f29def9f12bd7f35fecef12bd40000ecf012bd3f28cef1711cfd0000ef1811cfaf29deec211cf70000ec8511cf5f35fec8611cf2f28feedd118ac0000eede118abf3600000113840000f28c11383f28fee54113480000ee53113470000edd011344f2bcedcf11343f28cee731121ff29dee201121d
        else
          0x182f28b165e500020000165e20000f1db15f30f29df1dc15f2ff35fee6915f2c0000ee6a15f2b0000f19614e95f28ff19514e92f2bcf0bd14e910000f0be14e8e0000f1261493cf28df1251493bf28cf1491483b0000edb714839f35fedb8148360000f1161468df28ff1151468af29ef0a813de90000f0a713de60000eeeb13de5f2f3eeec13de2f28df0b113c4d0000f0b213c4a0000f0bb13ab0f28cf0bc13aaff35fed5113aac0000ed5213aabf290f0a613996f2f3eeb7139940000eeb813993f360ed4b139900000ed4c1398f
    else
      if x < 95022 then
        if x < 92078 then
          0x6f290167a401860000167a30208f28f167950088000016792021ff28e16791009f00001678e0202f28f1678d008200001678a0219f28e167890099000016786022900001678500a9f28d1678201fcf28f16781007c00001677e0213f28e1677d009300001677a0070f28f1677001f000001676f0010f28f16710019000001670f0004f28f16704018400001670300010000166e40181f28d166e300c5f28c166840245000016683018bf28c16609000bf28c16608018b000016607000b0000166060188f28b165e900080000165e6
        else
          0x7c0000172f801fcf29a172f700930000172f40213f298172f301e40000172d50064f29a172d201e2f296172a900620000172a60061f292172a401e10000172a30059000016c1001d9f29616c0f0088000016c0c0208f29516c0b009f000016c08021ff29416c07022ef290168b500ae0000168b202bcf28f168b1013c0000168ae02d3f28e168ad01530000168aa01f2f290168510072f2901685001f200001684f007200001684e01e6f2901684500660000168420192f290167b10012f290167b001920000167af00120000167ae
      else
        if x < 96006 then
          0x185f29d177050005f29d177040185000017703000500001770202bcf29b176b9013c0000176b602d3f299176b501530000176b2012100001766402a1f29317663006600001752401e6f29017523013c00001743802bcf29a17437015300001743402d3f2981743302b00000174250130f29a1742202d2f29617421015200001741e02a4000017415012400001741402a4f29a174130124f29a174120122f296173e802a20000173e702a1f292173e501210000173e2025100001733500d1f28c173320242f2961733100c200001732e
        else
          0x222f29e1782900a20000178260281f29d17825010100001782201f2f29e177d900720000177d60251f29d177d500d10000177d201e6f29e177c900660000177c60245f29d177c500c50000177c201c8f29e177a1004800001779e0198f29e17771001800001776e0192f29e1776d001200001776a0053f29d1775001d300001774f009900001774c0219f29c1774b0041f29d1773c01c100001773b0035f29d1773401b50000177330197f29d17711001700001770e0191f29d1770d001100001770a018bf29d17709000b000017706
  else
    if x < 123141 then
      if x < 101879 then
        if x < 100548 then
          0x1e40000188c301bdf2a8188a9003d0000188a601b1f2a8188a500310000188a20010f28f18870019000001886f0113f2a6182c802930000182c701590000182c402d9f2a4182c3010df2a6182c0028d0000182bf01530000182bc02d3f2a4182bb00fbf2a6182a8027b0000182a700f5f2a6182a402750000182a30245f2a61826500c500001826200f90000182500279f2a41824f0248f2a21822900c80000182260242f2a21822500c2000018222018c0000180e9000cf29e180e60066f2a6180260124f28c1802402a4000018023
        else
          0x185f29e18c690005000018c660004f29018c64021ff2ab18b19009f000018b160219f2ab18b150099000018b120229000018b1100a9f2a918b0e0213f2ab18b0d0093000018b0a009d000018b08021df2a918b070063f2ab18aec01e3000018aeb01e1000018ae50061000018ae401e1f2a918ae30061f2a918ae20185f29d18a650005000018a620222000018a3100a2000018a300222f2ad18a2f00a2f2ad18a2e00720000189dc01f2f2ad189db0130f28f189d802b00000189d701b60000189850036f2ad189820064f28f188c4
      else
        if x < 114928 then
          0x18ff28e1c0ef02b600001b8d10136f2bc1b8ce02b000001b8cd0130f2bc1b8ca02a400001b8c50124f2bc1b8c2020e00001b8a1008ef2bc1b89e01f600001b8910076f2bc1b88e01ea00001b889006af2bc1b886018a00001b869000af2bc1b866018400001b8650004f2bc1b86202d1f2b61b835015100001b83202a300001b8150123f2bb1b812015100001b5b402d1f2b51b5b30272f2ba1b53900f200001b5360153ec951b3420211f2b41b1f5009100001b1f200d1f29e18dfc0251000018dfb00d0f29018df80250000018df7
        else
          0x3ff29a1e10201b2f2d11e101003200001e0fe02b9f2cb1e005013900001e00202bcf2d31ddc5013c00001ddc2013900001dd8402b9f2ca1dd83007a00001dc4801faf2cf1dc4700a200001c5980222f2c71c597010100001c5940281f2c61c593015f00001c59002dff28f1c58f005900001c41401d9f2c61c413009f00001c410021ff2c41c40f022ef2c51c2c100ae00001c2be02bcf2c41c2bd013c00001c2ba01fef2c51c26d007e00001c26a01fcf2c41c18d007c00001c18a007900001c15c01f9f2c21c15b000f00001c0f0
    else
      if x < 130748 then
        if x < 125427 then
          0x5f00001e9e001dff2d81e9df005300001e9d801d3f2d81e9d701cd00001e9d5004df2d81e9d201c700001e9d10047f2d81e9ce004100001e9cc01c1f2d81e9cb01bb00001e9c9003b00001e9c801bbf2d81e9c7003bf2d81e9c601b500001e9c5003500001e9c401b5f2d81e9c30035f2d81e9c202b600001e7d10136f2d51e7ce00aef2d51e3b6015300001e3b402d3f2d31e3b300ae00001e1f8022ef2c61e1f7009300001e1f40213f2d31e1f301c200001e10d0042f2c61e10a01c100001e1090041f2c01e10601bf00001e105
        else
          0x2d300001febb0096f2e11fe960153f2a51fe9402d300001fe9300e000001fb400260f2dc1fb3f00da00001fb3c025af2dc1fb3b00ae00001eac8022ef2d91eac7010d00001eac4028df2d81eac300a200001eab80222f2d91eab7010100001eab40281f2d81eab3007200001ea6401f2f2d91ea6300d100001ea600251f2d81ea5f0130f2bc1ea5c02b000001ea5b005a00001ea3c01daf2d91ea3b004800001ea3001c8f2d91ea2f004200001ea2c01c2f2d91ea2b001200001e9f80192f2d91e9f700d0f2bc1e9f4025000001e9f3
      else
        if x < 134059 then
          0xa9000020b1c0229f2e220b1b007c000020aec01fcf2c420aeb0049000020abc01c9f2e220abb0113f2e1200d002930000200cf010df2e1200cc028d0000200cb0275f2e1200b500f50000200b20278f2de2005900f80000200560272f2de2005500f2000020052025600002003900d6f2c1200360248f2de2003500c8000020032025000002003100d0f2c12002e0242f2de2002d00c200002002a024a00002002900caf2c12002600b40000200080234f2d9200070053f2e12000401d300002000300aef2e11febe0153f2df1febc
        else
          0xcff2ad21500024f0000214ff00baed0621358023aed0521357022900002121d00a900002121c0229f2e52121b00a9f2e52121a009d000021218021df2e521217021100002121500910000212140211f2e5212130091f2e5212120070f2c6211f001f00000211ef0047f2d8211c801c70000211c7003d0000211c401bdf2e5211c301c1f2d8211c10041f2d8211c001c10000211bf00410000211be0235f2e320d2100b5000020d1e021ff2ab20d11009f000020d0e0213f2ab20d050093000020d02004ef2e720bac01ce000020bab

private def productPage1 (x : Nat) : Nat :=
  if x < 186713 then
    if x < 156984 then
      if x < 150290 then
        if x < 149301 then
          0x15300002473201690000244d402e9f2ee244d3013c00002449402bcf2d42449302e9f2ed24255016900002425202bcf2d324215013c000024212022af2f12411900aa00002411600aeed2923b3e0153000023b3c02d3f2f123b3b021f000023981009ff2b92397e01fc000023951007cf2d12394e01e300002394d0063f2f12394a01f000002393d0070f2d12393a01ef000023939006ff2b92393601e40000239290064f2d12392601e30000239250063f2b92392200d1f2d921508025100002150700d0f2c7215040250000021503
        else
          0x59000024adc01d9f2f424adb0047000024ac801c7f2f424ac701c1000024ac50041000024ac401c1f2f424ac30041f2f424ac20029000024aac01a9f2f424aab0011000024a940191f2f424a9301d0f28b24a810050000024a7e01caf28b24a7d004a000024a7a00c0000024a600240f2f324a5f0222000024a4d00a2f2f324a4a021c000024a49009cf2f324a460216f2f324a4301ecf2f324a27016aed29249d802eaed2a249d701690000249d402e9f2f0249d300aeed06248c202e9f2ef24755016900002475202d3f2bb24735
      else
        if x < 153270 then
          0x880000250140208f2f925013009f000025010021ff2f82500f011f000024de0029ff2f524ddf0281000024dcd0101f2f524dca0269000024dbd00e9f2f524dba0251000024dad00d1f2f524daa024b000024da900cbf2f524da60245000024da500c5f2f524da20299000024b5d0119000024b5c0299f2f424b5b0119f2f424b5a0287000024b490107000024b480287f2f424b470107f2f424b460281000024b450101f2f424b420269000024b2d00e9f2f424b2a0251000024b1500d1000024b140251f2f424b1300d1f2f424b12
        else
          0x1f2f2fa265370072f2fa2653600120000264780192f2fa26477013c00002643c02bcf3032643b015300002643802d3f30126437016a00002643402eaf2962643302b00000264290130f30326426025100002633900d1f2f42633600880000263140208f30326313009f000026310021ff3012630f007c0000262fc01fcf303262fb00930000262f80213f301262f700aa0000262f4022af296262f300620000262a401e2f296262a300110000261f80191f2f4261f702510000256bd00d1f2f3256ba0242f2fa256b900c20000256b6
    else
      if x < 169641 then
        if x < 163539 then
          0x18000027e780198f30927e770012000027e740192f30927e73007200002715801f2f3092715700d10000271540251f3082715301bb0000270b9003bf308270b600170000270900197f3082708f02a4f30627025012400002702202a1000027005012100002700402a1f300270030121f3002700200d1f2f526f700251000026f6f0006f2fd26de80186000026de70005f2f526de40185000026de30130f304266a802b00000266a70250f3042662900d000002662600c20000265e40242f297265e301f20000265390072000026538
        else
          0x3d0000296a6014e00002896002cef3122895f016500002895c02e5f3112895b017000002895802f0f3102895702aaf2f5288cf02a80000288cd0128f2a6288ca0107f3102803802870000280370281f3102803501010000280320251f31027ff500d1f31027ff40251000027ff300d1000027ff20245f31027fe900c5000027fe602a2000027fe50122f2a227fe200ff000027fdc027ff30e27fdb00c8000027fa80248f2a227fa700c2000027fa40242f2a227fa3005a000027ed801daf30927ed7003f000027ed401bff30e27ed3
      else
        if x < 183542 then
          0x27df3222ccc100fd00002ccbe0272f2ba2ccb500f200002ccb20222f31c2cc2900a2f31c2cc28022200002cc2700a200002cc260153edb82cac802eaf2b92cac5016a00002cac2015d00002cac002ddf3212cabf02b000002ca79013000002ca7802b0f3032ca770130f3032ca76021fedb82c999009fedb72c9960212f2b92c975009200002c9720191f30f2c885001100002c882019000002c8810010f3032c87e0130f3252bf2802b000002bf2702d2f3232bf2500a2ed9129a2e021ff31a29919009f00002991601bdf314296a9
        else
          0x2b000002d9110130f3062d90e02a400002d9050124f3062d9020107f3122d8d8028700002d8d700fd00002d8d4027df3252d8d30101f3122d8d0028100002d8cf009cf31e2d82c021c00002d82b009100002d8280211f3252d8270036f31e2d76801b600002d7670035f3122d76401b500002d76302ddf3232cfbf02adf3232cf8f0299f3102cf75011900002cf72027ff3262cf7100ff00002cf6e0251f3102cef900d1f3102cef8025100002cef700d100002cef602b0f3042ccf90130f3042ccf802b000002ccf7013000002ccf6
  else
    if x < 240390 then
      if x < 238262 then
        if x < 214489 then
          0xf80000345d600d6f32c345b802560000345b7023af34d3445900ba00003445602df000034455015ff34b344520299f34c3415d011900003415a015ff34332a5402df000032a53016af34232a4e0153f34332a4002d3000032a3f016af2d532a3a0136f342320d002b60000320cf0222f34231ca5015ff30331ca002df000031c9f023af33531b1500ba000031b12021ff34031b11009f000031b0e0028f3332f03801a800002f0370165edc72d96002e5edc82d95f0165edc82d95e017500002d95c02f5f3252d95b02dfedc72d959
        else
          0x17500003a26002f5f35d3a25f02bc00003a22d013cf3433a22a02a400003a2090124f3433a20602a3edc83a2050123edc73a2020101f34d39f5800a900003671c0229f3503671b00ae00003664c022ef3573664b01ce0000365ad004ef357365aa016500003506002e5f34e3505f0165f34e3505e017000003505c02f0f34d3505b02d30000350290153f3123502602d20000350250152f2e135022011900003465c0299f34d3465b00d10000346000251f34d345ff00d1f34d345fe0130f32c345fc02b00000345fb0278f2de345d9
      else
        if x < 239943 then
          0x121f28c3a942022e00003a881022ef35f3a87f00aef35f3a87e022900003a87d00a9f28c3a87a021600003a8590096f35f3a856021100003a8550091f28c3a852021cf3603a3a1009c00003a39e027bf35f3a39d00fb00003a39a01f8f3603a369007800003a3660257f35f3a36500d700003a36202a800003a3610128f35e3a35e01ecf3603a351006c00003a34e024bf35f3a34d00cb00003a34a019ef3603a2fd001e00003a2fa01d3f35f3a2d10053f35f3a2d001d300003a2cf005300003a2ce01bbf35f3a2b9003b00003a2b6
        else
          0x245f3643ab0500c500003ab02022800003a9b900a8f3643a9b602d8f3633a9b5015800003a9b202dd00003a9b1015df3623a9ae009c00003a9a0021cf3643a99f0151f3623a99a021000003a9910090f3643a98e02c0f3633a98d014000003a98a02c500003a9890145f3623a986008400003a9780204f3643a9770139f3623a972007800003a96801f8f3643a9670128f3633a96402a800003a963012df3623a95e006c00003a95001ecf3643a94f012100003a94c02a1f3623a94b0121f3623a94a006600003a94801e6f3643a947
    else
      if x < 247832 then
        if x < 241065 then
          0x15300003ada602e9f28d3ada5016900003ada20216f3683ad7d009600003ad7a02a4f3673ad79012400003ad7602d1f28d3ad75015100003ad7201f8f3683ad41007800003ad3e02a800003ad3d0128f3653ad3a000cf3683ac6c018c00003ac6b0202f3673ac45008200003ac420219f3663ac41009900003ac3e01e4f3673ac19006400003ac160211f28d3ac15009100003ac12000af3673ab9c018a00003ab9b0001f28d3ab64027bf3643ab3900fb00003ab360263f3643ab2100e300003ab1e024bf3643ab0900cb00003ab06
        else
          0x2a4f3773c817015100003c81402d1f2933c81302bcf3763c5bd013c00003c5ba02d3f3743c5b9015300003c5b602e9f2923c5b5016900003c5b202a4f3763c599012400003c59602d1f2923c595015100003c59202a800003c5710128f3733c56e006af3763c45c01ea00003c45b000bf3623c36c018b00003c36b006ceeb43b7c801eceeb33b7c701fcf36f3b6c1007c00003b6be0213f36d3b6bd009300003b6ba01e2f36b3b685006200003b682022ef3683adb100ae00003adae02bcf3673adad013c00003adaa02d3f3663ada9
      else
        if x < 258020 then
          0x184f3613efe301c1f37d3e13d004100003e13a01b5f37d3e135003500003e1320197f37d3e111001700003e10e018bf37d3e109000b00003e106019500003e0f10015f37c3e0ee013c00003e0c002bcf37b3e0bf015300003e0bc02d3f37a3e0bb012a00003e0a802aaf37b3e0a702a400003e0a5012400003e0a402a4f37b3e0a30124f37b3e0a20096eeb43df880216eeb33df87006400003df8401e4f37b3df83013c00003c83c02bcf3773c83b015300003c83802d3f3753c837016900003c83402e9f2933c833012400003c818
        else
          0x75f39741c2e0200f39541c2d0080000041c2a01e9000041c1d0069f39741c1a01e8f39541c110068000041c0e01e2f39541c0d0062000041c0a01ed000041c09006df2a941c06021cf39941b1d009cf39941b1c021c000041b1b009c000041b1a0216f39941b190096000041b1602d1f2a841b150151000041b12003cf39941a5c01bc000041a5b006a00004196c01eaf3674196b003800004194001b8f3944193f01b1f2a841935003100004193201840000418e90004f367418e60181f2a8418e500010000418e2000400003efe4

private def productPage2 (x : Nat) : Nat :=
  if x < 373192 then
    if x < 304052 then
      if x < 285032 then
        0x2a4000045967012100004596402a1f2b44596300cb0000458b4024bf38d458b300caf376458b0024a0000458af00c50000458ac0245f38d458ab00c4f376458a802440000458a700c10000458a40241f2b4458a30218f39f45881009800004587e00910000458740211f2b44587300920000437c40212f39c437c301eaf36f43789006a000043786003b00004374801bbf385437470099000041c4c0219f39741c4b0093000041c480213f39741c4700a9000041c440229f2a941c430091000041c340211f2a941c3301f5000041c31
      else
        0x2e9f2c24a3b3007e00004a35801fef3b44a357013900004a35402b9f2c24a353007c00004a24801fcf3b34a24700a900004a2440229f2c24a24301f8f3b049b690078000049b6602a8000049b650128f3ae49b6202adf3ab49b61012d000049b5e0244000047e2500c4f3a147e2202a4f37b47d850124000047d8200fb000047d48027bf39247d470153000045ec802d3f3a045ec70169000045ec402e9f2b645ec302a9000045e9d0129f3a045e9a02a1000045e850121f2b645e8201510000459b402d1f2b4459b30124f37645968
    else
      if x < 329529 then
        0x3b0000507360216f3c94fba9009600004fba60275f3c84fba500f500004fba201e0f3c94fb41006000004fb3e01dff3c84fae1005f00004fade019600004fa710016f3a14fa6e02bcf3c54f54d013c00004f54a013c00004d44802bcf3c24d447016900004d44402e9f2cb4d44302bcf3c14d1c9013c00004d1c602e9f2ca4d1c5016900004d1c20082f3c14d08c020200004d08b003b00004b32001bbf3bc4b31f009100004b31c0211f3b34b31b00ae00004a3bc022ef3b44a3bb013c00004a3b802bcf3b34a3b7016900004a3b4
      else
        if x < 350924 then
          0x212f3de55acb009df2e555ac8021d000055ac70211f2e555ac50091000055ac20076f3b555aa001f6000055a9f0068000055a9c01e8f3de55a9b0047f3c855a6001c7000055a5f0038000055a5c01b8f3de55a5b01bbf3c855a4d003b000055a4a0200f3dc554b100800000554ae022ef3e0553c900ae0000553c602e9f2e2553c501690000553c20054f3e05530c01d400005530b0256000052a3900d6f3ac52a360248f3d552a3500c8000052a3200dd00005258c025df3d75258b00e00000525400260f3d35253f01bbf3cf50739
        else
          0x24bf3e75b1b900cb00005b1b602a800005b1b50128f3605b1b20121f3e45b1b00240f3e65ae6100c000005ae5e029ff3e55ae5d011f00005ae5a0059f3e55ad5c01d900005ad5b0041f3e55ad4401c100005ad430011f3e55ad14019100005ad130169000059bd402e9f2f059bd3027b000059b4d00fbf3d859b4a0230f3e1572e100b00000572de022af3e1572dd00aa0000572da007c0000572ac01fcf3bc572ab0053f3cf5727001d300005726f0229f2e555ad500a9000055ad20098000055ad00218f3de55acf0092000055acc
  else
    if x < 388740 then
      if x < 375804 then
        0x2adf3e95bbfb012df3e95bbfa0128f3645bbf002a800005bbef012100005bbec02a1f3e95bbeb0121f3e95bbea011f00005b9e0029ff3ea5b9df028100005b9c50101f3ea5b9c2026900005b9ad00e9f3ea5b9aa025100005b99500d1f3ea5b9920240f3ea5b86100c000005b85e02f5f3e85b85d017500005b85a003800005b27801b8f3615b277003200005b27401b2f3615b273000800005b2680188f3615b267000200005b2640182f3615b2630257f3e75b1d100d700005b1ce02a800005b1cd0128f3e65b1ca012df3e45b1c8
      else
        if x < 379778 then
          0x240f3ed5bee100c000005bede02cef3ec5bedd014e00005beda02e5f3eb5bed9016500005bed60076f3ec5bd3001f600005bd2f02eaf3645bc49016a00005bc4602e900005bc4502e9f2f55bc430169f2f55bc4202d8f3ea5bc41015800005bc3e02dd00005bc3d015df3e95bc3a0152f3ea5bc3802dd00005bc35015df2f55bc3202d2f3645bc290152f3645bc28015200005bc2602d100005bc2502d1f2f55bc230151f2f55bc22013af3ea5bc1802c500005bc150145f2f55bc120128f3ea5bc0002a800005bbff012d00005bbfc
        else
          0x2a100005ee8300cbf3e95edec024b00005edeb006cf3f05ed4c01ec00005ed4b000cf3f05ec74018c00005ec73018bf3e95ec71000bf3e95ec70018b00005ec6f02cef3fa5e561014e00005e55e02e5f3f85e55d016500005e55a014e00005e2e002cef3f95e2df016500005e2dc02e5f3f75e2db01f600005e1710076f3f95e16e01ed00005e131006df2fe5e12e008e00005cbe0020ef3f35cbdf00a500005cbdc0225f3f15cbdb008800005cbd80208f3f35cbd7009f00005cbd4021ff3f15cbd301e2f36b5cb85006200005cb82
    else
      if x < 411664 then
        0x1ed00006480f01e8f3956480d006800006480a01dff40064801005f0000647fe01c5f413647fd00450000647fa0245f40e6266900c500006266602a20000626650122f38a626620197f40060091001700006008e0191f4006008d001100006008a016af37b6004802e90000600450169f30660042013600005fb3802b6f3fe5fb37025100005fa7500d1f3ea5fa7200c000005f6600240f3fe5f65f0175f3f95f65a022200005f4f100a2f3f35f4ee021d00005f4ed009df3035f4ea02b6f3fc5eeb9013600005eeb60121f3005ee84
      else
        if x < 459856 then
          0x20500007044f0240f42a6d3e100c000006d3de02cef4296d3dd014e00006d3da01650000689e002e5f418689df02ad000068991012df3236898e027df322686c100fd0000686be00a80000686300228f4156862f004800006857001c8f4156856f00d70000683d00257f40d683cf00d6f3f9683cc02560000683cb021d000068381009df3216837e009800006837c0218f39f6837b01c70000682f10047f40d682ee0212f39c665c500920000665c201f0f3f36659500700000665920075f4136483001f500006482f006df31564810
        else
          0xfffff00000000fffff00000000fffff0148f4377b0bc02c800007b0bb02c200007ae350142f4367ae32015df35c7abd002dd00007abcf0107f4447ab60028700007ab5f023500007a32100b5f3597a31e022af3e17925d00aa00007925a01f0f43079221007000007921e01eff1497921d006ff14a7921a00b5f35277fe00235000077fdf009df35277fd0021d000077fcf01dff43a77f81005f000077f7e0240f447778e100c00000778de014e00007086002cef4347085f02cef433705e1014e0000705de0085f33a70450

private def productPage (x : Nat) : Nat :=
  if x < 136451 then
    productPage0 x
  else
    if x < 269361 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1da917f750ed3cbfb8076985fdbc3b462fcc51da197e608ecf4bf28076745f93a3b342fb981d9897dcb0ecb8bee3476565f7123b252fb201d9117d8e8ec7cbec5476385f6223b162facd1d8997d648ec34bc42076145e2023b072f0fd1d809786a0ebf8bc32875f65e1903af82f0be1d79178260ebbcbc12475d85e0823ae92f03d1d719759e0eb80bace875ae5ce203ad42e70e1d67172ee0eb2cb974875905cb9e3ac52e5c71d5f972bc8eaf0b95d4756c5c0003ab32dff61d5696f578eaa8b7a9c75485bcfa3aa12de791d4d96f2c8ea60b795475245bbaa3a8f2ddd1
        else
          0x1e169d5568f0a8eaaa87848755283c213aa921e0c1d3538f054e9a787818720da3c09390691e019c7178f000e389c77fa71c483bfa38e1a1dfa1c1cc8efc4e0e2477dc7070a3beb3837c1df41c1bd0ef7cd5bdc77b86adde3bd9356e71deb1ab700ef4cd5b58779a694083bca34a021ddf19d460eeeccea28776a673b03bb2339d61dd799ce68eeb0ce724774c66cbe3ba3336581dd019b278ee68c47b0772e623c43b91311b91dc7188da8ee14c363c770461b0e3b7c30d5f1dbc986ab0edccc078c76e0603b63b6d301d81db5180e70ed78c00fc76b66006e3b552feec
      else
        if x < 3 then
          0x1e8d21b268f4510d4c47a2286a5a3d0b4350d1e8421a848f3e50d2b079ec869543cf3434a91e76a19c68f3a90ce2479c2864383cde432191e6da190a8f3610c848797a863783cba431b21e5a218d80f2c50c698795083b223ca541d8d1e5120ec28f27d0760879327d7803c963ebb61e499f5d98f240faeac790e7b76a3c843dbb11e3f1ec598f1ecf62b078f07b1443c723d3a81e379e9cf0f198ee6ec78c6773663c603b9b01e2e9dcd30f15ced39c78a8769be3c4e3b0111e259d8070f120ec010788a760043c3f3acc41e1e1d65e0f0e4eb2e8786c759603c333acae
        else
          0x1ef4a2c6e0f799163687bc08b0fe3ddd458771eea22bfe0f74515fc87b968afda3dc8457e91ee1222180f6fd110b87b78888483db9444221edb2220c0f6cd110587b54874403da743a161ed221d0a0f6850e8287b3c874103d9b439fe1ec921c7a0f63d0e3c47b18871da3d89438ea1ec1a1c680f6010e3187ae886e283d71437111eb721b880f5ad0dc347ad086e143d5f436ed1eae21b748f54d0db007aa086d6c3d4d436b41ea521b550f5110daa07a8286d3c3d3e4369c1e9da1b490f4e10da3c7a6a86d0e3d2c436841e94a1b3d0f4990d9e07a4686cdc3d1d43651
    else
      if x < 6 then
        if x < 5 then
          0x1f66a32f88fb29197b47d8e8cbc83ec4465e21f5f232da8faed196c47d6a8cb3a3eb2465991f562329a0faa5194a87d468ca503ea04651e1f4d2328e0fa5d194487d1c8ca203e8b4650c1f44232848fa15194187cd48c8583e67464221f32232100f985190587cb68c6583e584632a1f2922fb60f93d17da87c8c8b9503e4345ca61f2022e4e0f8f5172687c6e8b8de3e3445c671f18a2e320f8b9171687c4a8b87e3e2245c3c1f0fa2e1d0f871170dc7c2c8b7723e1345bb51f06a2dd80f82916e987c028b33e3dfe459971efda2cca0f7e1166287bde8b1d03dec458e6
        else
          0x1fd2a4cf90fe59267c07f26933cc3f8d499511fc524ca68fe11221647f02910aa3f7e4884c1fbda44250fdd5221047ee49107a3f6f488341fb6244190fd9921fe47ec690fea3f5d487ed1fad243f48fd5121cc07ea290e4c3f4b486f01fa4243770fd09219f07e7e90ce43f39486701f9b243330fca920aec7e4e905663f21480741f8f240368fc6d201a47e2a8d0f83f12468721f87a34380fc311a1987e0c8cf183f03467821f80233c00fbf519dd87dee8ceb83ef4467521f78a33a80fbb919d187dd08cdc83ee5466da1f6fa332a0fb71199287dac8cc903ed34663e
      else
        if x < 7 then
          0x20432944b102014a0fc80faa506e40775211c203a2908d101b947eb080d6a3f444065519c8202fa8af0101714575880ac953ea40534a9f12028254f4901352a794808e94a7840444a5322020a5297100e128530806a94284402f4a14020162509b100a5284cc804c9425640204a128200ea508f1005d2846080289422c400e4a0c52005a50608ffe5282bc7fec941583ff34a0aa1ff8250538ffa927cc07fce93e4c3fde49e931feda4f480ff6127a387faa93d163fcc49d941fe4a4ec90ff19276247f8693b0a3fbd49c8f1fdd24e438fed1269347f62934923fa8499fc
        else
          0x20ca2d17d10639680408316b400c41855995020c12cca3105f16623082f2b31144173594d820b82ca6b105a95432082ceaa18c4164550bc20b0aa85d10579542c082b6aa15c415554c3c20a92a61d1053d530c08298a985c41465484420a1aa41d10501520e0827aa905c413754748209a2a39f104ad512a08250a893c412254414208faa2091044150b40821aa859c410752a73208229535103f94a99c81f6a54be40f552a4f207929523903394a78c8196a53b640c5529b32061294d5902f14a66c8172a532640a75293b205229499902794a4bc8136a524e4089528a0
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x213c2df8a909d56fc4484deb7d68426c5beb221332df481098d6fa3884bab7d08425a5be82212a2def4109456f798849cb7bba424b5bdd92122aded0109096f6788478b7b1042395bd862119adebf908c16f5dc8454b7ae642275bd6b21122deb5108796f5908436b7ac442125bd5b2107adeac108316f5588412b7aa642005bd4f20feadea6107e96f52883eeb7a8e41f45bd4620e82dbb9907356dda88388b564841c15ab1c20df2d58d106e1697a0836ab4bcc41b25a5dc20d7ad2ed106a568c9c834cb463e41a35a31b20d02d1899067568c3c8334b460e41975a304
        else
          0x21a0b101a10cf9880c88670c04e243356026d2197b013290cb180984864cc0440432360216218eb008610c69804088628c02004311600f62182b005590c098028c85fec014042fc60096217b3004990bcd8022c85e0c011042ed6007e2173b003d90b91801cc85bcc003042db60016216c3000610b5580024859ebf87842cc5fc352164afe1890b0d7ef108580bf77a42bd5fbb9215baf8e010ad17c6f8855cbe36842ab5f1b221512e02c10a7d701588538b809842995c04a2149ae01410a4170098851ab8038428a5c01a21422df9610a056fca884fcb7e40427b5bf1e
      else
        if x < 11 then
          0x2217355db910adaaebc8850d575644256aba3220fb55bd91071aadcc8832d56de44166ab67220831f8c910358fc548814c7e1a440763f09220231f80910058fbf487f6c741043f863a0621f7b1b2b90fb18d95087d2c6ca443e66364f21f031b2410f758d9188796c6c7e43c86363c21e2b1b1d10f098d8dc8778c6ba243b9635cd21d9b1aac90ec18d554875ac6a9843aa6354a21d0b1aa210e798d5048736c6a7a43986353a21c9313b210e3d89d688712c4e6843866272a21beb138810de989c1886d0c460a43656230121afb10aa10d718854886a6c41884350620c2
        else
          0x22c3b702791611b81308b02dc094457e6e04722bc37002115d5b80088adedbf78456c6dfba22ad36fc21155db7de88aa2dbef0454e6df6e229236f9011485b7c788a36dbdce45186dedf228936f6d9143db7b4c8a12dbd9645036de772254b6ec411299b76188940dbaf8449d6dd7a224bb6d2411245b5800891cdabec44886d5a02242b6acb111fdb39f088f8d9cf444766cdbc2239b66dd111b5b1c0088d4d8dec44646c6402230b631b1116db0d3088b0d868444526b1bc2227b58da11131ac6c8888cd590644436ac7b221eb55f9910e9aafac886ed57ce44346abdf
    else
      if x < 14 then
        if x < 13 then
          0x234039474119f5ca3988cf4e51b84677728da2338b93f6119b9c9fa88cd0e4bd04665725e6232fb821b91971c10bc8cb2e085846567042223283781e11935bc0e88c94de06046476f02e2320b74d0118f9ba6788c70dd2ce46356e95f2317b749b918b1ba4bc8c4cdd20e46236e8ff230eb747d91869ba3cc8c28dd1de46116e8e722f23710b91785b88508bbcdc42445db6e20f22e9370ed9173db87608b98dc3ac45c96e1d322e1b70e791701b871c8b74dc30e45b76e17f22d5b709f916a1b84f08b4adc27445a26e13722ce3704a11665b82488b26dc0b045906e056
        else
          0x23ac3aa0411d55d50188ea4ea7f8474f753fa23a4ba91591d19d488c8e80ea360473d751ae2398ba83811cb9d41988e4aea01e47227500c238fba80511c71d401c8e2ce9ca2471374e4d2386ba4dc91c29d26d48e0ee935a4704749a9237db99fc91be1ccfd48de4e64f846ef732722373398d611b8dcc6a88db4e5f5646d772fa8236a397d311b45cbe8c8d96e5ad046c872d6623613965a11afdcb2c88d78e595046b972ca6235b3964e11acdcb2688d54e58f646a772c732350b94d591a79ca68c8d2ae527846927293a2347b949811a31ca4b88d0ce51e84683728f2
      else
        if x < 15 then
          0x241cc2e2b120ce1664090610b30c482d85983241542cbd920920f5e4904307aea481e83d71240c3e74612049f2d30901ef968448067c3fc2401be1f911fe9e70808feef383c47f479c1423f8bce0911fb9e70208fd6f380c47e579a6f23f13cd3391f7de697c8fb2f015247d6780a523e83c05011f35e02588f88effc047c177fdd23df3bfec91eeddff588f6aeff7847b277fb223d7bbfd791eb1dfe9c8f4ceff2847a377f9223cbbbf7c11e51dfbd88f1cefdd8478b77eea23c2bbe4411e09df2188efeef8f8477c77c7a23bb3bdb411dcdded988edaef6b8476a77b5a
        else
          0x2485c45449242222a14920b114f8490288a7a247e44538923e6229b491e71110a48f0888812476c443c123aa221d891c910c7248e188635246f443169236e218a491ab0de7e48cf86eaf2464c37301231a1b95891870dca848c086e4a245bc3676122d21b3a491630d9ca48ae86ce22451433761227e19ba491390cdca4899866e224484332212236198e8910f0cc40488486616243dc323e121e2191e490eb0c8ea48728647224364302d121a61814090cd0c08c486086040242ec301f1215217dac90a30bed0484e85f662425c2fb1921161732c90850b986483c85c60

private def refPage1 (x : Nat) : Nat :=
  if x < 22 then
    if x < 19 then
      if x < 17 then
        0x2512cf8399288a7c1bc943f3e0cc4a199d314250b4e988928367480094153a3fc4a079d1fd25024e8fe12806747d493fd3a3e249ef9d18c24f64e8c11279a744a493c73a24a49dd9cd0c24ed4e6811275e733fc93a9399ee49ce9c41824e5ce207126c25fbf4935b2fdf249aa97eec24d24bf60926865faf4933d2fd6049989627024cacb13692626557c4930d2abc24983955dd24beca8a0125ea544d892ef2a26849749512a24b746854925ae34294926b11840493288c1e2497c460e124b223050925311824492388c0d248ec45999246a22cac92291161e491188b07
      else
        if x < 18 then
          0x258c57cb792c4abe42c961f5f2064b0caf8ff2584d7c7b92c0ebab9096015d5b44afdaead8257d5756712bd2ba8f095e35d4644aeeaea302575d751312ba2ba88c95cb5d4364adcae9f4256cd74f512b5aba7a095a75d3bc4acdae8f825655747712b06ba1d0957d5d0e04abbae86d255c5743512acaba0b0955f5d0444a9aae720254bd738f12a46b9a1c951d5ccfe4a88ae61b2542d730992a0ab983c94ff5cc0e4a79ade0a2536d1aaa129aa8d54894b7465c84a58a32e22527d1883929328c3fc94753e2404a379f11e251a4f88e128c67c450945d3e2244a289f07b
        else
          0x25f25822012f86c10d897b7605aa4bd8b02d125e95811712f32c06b09793603444bc3b016425e0580ad12edec04709769602244baeb011025d5d808312e72bf4ac97335fa444b96afd2025c9d7e8b12e42bf44c971b5fa164b87afce025c257e6f12e06bf34096f75f9664b78afcaa25bad7e5412dcabf27896df5f9364b6cafc9325b357e3412d8ebf19896c15f8b04b5aafc3825abd7e1b12d52bf0b496a35f8524b4eafc1c25a2d7df812d0abefb8967f5f7c84b3cafbe2259cd7df012ccebef6096615f7ac4b2dafbc8259257cc192c86be5fc963d5f2f64b1baf977
    else
      if x < 20 then
        0x264dda89613262d4488992b6a2404c92b511626465a86613226d4308990d6a1804c83b50b6263eda829931ead412c98e969a2a4c71b4d112635da522131a2d290498c564eb04c5fb2756262cd92221315ac90e898a7648704c50b242e2625591c81311ec8e189883612284c3eb090a261dd8484130e2c23f8986b611f84c32b08f22617d8478130b2c2398984d610f04c23b086e26105843613076c21889835610c04c17b08562608d83e21303ac1ee8981760f6e4c08b07af2601582a292ffec150497f3609a04bf6b04c625f9d826212fc2c12e897d5608984be7b0442
      else
        if x < 21 then
          0x26c162622135ff131089aed897804d73c4bbe26b6e25d0135ab12e589ac9895764d61c4ab326af625581356f12a989a9f79f584d4cbcfaa26a1dd1dc13502e8eb89a75747404d37ba3962698dd19a134bae8ca89a51746384d25ba312268fdd16993472e8b2c9a09744804d01ba23e267f5d11a133eee88c899e5743f04cefba1f62671dd0f793382e87b099bb743d44cdaba1e6266a5cf4c93346e7a54999d73d184ccbb9e8a2662dac5a1330ad62c8997f6b1504cbcb58a6265cdac4e132dad626899616b0904cadb584626555ac1e1329ed60e899436a2704c9eb512e
        else
          0x2727685089392f428349c8ba14084e42d0a02271fe84fc938f3427d49c73a13d84e36d09ea2718684c2138b7425e89c4fa12b84e24d095a270f653a61386f29d289c2b94d384e12ca6922706652ec13827297589c078a9c84e00c54e226fd62a6c137df153589be98a9984df1c54ca26f5e2a4e137a3152689bc58a9264ddfc548b26ee62a4413767151f89ba18a8ae4dcdc544f26e3e2a1a13713150a89b7d8a8504dbbc541e26dc62a0d936d71504c9b598a2b04da9c515526d3628a89368f145389b3b8a2984d9ac514226cbe28a013653144d89b1789e2a4d88c4f11
  else
    if x < 25 then
      if x < 23 then
        0x2787738d293c2f9c6849e0bc32c04f02e195e277ff0caa13bf3865489dedbd6684ef3deb3227786f59413bb77ac989dd5bd6384ee7deb1a2770ef50413b7b7a8189db7bd3f84ed8de9fa27696f36c13b3f79b589d99bcd984ec9de6ca2761ee91e13b03748c89d7bba45e4ebadd227275bee91213ad3748689d57af4de4ea8d7a67274febc4813a735e2189d2daefb04e93d77d62746e8e2c13a2b471589d0fa38984e84d1c4a273f68deb939ef46f3c9ceba371e4e72d1b8727366868e139a7434689cc7a18724e60d0c35272ee86161396b430a89ca9a14384e51d0a1a
      else
        if x < 24 then
          0x27f5007f093f9c03f749fc801fa84fe100fd227ed8079093f6003c749faa01e284fd200f1227e60077413f2403b789f85ffc284fbfffe0a27dcffdae13edbfed489f67ff6a04fb0ffb4627d57fc9293e9ffe4849f31efd564f95f7ea327c97bf5013e3fdfa589f13ee1484f86f70a227c07b7e013df7dbef89ee9e2b584f71f15a227b2f797e13d8bbcbc89ebfde5e04f5cef2e627ab778e213d4fbc6e89e9bde1484f4aef09a279f777a993cefbbd2c9e6bdbfd04f32edfde279673e6c13ca79f3589e4dcf9984f23e7cca278ef3aae13c6b9d5489e2fceaa04f14e7546
        else
          0x286288bae1430845d68a16c22e7050b311736285688b96142a845ca8a14822ae850a11156a284f08ab39426c4557ca13022ab450921152c284788a91142304547ca11222a2e508611512284008592141f442c68a0f421630507710b0e28388840a941b842044a0d020f9a5065107c9282f8839e9417041ce4a0941a6f850470d37a2820868f3940f83477ca0700b14850350589a281782c4c140b016238a04c0b008502305802280e82ba89406815d34a0280210050110107628058083814020041b8a004020c84fff0106227fe0082c93fe4041549fe6020a04ff001046
    else
      if x < 27 then
        if x < 26 then
          0x28d789e41146a44de44a34c26f1a519d134dc28cd09a691465c4d33ca328269965191134c728c589a62146204d2e8a30a2696e5182134af28be09a55145e44d27ca2ec2692e516a1347c28b389a3d145904d1c8a2c2268de515e1346b28ad89a33945544d128a2a42687e514f1343728a309a009450c4cff4a280267e8513d133f2289d099f8144c44cf44a25c2679a512b133c42894099e1144944cf00a23e25b40511c12d9e288b096a79444c4b518a21a25a0e510a12cfe28808965f943f84b2dca1d82524850e91291a28730948c1438c4a438a19c22ed050cb11766
        else
          0x29390f7ab949b078c80a4d23c63c52661e31029300ef699497477b2ca4b43bd8e52571debf29288e6161493873088a48a3971a52421cb89291e0e4e2948e472704a46638fca52301c7e129138e2ae9489071564a44238aaa521e1c551290d8e2a6948546c090a42436034520f1b01829060d807148186a280a4063513c52001a89428fe8d449147dc6914ca3e83489451ee1a39328f58d1c59479458e80a3c42c73c51df1639428ee0b1c91475858e20a3a62c70c51d01637c28e68b1bd1471c58a40a3882c50c51be13ca428dd89e4d146e04f260a36a2791c51b213c8c
      else
        if x < 28 then
          0x29b89cecf14dace72cca6d073956536539caa29af9ca2214d70e50e8a6ac7252053533928e29a69c82814d28e4138a688716e0534138b6e299f1c5b294cece2d84a66a71506533238a7b29961c53a14ca4e29c8a646711a65320388cb298d198a814c5ccc518a62266180530e330b6298296c4894c08b6234a5f85b06252f92d82d297996c1414bc0b6078a5d45b00852e72d7fa297216bfc14b84b5fb8a5b64e67852d827332296a9399794b489cc9ca56e4036852b4201aa2957100d414aac80678a520401b4528d200cf29451006394a047c6a0a4fc3e34c52751ef5f
        else
          0x15071c48d4a832e2462541370a9f2a083854b95029c0dc4a80ee06da54017022129ff3810e94fd5ba58ca7e4dd2b653e96b71829f335b8714f81ad990a7bad6cb453da6b65729ebb5b2794f459fe84a79ccff3a53c867f7129e2b3fb694efd9fa10a778cfcf453b666aa429d9b354d14e7946480a736a323c5395511a429c9288cd14e31433c4a712a19da538347ba429c023dcd14df51ee60a6f48f71c537439da0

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

def db : Database := MinorProducts.database 62538 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1379).map item

theorem count : rows.length = 1379 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 4,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4997,[(62619,false),(60504,true)]) ∧
    item 1 = (4998,[(62620,false)]) ∧
    item 30 = (5039,[(64258,true),(60636,false),(62096,false)]) ∧
    item 64 = (5089,[(70173,false),(62109,true)]) ∧
    item 140 = (5209,[(91908,false),(4,true)]) ∧
    item 1378 = (7177,[(503996,false),(328,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62538 by omega),
    MinorLinks.extend,MinorDictionary1725.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62538 := by
    by_contra! h
    rw [MinorDictionary1725.outside _ (Or.inr (show 62536 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1725

-- cert29 section ProductTrace1725
-- Generated by generate.py from 1725 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1725

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4997. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1725
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1725 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x164058162005701580550150587014c0520144050013c586161404e013404c012c04a161004901205831608581011c04616000450110043010857f010404000fc57e00f803d15f403c00ec57c15ec03a00e457a00e003715e403600d403400cc57815dc57600c803115d403000bc02e00b457400b002b15cc02a00a457200a0027009802515c4024008c0220084570008001f15bc01e007401c15b801b0068019006056d005c016005401415b0013004856b15a80110040569003c00e003400c15a000b00285670024008159800700185650014004159000300085630004000
        else
          0x2a40a816e00a702985b716d85b502940a4028c0a202845b416cc0a0027c5b216c409e027409c026c5b002680990260097025809516bc5ae0250093024809116b4090023c5ac023808d16ac08c022c5aa16a45a8169c08a0224088169808702185a51690085021008302085a316885a1168059f167859d1670081020059b01fc07e166859901f407c01ec07a166007901e007701d8597165807501d059501cc07201c459401c006f164c59201b806d01b006b164406a01a459001a00670198065163c064018c0620184060163805f017858d017405c163058b016c05a1628589
      else
        if x < 3 then
          0x3f85e303f40fc03ec0fa17880f903e00f703d85e103d40f417800f303c85df03c40f017780ef03b80ed03b05dd03ac0ea17700e903a05db039c0e617680e503905d9038c0e217605d703840e0037c0de17585d517505d317485d117405cf03740dc036c0da17380d903605cd035c0d617305cb03540d4034c0d217280d103400cf03385c917200cd03300cb03285c703240c817180c703185c517100c503100c303085c317080c103000bf02f85c102f40bc17005bf02ec0ba16f80b902e05bd02dc0b602d40b402cc0b216f05bb02c40b002bc0ae02b40ac16e85b902ac0aa
        else
          0x1844150053c610053814d183c14c052c60e052814918341481830147051860b0514144050c1421828141050013f182460804f813d181c13c04ec13a04e460604e0137181413604d460404d0133180c602180460017fc13204c413004bc5fe04b812d17f45fc04b012b04a812917ec5fa04a0127049812517e4124048c5f8048812117dc5f6048011f17d45f417cc5f2047811d17c411c046c5f00468119046011717bc1160454114044c5ee044811117b4110043c5ec043810d17ac10c042c5ea042810917a4108041c5e8179c5e604181051794104040c102179010104000ff
    else
      if x < 6 then
        if x < 5 then
          0x658195192c64a0650193064819106406491920647191864519106431908641190063f063c18e18f863d063418c062c63c0628189062018718ec1860614184060c182060418005fc63a05f817d18e417c05ec63805e817918dc17805dc63605d817505d017305c817118d417005bc16e05b463405b016b05a816918cc168059c63218c41660594630059016318bc62e18b462c058816118ac160057c62a057815d18a415c056c628189c6261894624188c6221884620187c61e05681591874158055c61c0558155186c61a1864618185c154054c61605481511854614184c612
        else
          0x19e01e907a067719d81e7079867519d067319c867107941e419c01e3078866f19b81e1078066d19b066b19a81df077866907741dc19a01db076866707641d819981d7075866507541d4199066319881d307481d10740661073c1ce07341cc19801cb072865f07241c8071c1c619781c507101c319741c207041c019701bf06f865b06f41bc196865906ec1ba06e41b819601b706d81b506d065706cc1b206c41b006bc1ae19581ad06b065506ac1aa19501a906a0653069c1a606941a419481a3068865106841a0194019f067864f067419c066c64e0668199193464c0660197
      else
        if x < 7 then
          0x1ad022d1acc22c1ac86b11ac06af1ab86ad1ab06ab1aa86a91aa06a71a986a51a906a31a886a11a8069f1a7869d1a7069b1a686991a606971a5822b08a869508a42281a502271a4c226089469208902231a442220884690088021f1a3c21e087468e087021b1a3421a086468c0860217085868b08542141a2821308482110840689083c20e083420c1a2020b08282090820687081c2060814204080c2021a1820108006851a101ff07f81fd07f068307ec1fa1a086811a0067f19f81f907e01f707d867d07d41f419f01f307c81f107c067b19e81ef07b81ed07b067907ac1ea
        else
          0x9c86ef09c427009bc26e09b426c1bb826b09a86ed09a42681bb0267099826509906eb098c26209842601ba825f09786e9097425c1ba025b09686e709642581b9825709586e509542541b906e31b886e11b806df1b786dd1b706db1b686d91b606d7094c25209442501b586d5093c24e093424c1b5024b09286d309242481b486d11b40247091824509106cf090c2421b3824109006cd1b3023f08f823d08f06cb08ec23a1b2823908e06c91b206c71b186c508dc2361b1023508d06c31b086c11b006bf1af86bd1af06bb1ae86b91ae06b708cc2321ad823108c06b508bc22e
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1c7471c0b102c31c6c71a0b082c10b002bf0af82bd1c642bc0aec2ba1c602b90ae07170adc2b61c587150ad42b40acc2b21c502b10ac02af0ab87130ab42ac1c487111c402ab0aa870f0aa42a81c382a70a982a50a9070d0a8c2a21c302a10a8070b1c287091c207070a7c29e0a7429c1c1829b0a687050a642981c107031c082970a587011c002950a502930a486ff0a442901bf828f0a3828d0a306fd1bf028b0a286fb0a242881be86f90a1c2861be06f70a142840a0c2821bd82810a006f509fc27e09f427c09ec27a1bd06f309e42781bc827709d86f11bc027509d0273
        else
          0x1d3c3120c443101d3830f0c3830d0c3074d0c2c30a1d3074b1d287491d207471d187451d107431d087411d0073f1cf873d1cf03090c203070c183051cec3041ce83030c087390c043001ce02ff0bf82fd0bf07370bec2fa1cd82f90be02f70bd87350bd42f40bcc2f21cd02f11ccc2f01cc82ef0bb82ed0bb07311cc02eb0ba82e90ba072f1cb872d0b9c2e60b942e41cb072b0b8c2e21ca82e10b807291ca02df0b782dd0b707270b6c2da0b647260b602d71c947240b582d50b502d31c8c2d20b447220b402cf1c842ce0b342cc0b2c7200b282c90b2071f0b1c71e0b182c5
      else
        if x < 11 then
          0xd7035b1e1435a0d643580d5c7840d583550d503530d483511e0c7820d4034f0d3834d1e0434c0d2c7801dfc34a0d243480d1c77e0d183451df477c1dec77a1de47780d103431ddc3420d047760d0033f0cf833d1dd433c1dd07731dc833b0ce87711dc076f1db83390ce076d1db03370cd876b1da87691da07670cd43340ccc3320cc47660cc032f0cb832d1d9432c0cac7641d8c32a0ca43280c9c3260c947621d847601d7c3240c8c75e0c883211d743200c7c31e0c7475c0c7031b1d6c75a1d647581d5c7561d547540c683190c607530c5c3160c547520c503131d44750
        else
          0xeec3ba0ee43b81e983b70ed87a50ed43b41e903b30ec87a30ec43b01e883af0eb83ad0eb07a10eac3aa1e803a90ea03a70e983a50e903a30e8879f0e843a00e7c39e0e7439c1e7839b0e683990e6079d0e5c3961e703950e503930e4879b0e443900e3c38e1e6838d0e307990e2c7980e283891e5c3880e1c7961e543860e147940e103831e4c7921e447900e083810e0037f0df837d1e3c37c0dec37a1e383790de03770dd83750dd078d0dcc3720dc478c0dc036f0db836d0db078b1e2836b0da83690da03671e243660d943641e207870d8c3620d843600d7c7860d7835d
    else
      if x < 14 then
        if x < 13 then
          0x103c40e1f4840d10307d1102c40a10244081f4040710187cf1014404100c4021f387cd10044001f303ff0ff87cb0ff43fc0fec3fa1f287c90fe43f80fdc3f61f203f50fd03f30fc87c71f183f10fc07c50fbc3ee1f107c30fb43ec1f083eb0fa87c10fa43e80f9c3e61f007bf1ef83e50f907bd1ef03e30f887bb0f843e01ee83df0f787b90f743dc1ee03db0f687b71ed87b51ed07b31ec87b10f643d80f5c3d61ec07af0f543d41eb87ad1eb03d30f483d10f407ab0f3c3ce0f343cc1ea83cb0f283c90f203c70f187a90f143c40f0c3c21ea03c10f003bf0ef83bd0ef07a7
        else
          0x1fe046911a07f7119c4661fd87f511944641fd07f31fc8463118846111807f1117c45e1fc045d11707ef1fb87ed116c45a1fb045911607eb115c45611544541fa8453114845111407e9113c44e1fa044d113044b11287e71124448111c44611144441f98443110844111007e510fc43e10f443c1f9043b10e843910e043710d87e31f8843510d07e11f8043310c87df10c44301f7842f10b842d10b07dd10ac42a1f7042910a07db109c4261f68425109042310887d91084420107c41e1f6041d107041b106841910607d7105c4161f5841510507d5104c4121f5041110407d3
      else
        if x < 15 then
          0x12e44b820a082712dc4b62098825209082320884b512d04b312c8821208081f207881d20704b112c081b12bc4ae206881920604ad12b081712ac4aa20584a912a04a712984a520544a4128c4a212844a0205049f127849d1270813126c49a20484991260811125c496204080f203880d2030495125080b124c49220284911240809123c48e202048d1230807122c48a20184891220805121c4862010485121048312088031204480200847f11f847d11f080111ec47a11e4478200047711d87ff11d44741ff847311c847111c07fd11bc46e1ff07fb1fe87f911b446c11ac46a
        else
          0x1450513213484c1448511212c84a144050f212450e143450c212050b14285091420847141c50621188451414504211050314088431404500210884113fc4fe13f44fc13ec84013e84f913e04f720fc4f613d44f413cc83e13c84f120f44f013bc83c13b84ed13b04eb20ec4ea13a44e8139c83a13984e520e44e4138c4e213844e0137c83813784dd20dc83613704db13684d91360835135c4d613544d420d04d313484d120cc83220c44d0133c4ce13344cc132c83013284c9132082f20b84c713184c513104c320b482c13084c113004bf12f882b12f44bc20a84bb12e8829

private def selectorPage1 (x : Nat) : Nat :=
  if x < 17 then
    0x220c55e1574882157055b2204880156855921fc87e156055721f45561554554154c87c154855121ec550153c87a153854d21e454c152c87821dc87621d487421cc54a1524872152054721c454615148701510543150854121bc54014fc86e14f853d14f086d14ec53a21b053914e086b14dc53621a853514d053314c886914c453021a052f14b886714b452c219852b14a886514a45282190863149c52621885251490861148c5222180521148051f147885f147451c146c51a217885d217085b2168859216085714645182158517145885521508532148851214084f2138515
  else
    0x22145621584884158055f

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        0x5dd8173405bd016b4059d0160705620150805310148405110140404f10138404d10130404a9812460472011660441810c404210104404088100203f880fa403d900f2403b900ec203a880e82039880e42038880e02037100d84035880d06032d40c92031500c2302f900bc202d980b2402b180a75028d00a030278809b3026480954023d808a502208082601f9007c201e88076401c5406d401a5006630190806040174c05760154805320140c04a601190043300f58038500d4c031400ad80265008900202007100166004cc00f4002d00083001100004
      else
        0xbac82e920b9c82e520b8502dd40b6502d720b5482d320b4482cd40b2502c720b1482c320b0482bd40ae502b540ac502ae30aa902a550a85029d40a65029360a3d028b40a1d028520a0c8281209f50279409d50271409b5026760985825d40965025540945024f209348249409150241408ed8235608c5022d408a5022540885021d4086c82192085502114082d8205607fd81fb407dd01f3407b581e94079501e14077501d94075501d14073c81cd2072c81c92071c81c5206fd81b9606d501b1406ad81a56067d819b4065d01934063d01896060d817d6
    else
      if x < 3 then
        0x11248447211148441410f50439410cd842f410ad04274108d041f4106d04192105c841521045040d4102504054100503ff20ff483fb20fdd03f340fbd03eb40f9d03e340f8483df20f6583d360f3d03c960f1503c140ef503b940edc83b160ead83a380e7d039b40e5d039160e35038940e15038140df5037940dd5037140db5036b20da4836720d94836320d84835f20d74835b20d64835540d4c834f40d29434190cf5033940cd5033140ca9c32550c7d831b40c5d031340c3d030d20c2c830920c15030140bf502f940bdc82f520bcc82f120bbc82ed2
      else
        0x157c855d2156c85592155c85552154c85512153c854d21525054541505053d414e50535414c5052d414a5052541485051d41465051541445050f21434850b2142485054140504ff213f484fb213e484f7213d484f3213c484ef213b484eb213a484e54138504dd41368c4d73135484d32134484cf2133484cb2132484c72131484c32130484bf212f484bb212e484b7212d484b3212c484af212b484ab212a484a72129484a321284849f2126d049741250c490412310488412110480411f10478411d10471311b1446751189445b7115d04534113d044b4
  else
    if x < 6 then
      if x < 5 then
        0x1b8486df21b7486db21b6486d451b3986cb31b1d06c341af586b941acd86ad61aa8c6a731a85869d41a65069541a45068d41a25068541a05067d419e50674519c1066c419a1066441981065a6195906533193d064d21925064721901c63c418e10634418c1062c41899862241880861e21869061641841860c4182106062181086022180085fa617d905f2417c085ee217a905e64178905de4176185d44174105cc4172105c44170105bc416e105b0816b105a841691059e6166185908163105884160d457d615e50575415c5056d415a505654158c85612
      else
        0x20fd883b420c688298208d881f4206588136203d080c3202108044200107fc41fe107f621fd087f221fadc7e741f81c7dc41f5987d151f3507c941f1147c041eed47b561eb607a761e85879d41e65079541e45078f21e34878b21e24878721e0d077f41de5877631dd0877221db9076c21da8876821d91076041d71075a21d60875621d45474d41d21474441cf9873951cdc873521ccc872f41cad072651c89072021c78871c21c68871821c58871421c41070c41c21070621c10870041bed46f741bd486f321bc486ef21bb486eb21ba486e721b9486e32
    else
      if x < 7 then
        0x275989d06273109c84270989be426f089ba226e089b2626b909aa426a089a44268889a022669899642649099022638898a426190980625e98976425c549698258d895d62559c95422541094e22529094642501893c424e10934424b9892862482091c42461091442441090c424210902623f908f8623d108f0423b108e66238908de4236188d44234108cc4232108c44230108ba622e088b6222ccc8b1222b508a94229508a142275089b22264889722254889322244888b6221d0883421fd087b421dd0871621a608636216e085562145084d4212508454
      else
        if x < 8 then
          0x2cf90b3a42cd18b2e62cb08b2a22ca08b2622c908b2222c808b1c42c610b1622c508b1222c408b0e22c308b0a22c190b0242bf90afa42bd90af242bb54ae942b9c8ae342b7d0adb42b594ad062b298ac462b010abc42ad98ab062ab10aa482a810a9b52a5d0a9252a390a8952a150a81429f50a78529d10a6f529ad0a674298d0a5f4296d0a57429548a53229448a4f229294a48229188a44229088a40228f10a38428d88a34228c10a2c428998a20628698a16428490a0e428308a0a228208a062280909fe427e909f6427c909ee427a909e64278189dc4
        else
          0xbc242ef90bba42ed90bb242eb90bac22ea10ba262e790b9a42e590b9242e408b8e22e308b8a22e208b8442e010b7c42dd98b7242db90b6a42d990b6242d718b5842d510b5042d310b4842d188b424

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0xed5a87fd243fe8e1ff410ff9f876a183b4f21fdd90feeb8762a83fb821fdbf0f2f50769c43fa221fd0f0fe8487f41c3b4201fcc10fe5f87f2e43f96e1da0c0fe4487f21c3b4a41da150fb0087d7fc3ec081d9fd0faf187d7743ebb61f5d50ec7707d6243eb0e1f5810fabf8768303e4521f2270ec658766c83cb561e5780ecb487bd843debe1d8b00eca387ba4c3dd1a1ee8b0f7428763e03dca21ee4f0ec860763bc3d5561eaa50ec5807637c3d3961e9c50ec6507a6a43d34e1d8ce0f2a687a6443d31e1e53a0f49c87a4dc3b1561d8c2
        else
          0xf0ac8769f84de3626f150f3e90784fc3b4e41e0b51302489811c3b4201e0e312f65897b144bd8625ebd0f00a095ec44af5e257a912bd3895ee83bdea1d94c11cfd88e7d43bbca239eb11cf288e7b83bc5223159118ab8775603bb761d8ca0f37d8794e83cd922270911383879af844d222268f11344889a1c3b8ac1dc8f1121d8890d44487c1db9f105f9882fb43b58c20bd1105e7876da83b2561db70104858824143ca761e620104758823943cc8c1daeb100a18804f440276201350ed66076b943b4f01dacd0ec650800ac4004a1daa2
      else
        if x < 3 then
          0x166078003603b156000a80ec558002703b156000780ec558001b03b156000480ec56800cf03b1560003c000188b2f4c5979a1d8aa000128b2f2c5978a1d8aa0ec558000603c9da2be6115f2f8af96457cae1e44c14e958a749453a4629d1d0f1dc07850c3c6541e2e31493c8a49dc3b70829073148368a41d83c5d228d1b1468a8786c03c2b61e24a0f11589ef4c4f79a27bcb13de28787883c3862789b13c4a876b183c3862756113aaf89d5644eaae1e1581399489cc9c4e6422731f139960786244e392271c70f0a209c6e44e36e1e17a
        else
          0xec588b3d8c59eba001a20ec578b3d8459ebe004a2167a48b3d1c003161d8b00ec578b3d2459e8e0048a001d98b3cac59e4a2cf231678e8762b83b1622cf2b167928b3c8c59e3a000b20ec588b3c6c59e2a2cf13167868b3c2c59e0a000a6001cd8b3c0c59dfa2cefb1677a8762b83b1622cf031677e8b3bec59dea0009a000418b3b8459dbe1d8b0000418b388459c3e1d8b0000358b382459c0e1d8b0000118762c03b162000220ec57800c880002e2cdc9166e38762c03b1562cd0916683800330001b22cc13166068762a83b1562cc11
    else
      if x < 6 then
        if x < 5 then
          0xec610000945ccd62e665173318b99743b1841d8c5173358b99945ccc62e65d001920011745cbe22e5ef172f48b979c3b1881d8c3172f88b97bc5cbd22e5e7000ae0004b45cb562e5a50ec610003945caa62e54d0ec610763145caa62e54d001f207630c5ca922e5470006c0b60845b03e2d81916c0b8b60445b01e1d8b8168b58b459400a362d163168ae8b456c5a2aa1d8ae0ec588b45ac5a2ca2d163168ae8b456c5a2aa0021a168508b427c003461d8b00ec588b428c5a13a001a20ec588b422c5a10a0018a167b08b3d7c003461d8b0
        else
          0x1770a8003843b1942ee13177068003543b1942ee0b177028003243b1941d8cb177048bb81c001900002d0ec6507632c00058000210ec6507632c00040000150ec6507632c000280051b176b98bb5b45dad62ed650ec630763245dae62ed6d176b58bb5940043400197176648bb31c3b1901d8c7175248ba91c006140045d174388ba1bc5d0d22e8670ec6207630c5d0e22e86f174348ba19c002b800145174258ba1145d0862e83d0ec610004b45d0562e8250ec6107630c5d0522e8270009607630c5cfa22e7cf000720003645cf962e7c5
      else
        if x < 7 then
          0x182a48c151c00490304cb182628009243b1bc1d8df182508c127c00388001ad182298c11343b1bc001a1182258c11143b1bc001950ec6f07637c00328301d3180e68000543b1bc1d8db180248c011c600982f053178268bc12c5e08a002610ec650bbecc5df5a2efab177d28009843b1942ef93177c68bbe2c5df0a002490ec650bbd0c5de7a001ad0ec650bbb8c5ddba001ad0ec650bbb6c5ddaa001a10ec6507632c5dd422ee9f1774c8bba5c002081d8cb1773c8bb9dc001c01d8cb177348bb99c001902ee231770e8003b43b1942ee1b
        else
          0x18ae48c571c3b1f01d8f918ae58c5714001a81d8f918a658c5314000103146318a2e80080c3b1dc1d8ef18a308c517c00404313b9189db80128c62762313af0ec780763bc62772313b7189d88c4ebc003443130b189828007ac3b1dc1d8ef188c48c461c000140008f188a98c45343b1dc1d8f1188a98c45340071c000830ec770763c40070400077188a58c45143b1dc1d8f1188a58c4514006ec1d8ef188708c437c000441d8df182c88c163c60b12305870014207637c60b023057f182bc8c15dc004f01d8df182a88c153c004a81d8df
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1b8698dc334000e41d94d1b8658dc314000cc1d94d000150765340003c000130eca607653400024002551b8358dc1943b28c002791b8158dc0943b28c001f71b5b48dad9c3b2881d9451b5398da9b4004041d93f0022e8d9a1000272363eb1b1f28764f8637f231bf718df88c6fbc3b1f81d8fd18c698c6334631900041118b198c58b43b1ec1d8f918b198c58b4002201d8f918b158c589462c463161d000820763e462c36316150007c0003b462c223160f0ec7c0003e462bb2315d70ec7c0003843b1f01d8f9000700763dc007c0000d5
        else
          0x10d0765a4709b6384d5000dd000e6c70636383150ecb30765a470636383150004d00011c70572382b70ecb400014c3b2d01d9690002907659c006a4000231c0f08e077c3b2d01d94d1b8d18dc674005941d94d1b8cd8dc6540057c1d94d1b8c58dc6140054c1d94d0013500097c3b2981d94d0012f076534004a41d94d00123076534003540019f0eca60765340033c1d94d000c90765340030c1d94d1b8a18dc4f4002941d94d1b8918dc474002941d94d1b8898dc434002641d94d00075076534001bc1d94d000690765340018c1d94d
      else
        if x < 11 then
          0x1e9c58f4e140024c0008b0ecdc0766e4001140007f0ecdc0766e4000fc000730ecdc0766e4000e41d9b30002e0001443b3641d9b3000280766cc000881d9b11e7d18f3e74005941d9b10012f07669c78ed23c7671e3b60f0fc4787de3c3e91e1f38766a0784363c2151e1098f0834784163c2051e1018f07f43b34c001c71e0058f00143b3441d9a11ddc58eee14002b8001091dd848eec1c3b340001151dc488ee23c3b34038b311c5978e2ca47164e38b211c58f8765b071052388271c4108e207c3b2d81d9691c2c18e15f470af638575
        else
          0x1fb408fd9fc3b3b8001d11fb3c8fd9dc3b3b8001c50ecee0f56447ab1e3d5891eac3800a9c3b3703d5711eab78f55a47aace002bf0ecdc0f53247a98e3d4c11ea5f8f52e47a96e0025f0ecdc0f51e47a8ee001ff0ecdc0f51847a8be0020b0ecdc0f51647a8ae001ff0ecdc0f4fc47a7de3d3e91e9f380067c3b3703d3c11e9df80052c3b3703d3b11e9d78004cc3b3701d9b91e9d58f4e940024c1d9b91e9d18f4e74002943d3991e9cb8004fc3b3703d3911e9c78004cc3b3701d9b91e9c98f4e34002643d3891e9c380049c3b3701d9b9
    else
      if x < 14 then
        if x < 13 then
          0x20bac905d5c00a34000a720b1c9058dc3b3f80003b20aec90575c3b3f81d9fb20aec90575c00674000b30ecfe0767f4001641d9fb001d900029c82af2415770ecfe07678c803424019f0015907678c8033240197001531005ac802ca002a70ecf100082c80166400ad0ecf10007fc80156400a50ecf10007cc3b3c41d9e3000f91001cc800da001ab200359001943b3c4400632002e80067c800b6400550ecf110014c8009a001930ecf107678c800224000f2000490001c002641d9df1febc8ff5dc7faf81d9df1fe948ff49c7fa58001dd
        else
          0x2150490a81c85402429ff0ed0a109ac484d5e002bf0ed080004cc84872424370ed0807684484876424350009900052c848624242f0ed080004fc3b4201da110009f07683c0087c001332121490909c3b4201da112121590909400264423e1211ef80037c3b42042391211c780022c84712423870ed08108e04846fe0007f0ed08076844847064237d0003f0004748348641a3d0ed010003848344641a1d0ed010003248341641a050ed010768148341641a05001e40004443b4041da050020807680c002204175920bab80086c3b3f81d9fb
      else
        if x < 15 then
          0x1ca0001c43b4e41da75001b80001943b4e41da75001b20001043b4e4000350ed390000443b4e41da7500188000afc92762493af0ed38000acc92752493a70ed380769bc0024e4918400142923aac91d4a1da6a001249239ac91cca1da6a001139226a49134e1da68000dd9224a49124e1da68000b49212ac9094a1da620007e9210ac9084a1da62000ba9208cc9045a1da620ed2b91d9e48ecee4767c2398191cbf43b4ac472a32394e91ca6c8e52a1da562393d91c9d48e4e64726d0ed2b11c94c8e49a4724b239228769588542242a0f
        else
          0xed3c0769e4001201da77001c8000e143b4ec000850ed3c0769e400108000610ed3c0001543b4f01da790002a0000c43b4f01da79000180769dc006601da7324a609252fc005c04949b24a4a800a943b4e41da7524a4992523400b601da75001529252183b4ea0025124a270005843b4e41da75002300005543b4e41da750022a0004c43b4e41da75002180004943b4e41da75002120004043b4e41da75002000003d43b4e41da75001fa0003443b4e41da75001e80003143b4e41da75001e20002843b4e41da75001d00002543b4e41da75

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0xed3f076a04009200017524b5c925adc3b4f01da7924b5d925ad4002e80015124b48925a3c3b4f01da7924b49925a34002a01da7924b45925a14002881da7924b2d92595400228003e524b159258943b4ec000e524b1492589c3b4f01da7924b15925894001c80017524adc9256dc3b4f00015124ac892563c3b4f00014524ac492561c3b4f01da7924ac5925614002880011524aac92555c3b4f0000e524a9492549c3b4f0000c10ed3c0769e400180000b50ed3c0769e4001681da7924a819253f4001501da7924a7d9253d40013800091
        else
          0x2630f876ac03b55e4c6292631393188498c3e001740ed579317e498bee4c5f1262f79317a498bce0015c0ed5793152498a8e000cc0ed57930fc4987de00024256bd92b5d495ae64ad6d0ed4b076a1c940524a0272501092807c001641da7f24de0926efc005c049b9b24dca800a943b4fc49b7b24dba8009d43b4fc49b5b24daa8009143b4fc49b5324da68009443b4fc49b4b24da28009143b4fc002210ed3f0008543b4fc001f10ed3f076a04009e0001e50ed3f076a04009c8001c10ed3f076a0400980001b50ed3f076a040096800191
      else
        if x < 19 then
          0xa876b309c0964e04500152876b18004a24e00b27002876b183b58e4e009270038009403b58e4dee126f6f8006103b58e4dbd126de7936f249b78e000040010193354499a9e1dab40ed5993354499a9e005020ed5a93314c9989a00202000c5932f249978e1dab40ed59932f249978e0048a265389329bc000461dab40ed5a9329cc994da00022264789323bc000461dab40ed579321e4990ee4c871264379321a4990ce0015c000a293214c9909a1daae0ed5893214c9909a004440ed589319cc98cda003240023a9318a498c4e4c621
        else
          0xed8094466ca232a5119e0ed759401c4a00de0026c28035940194004c21daea27ff593ff94004c21daea0ed7593ffa49ffce0026027fe993ff34004924ffcb27fe2876ba83b5d64ffb927fdb8007400035a1daea0ed758006b03b5d64ff5127fa78006503b5d64ff4927fa38006203b5d64fdb127ed793f6a49fb4e000500ed7593f3c49f9de0002c0ed7593f3a49f9ce000200005a876b90001221dae400018876b900004a1dae427158938abc9c5524e2a700130876b303b59a4e173270b68003509c2424e11f00076876b300005a1dacc
    else
      if x < 22 then
        if x < 21 then
          0x2ccf89667bc003440020f2ccc19665f43b70c1db892ccc19665f400a1c001eb2ccb59665943b70c598532cc2680020c3b70c1db872cc2896613c001041db850022e96562cb2b0a59590000a8965604b2afe1db84000729653c4b29de1db840edc29653ccb29da000e40edc2964cccb265a001740edc2964bacb25ca0012c0edc296442cb220a591032c87e8000903b6d657e512bf2795f9283b64e0026129a2e001044a64665322d0ed930003243b6500008f296a994b5343b63c0006b0ed8f144b04a257e512b92895b944ac4a255e1db00
        else
          0xf076f04000241dbc1000030001843b7641db9f002f096cae4b656e5b2bc0edcf96cb04b657e5b2b92d95b800b803b73e005d52d95916c88cb643a002450edcf16c82cb640a002450edcf076e7cb63625b1af2d8d496c69c003e01db9f2d8d096c67c003c81db9f2d82c96c15cb60a25b04f00098076e7cb5da25aecf2d76496bb1c000c81db8d002b6967df83b71a0056d2cf8f076e34b3dd659ee52cf71967b74003a059df12cef78006843b7181db8d2cef99677b400340001a32ccf99667b43b70c004a32ccf89667bc3b7101db87
      else
        if x < 23 then
          0xf91a2dc4d16de001ab0ee4a1a22ccd115a688ab34452877238d0576682b500148877228003ba1dc8a0ee45800770001821dc8400048877210000c21dc8400018877210001161dc600ee2b9952a4ca94e6549c0ee2b995204ca8fe654740ee23990684c833e002ca0ee23800948000261dc460ee1f98e504c727e6394a31b1598d894c6c466361d0ee1f0002ccbc0e25e06f0edf4076f04004d41dbc100129076f040048c1dbc1000d5076f04003241dbc1000c3076f04001d41dbc10006f076f04001a41dbc100063076f04000541dbc1
        else
          0xee9d1d104ce881a7440b3a2028009143ba741dd390027f9cfac00024e1dce60ee748010980020a6ce393671b877370001f21dcdc0ee6e8003e03b9b6003f80ee699b3264d992e0021a365ad9b2d54004361dcd20ee6a9b2d6cd96aa0051a0004d8773483b9aa0039a0ee69800268d41826a0bf3505c9a82dc3b9501dca73505c9a82dcd41786a053350269a812cd408a1dca63465c9a32dc0057e1dc94346009a2ffcd17f268bf70012f8772503b92668bf9345fb80097cd17f80050b0ee4900082c3b9281dc9500105077254d176668bad
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x3a9509d4a7cea5281dd4f3a9489d4a3cea508751033a87e9d43ecea1ea1dd4e0eea89d43ecea1ea750fe3a8599d42b4ea156750a50eea7077504e8e867473d3a39d9d1cd4005441dd413a3699d1b34e8d96746c53a3619d1af4004b4746a33a34e9d1a6ce8d2a005430ee9f077504e8d467469d3a34d9d1a54004841dd413a2fd9d17d400364745a13a2cf80054c3ba801dd413a2d19d1674002a41dd413a2b99d15b400244000930eea0077504001241dd3f001c900018c3ba801dd3f001b10774ece8982744bf001701d116ce88aa00275
        else
          0xeeac077564eb116758853ac419d61f40014c1dd593ac199d60b4eb05675825000350001dceae72757370eeac07756400616756c80eeaa9d59cceacda002a20eeaa9d590ceac7a002723ab099d583400a861dd520eeaa9d584ceac1a002420eeaa9d582ceac0a0024200109877550003c61dd54000d9877550ea6e67536d3a9b59d4d94ea6c67535d0eea707753cea6827533f3a99a1d4c8cea63a7531b3a98a9d4c4cea61a1dd4e0eea79d4bc4ea5de752e40eea79d4b44ea59e752c93a9639d4af0ea5427529f3a94c9d4a5c3baa01dd4f
      else
        if x < 27 then
          0x3c83c9e41dcf20e27906f3c8349e419c004341dd873c8189e40bcf205279027000f5077614f16f678b753c5b99e2db4f16d678b65000ae077614f166678b2d3c5959e2c94002581dd853c5719e2b74001e0001393c45c9e22dc3bb08000193c36c9e1b5c3bb081dd6b3b7c89dbe3c0048476d833b6be9db5ecedaea001530eeb51db42ceda0a000db0eeb5077564eb6c675b5d3adad9d6d54eb6a675b4d3ada59d6d14004341dd593ad7d9d6bd4eb5e675aed3ad759d6b94003d41dd593ad419d69f4eb4f675a75000d71d6364eb1ae00197
        else
          0xef14a0c74d0639a831cb418e2800028004261de120eeef800030fbf927dfc70eeec00024c3bb907c27b3e13a8003843bb747c26b3e1328003243bb747c2233e10e8003b43bb747c2133e1068003543bb740005d3e0f19f07743bb740002d0eedd0776ec00058000210eedd0776ec00040000090eedd0776ec000107c1813e0bf9f05e4f82ee002d30eedc1f0544f829e002a30eedc0776dcf82a27c14f002d11f0524f828e002a30eedc0776e4f82967c145001510776dcf82927c147002d11efc44f7e1e7bf093df8380048c3bb701dd87
    else
      if x < 30 then
        if x < 29 then
          0x43748a1ba3c000c61de6c0ef17a0e2650712e001040ef17a0e2450711e8388941c438003e03bc5e8386941c338003200023a8386341c2ea0e16d070aa1de2e00082a0e0ed0706a1de2e0ef18a0e0ed0706a0040400076a0e08d0703a1de2e00070a0e06d0702a8381341c068778b906c7283637000fb8778a03bc528363b41b1a8007d83bc528363341b16a0d8ad06c4a001ea41a5ca0d2dc003ee1de280ef13a0d2e50696e004f60000ba0cb65065ae1de2800047a0ca05064fe1de280ef13a0ca05064fe0038e0ef14a0c9ad064ca0006a
        else
          0x4a244a5121c00134936d349b66a4db2d26d8a936c349b5e877cf8004be1def40ef7aa3f12d1f88a001e60ef79800c783bde28fb0b47d828009091f5228fa8f000f1877bc03bd668bd9145ec7a2f62517b0e0027800142a2f4ed17a6a1deb200124a2f42d17a0a1deb20ef55a2cda5166ce0012c0ef55a2cb451659e8b2c9459638003303bd568b169458b3a2c585162be000180ef55a2c565162ae8b151458a7a2c5251628e0000c000a8a2c40d161fa1deaa0ef55a2c3a5161ce0012c437c4a1be1c002761de6c0ef36a1bc4d0de1a000c2
      else
        if x < 31 then
          0x13c878130003baa4a815253f8781303c086000480f00aa839cd41cda00122000318780503c02a000024fba9a7dd353ee969f74500153877fd93ed069f67d00105877fd93eb869f5bd000a5877fd8001161dff60effb8001993e9c69f4dd00015877fd93d5369ea9500169877fa83bf5e9a8914d447a6a2253510e0021a0efd6a68e4d3471a9a38b4d1c2800570002d29a1194d08b877eb12cc829663f4b31ca598dc3bee01df4f4a3bca51ddd28ee29476f4a3b4a51d9c004341df4f4a358a51abd28d52946a7000dd077d3d289229448f
        else
          0xf98784895cb86ae5bd000b58783895cb76ae5b5000b58783883c1c6ae559572ab8003c83c1c6ae4e15726f8002483c16aab5ab55ad280049800296ab5a155acf8782d00027eab59955acbaad64556b1e1e0b40f05aaad62d56b0a0012655aa0aad4fc001d6ab53955a9b8782d156982ab4bf00045aad2e55696e1e0b40f05aaad26d5692a000720008eaaa58d552ba1e0a60f050aa9e4d54f1aaa78b553c280086954c32aa61700113878280004261e0840f042800788003661e08452a39a951b400356a546b52a3287814949632a4b17

private def payloadPage2 (x : Nat) : Nat :=
  if x < 35 then
    if x < 33 then
      0xf0af2dc30d6e17ab70bb5b85a878568007821e1500005a878538001221e14e0f0a78002400010a1e14e0f0a7ad93c56c9de000780f0a7ad93a56c9ce0006c000128785383c29e000240f0a7ad93456c99e000180f0a7ad93256c98e0000c0f0a6ad8e8d6c73ab639b5b1caad8e403c29ab63735b1b6ad8dad6c6cab63600f0a2ad730d6b97ab5cbb5ae5a800ba96b572b5ab7000b58785116b512b5a870009d8785116b452b5a270006d878510001561e1440003d8785103c2860037a000258785103c246b37a959bd3800a9966d36b3695
    else
      if x < 34 then
        0x5bc49ade2356f116b78850f0b10785956f126b788d5bc432de20d6f0fab787b5bc3a8785883c2cab786b5bc32ade1c16f0a6b784d5bc25ade1143c2c41e1655bc25ade1156f0a01e1655bc29ade1356f08c1e1655bc15ade0956f060b78015bbffaddfe56efee1e1640f0b1ade0056effeb77f45bbf0addf7d6efb2b77d70f0b207858d6efc2b77df5bbea07857d6e782b73bf001752dce2d6e70a002bb0f0af2dcd6d6e6aa0028b0f0af2dccad6e64a0025b0f0af0785856e656b7325002ad0008ac3c2bc001fb0f0af078584009f4001cb
      else
        0x5f4edafa7543c39cbdd735eeb6800ac43c3841e1c30012807870d7ba12bdd070012207870d7b7b2bdbd7000c807870d7b532bda970006807870d7b1d2bd8e700188af63883c386bd8e95ec73af63857b1be000100f0d8af2b0d7957abcabb5e55a8008f83c356bc5c15e2dfaf16e578b6e00180000a8af0b8d785ba1e1aa00072af098d784ba1e1aa5cbe0ae5efd72f72b97b7000b587862172f62b97af5cbd4ae5e9c002d61e1880f0c4ae5c2d72e0a000c20f0b4adf70d6fb7ab7dbb5bedaadf6cd6fb5a0023e00047ade9856f4be1e168
  else
    if x < 36 then
      0x6480f8789c03c4e2c901b6480a8003503c4e2c9003647feb23fed91fea0005c62669b1333400492c4ccb626628788a8003421e22a0f115800680001821e2240005a8788900010a1e224000188788900004a1e22460091b00474001da1e1e26008db00454001c21e1e200016878788000421e1e20f0f18000800002a1e1e20f0f18000503c3ca003080f0f18000203c3c2c008b60042b002417ece2bf66f0015d8787603c3aebf6715fb378016e97e9d6bf4e50024d8787583c3b2bf4eb5fa728006683c39ebecc15f65fafb2d17d3c6be9dd
    else
      if x < 37 then
        0x608791e83c8f600090000398790a0000ce1e4280f1f7b84305c217e0023e0f1f6b82f0dc177a001800008ab82285c113e1e3ec0f1c8b69f0db4f7ada7bb6d3da8008f83c5d6d13c1689df800a70004c2d13236898e878ba83c5d2d0d83686be800809a18c2d0c5f00047878ba1a15c2d0adf00047878ba03c5c6d07a1683cfb41e65a0f2e00030000a2b41c0da0dfa1e2e20f171b41be5a0dee0013800048b4178da0bba1e2e20f158b32e2d9970a001220f158b32cad9964a000da000768789c03c4dec90616482f801070001c2c9021
      else
        0x1ec2f2f617700145879451eb8d6f5c65001408794380057ef57a17abcf879431ead82f56bf00105879430002eaf46437a31e8793f83ca02f46437a31e8011d0002d61e4ec0f276bc92ede496a001520f276bc910de487af243b7921a8003680027eeffc177fdf8793300027eeffa177fcf8793303c99aeff0377f7e8002283c972ef1c3778de8008f8003fe1e48a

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

def leftover : Clauses := (List.range 803).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1379 then (item (selector i)).2
  else remaining ((selector i - 1379) % 803)

def suffix : Clauses := (List.range 2182).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 803 ∧ suffix.length = 2182 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1379) % 803,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 803)),rfl⟩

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
    [[(62619,false),(60504,true)],
     [(62620,false)],
     [(60513,false),(60501,true),(62619,true),(62620,true)],
     [(62663,false)],
     [(62664,false)],
     [(62109,false),(62663,true),(62664,true),(62118,true)],
     [(62675,false),(60518,true)],
     [(62676,false)],
     [(60519,false),(62675,true),(62676,true)],
     [(62690,false)],
     [(62693,false),(60502,true)],
     [(60517,false),(62690,true),(62693,true),(60527,true)],
     [(62802,false),(60517,true)],
     [(62805,false)],
     [(60504,false),(62802,true),(62805,true),(60535,true)],
     [(63271,false),(60525,true)],
     [(63272,false)],
     [(60550,false),(63271,true),(63272,true)],
     [(63298,false)],
     [(63301,false),(60514,true)],
     [(63302,false),(60525,true)],
     [(63305,false)],
     [(60540,false),(63298,true),(63301,true),(63302,true),(63305,true),(60579,true)],
     [(63407,false)],
     [(63408,false),(60582,true)],
     [(60504,false),(63407,true),(63408,true),(60596,true)],
     [(62140,false),(62165,true)],
     [(63763,false)],
     [(63764,false),(60581,true)],
     [(60633,false),(60517,true),(63763,true),(63764,true)],
     [(64191,false)],
     [(64192,false)],
     [(64195,false)],
     [(64196,false),(62168,true)],
     [(60678,false),(64191,true),(64192,true),(64195,true),(64196,true)],
     [(64234,false),(60598,true)],
     [(64237,false)],
     [(64238,false),(60636,true)],
     [(64241,false)],
     [(60535,false),(64234,true),(64237,true),(64238,true),(64241,true),(60670,true)],
     [(64255,false),(60598,true)],
     [(64256,false)],
     [(64258,true),(60636,false),(62096,false)],
     [(64258,false),(64255,true),(64256,true),(60682,true)],
     [(65091,false),(60678,true)],
     [(65092,false)],
     [(60713,false),(65091,true),(65092,true)],
     [(65115,false)],
     [(65116,false)],
     [(65119,false)],
     [(65120,false),(62177,true)],
     [(60678,false),(65115,true),(65116,true),(65119,true),(65120,true)],
     [(65155,false),(60628,true)],
     [(65156,false)],
     [(65159,false)],
     [(65160,false),(60655,true)],
     [(60680,false),(65155,true),(65156,true),(65159,true),(65160,true),(60728,true)],
     [(65247,false)],
     [(65248,false),(62092,true)],
     [(62197,false),(65247,true),(65248,true)],
     [(65259,false),(60730,true)],
     [(65260,false)],
     [(60501,false),(65259,true),(65260,true),(60732,true)],
     [(65439,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1725

-- cert29 section SumBatch1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1725 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
open Maths.Counterexample
open MinorDictionary1725 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1725 (db)
open ProductTrace1725 (selector remaining)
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
  4997 ≤ q.core ∧ q.core ≤ 7178 ∧ q.index < 803 ∧
    selector (q.core - 4997) = 1379 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4997 ≤ n ∧ n ≤ 7178 ∧ selector (n - 4997) = 1379 + k ∧
    ProductTrace1725.row (n - 4997) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1725.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 803))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1725.truth base B r) ProductTrace1725.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1725.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1725.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumOrder1725
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1725

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 2)) ++ (List.range' 4 1 ++ (List.range' 5 2 ++ List.range' 7 1))) ++ ((List.range' 8 1 ++ (List.range' 9 1 ++ List.range' 10 1)) ++ (List.range' 11 2 ++ (List.range' 13 2 ++ List.range' 15 1)))) ++ (((List.range' 16 1 ++ (List.range' 17 1 ++ List.range' 18 1)) ++ (List.range' 19 1 ++ (List.range' 20 1 ++ List.range' 21 2))) ++ ((List.range' 23 2 ++ (List.range' 25 1 ++ List.range' 26 2)) ++ (List.range' 28 1 ++ (List.range' 29 1 ++ List.range' 30 1)))))

def packet1 : List Nat :=
  ((((List.range' 31 1 ++ (List.range' 32 1 ++ List.range' 33 1)) ++ (List.range' 34 1 ++ (List.range' 35 1 ++ List.range' 36 1))) ++ ((List.range' 37 1 ++ (List.range' 38 1 ++ List.range' 39 1)) ++ (List.range' 40 1 ++ (List.range' 41 1 ++ List.range' 42 2)))) ++ (((List.range' 44 1 ++ (List.range' 45 1 ++ List.range' 46 1)) ++ (List.range' 47 1 ++ (List.range' 48 1 ++ List.range' 49 1))) ++ ((List.range' 50 1 ++ (List.range' 51 1 ++ List.range' 52 1)) ++ (List.range' 53 1 ++ (List.range' 54 1 ++ List.range' 55 13)))))

def packet2 : List Nat :=
  ((((List.range' 68 22 ++ (List.range' 90 1 ++ List.range' 91 15)) ++ (List.range' 106 4 ++ (List.range' 110 20 ++ List.range' 130 1))) ++ ((List.range' 131 11 ++ (List.range' 142 13 ++ List.range' 155 12)) ++ (List.range' 167 2 ++ (List.range' 169 2 ++ List.range' 171 2)))) ++ (((List.range' 173 2 ++ (List.range' 175 26 ++ List.range' 201 9)) ++ (List.range' 210 2 ++ (List.range' 212 3 ++ List.range' 215 1))) ++ ((List.range' 216 3 ++ (List.range' 219 2 ++ List.range' 221 4)) ++ (List.range' 225 22 ++ (List.range' 247 3 ++ List.range' 250 2)))))

def packet3 : List Nat :=
  ((((List.range' 252 11 ++ (List.range' 263 9 ++ List.range' 272 7)) ++ (List.range' 279 13 ++ (List.range' 292 1 ++ List.range' 293 5))) ++ ((List.range' 298 3 ++ (List.range' 301 2 ++ List.range' 303 2)) ++ (List.range' 305 3 ++ (List.range' 308 33 ++ List.range' 341 33)))) ++ (((List.range' 374 18 ++ (List.range' 392 1 ++ List.range' 393 1)) ++ (List.range' 394 9 ++ (List.range' 403 8 ++ List.range' 411 5))) ++ ((List.range' 416 5 ++ (List.range' 421 4 ++ List.range' 425 13)) ++ (List.range' 438 2 ++ (List.range' 440 2 ++ List.range' 442 3)))))

def packet4 : List Nat :=
  ((((List.range' 445 1 ++ (List.range' 446 7 ++ List.range' 453 8)) ++ (List.range' 461 5 ++ (List.range' 466 9 ++ List.range' 475 1))) ++ ((List.range' 476 14 ++ (List.range' 490 1 ++ List.range' 491 2)) ++ (List.range' 493 3 ++ (List.range' 496 2 ++ List.range' 498 1)))) ++ (((List.range' 499 4 ++ (List.range' 503 3 ++ List.range' 506 1)) ++ (List.range' 507 8 ++ (List.range' 515 3 ++ List.range' 518 6))) ++ ((List.range' 524 4 ++ (List.range' 528 2 ++ List.range' 530 1)) ++ (List.range' 531 3 ++ (List.range' 534 13 ++ List.range' 547 11)))))

def packet5 : List Nat :=
  ((((List.range' 558 8 ++ (List.range' 566 8 ++ List.range' 574 3)) ++ (List.range' 577 5 ++ (List.range' 582 2 ++ List.range' 584 7))) ++ ((List.range' 591 11 ++ (List.range' 602 1 ++ List.range' 603 1)) ++ (List.range' 604 1 ++ (List.range' 605 1 ++ List.range' 606 10)))) ++ (((List.range' 616 8 ++ (List.range' 624 3 ++ List.range' 627 6)) ++ (List.range' 633 3 ++ (List.range' 636 2 ++ List.range' 638 3))) ++ ((List.range' 641 1 ++ (List.range' 642 3 ++ List.range' 645 1)) ++ (List.range' 646 2 ++ (List.range' 648 1 ++ List.range' 649 1)))))

def packet6 : List Nat :=
  ((((List.range' 650 6 ++ (List.range' 656 3 ++ List.range' 659 1)) ++ (List.range' 660 2 ++ (List.range' 662 1 ++ List.range' 663 3))) ++ ((List.range' 666 2 ++ (List.range' 668 1 ++ List.range' 669 7)) ++ (List.range' 676 4 ++ (List.range' 680 2 ++ List.range' 682 8)))) ++ (((List.range' 690 2 ++ (List.range' 692 11 ++ List.range' 703 1)) ++ (List.range' 704 9 ++ (List.range' 713 12 ++ List.range' 725 2))) ++ ((List.range' 727 3 ++ (List.range' 730 3 ++ List.range' 733 1)) ++ (List.range' 734 7 ++ (List.range' 741 2 ++ List.range' 743 4)))))

def packet7 : List Nat :=
  ((((List.range' 747 1 ++ List.range' 748 9) ++ (List.range' 757 5 ++ (List.range' 762 3 ++ List.range' 765 5))) ++ ((List.range' 770 2 ++ (List.range' 772 4 ++ List.range' 776 3)) ++ (List.range' 779 2 ++ (List.range' 781 1 ++ List.range' 782 2)))) ++ (((List.range' 784 1 ++ List.range' 785 2) ++ (List.range' 787 2 ++ (List.range' 789 1 ++ List.range' 790 1))) ++ ((List.range' 791 3 ++ (List.range' 794 3 ++ List.range' 797 2)) ++ (List.range' 799 2 ++ (List.range' 801 1 ++ List.range' 802 1)))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 803 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumColumns1725
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1725

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62302,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62108,![0,1,2,5,3,4]⟩,⟨62094,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62095,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62092,![0,1,2,3,4,5]⟩]
        else ![⟨62303,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62110,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62304,![5,0,1,2,3,4]⟩,⟨62195,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumPilot1725
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1725

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 4,[⟨0,4999,6,false,false,60513⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,5,4]⟩,⟨62115,![0,1,2,3,5,4]⟩,⟨62117,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,3,4,5]⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 5,[⟨1,5002,5,false,false,62109⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def groups53 : List Group :=
  [⟨.face 48,[⟨130,5388,5,false,false,98342⟩]⟩]

theorem match53 : passed cols frame1 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 130 1) :=
  (batch columns_checked frame1_checked match53).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 1,[⟨2,5005,6,false,false,60519⟩]⟩,
   ⟨.column 5,[⟨3,5008,5,true,true,60517⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 2) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60539,![0,1,2,3,5,4]⟩,⟨60541,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60540,![0,1,2,3,5,4]⟩,⟨60542,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 3,[⟨4,5011,3,true,true,60504⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 4 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 1,[⟨55,5178,5,false,false,12⟩]⟩,
   ⟨.face 2,[⟨56,5181,6,true,true,60501⟩]⟩,
   ⟨.face 3,[⟨57,5184,6,true,true,60501⟩]⟩,
   ⟨.face 4,[⟨58,5185,5,false,false,30⟩,⟨59,5186,5,true,false,414⟩]⟩,
   ⟨.face 5,[⟨60,5187,5,false,false,36⟩]⟩,
   ⟨.face 8,[⟨61,5188,5,false,false,54⟩]⟩,
   ⟨.face 9,[⟨62,5189,5,false,false,60⟩]⟩,
   ⟨.face 12,[⟨63,5190,5,false,false,78⟩]⟩,
   ⟨.face 13,[⟨64,5191,5,false,false,84⟩]⟩,
   ⟨.face 17,[⟨65,5196,5,false,false,108⟩,⟨66,5197,6,true,true,60501⟩]⟩,
   ⟨.face 48,[⟨67,5200,5,false,false,102⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 55 13) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover53, ``cover2, ``cover3, ``cover47] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumStress1725
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1725

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame78 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60730,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,4,5]⟩,⟨60729,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 1,[⟨308,5861,1,true,false,392⟩,⟨309,5862,6,true,true,60729⟩]⟩,
   ⟨.face 4,[⟨310,5863,6,true,true,60729⟩]⟩,
   ⟨.face 5,[⟨311,5864,6,true,true,60729⟩]⟩,
   ⟨.face 8,[⟨312,5865,1,true,false,434⟩,⟨313,5866,6,true,true,60729⟩]⟩,
   ⟨.face 9,[⟨314,5867,1,true,false,440⟩,⟨315,5868,6,true,true,60729⟩]⟩,
   ⟨.face 12,[⟨316,5869,1,true,false,458⟩,⟨317,5870,6,true,true,60729⟩]⟩,
   ⟨.face 13,[⟨318,5871,1,true,false,464⟩,⟨319,5872,6,true,true,60729⟩]⟩,
   ⟨.face 16,[⟨320,5873,1,true,false,482⟩,⟨321,5874,6,true,true,60729⟩]⟩,
   ⟨.face 17,[⟨322,5875,1,true,false,488⟩,⟨323,5876,6,true,true,60729⟩]⟩,
   ⟨.face 20,[⟨324,5877,1,true,false,506⟩,⟨325,5878,6,true,true,60729⟩]⟩,
   ⟨.face 21,[⟨326,5879,1,true,false,512⟩,⟨327,5880,6,true,true,60729⟩]⟩,
   ⟨.face 24,[⟨328,5881,1,true,false,530⟩,⟨329,5882,6,true,true,60729⟩]⟩,
   ⟨.face 25,[⟨330,5883,1,true,false,536⟩,⟨331,5884,6,true,true,60729⟩]⟩,
   ⟨.face 28,[⟨332,5885,1,true,false,554⟩,⟨333,5886,6,true,true,60729⟩]⟩,
   ⟨.face 29,[⟨334,5887,1,true,false,560⟩,⟨335,5888,6,true,true,60729⟩]⟩,
   ⟨.face 49,[⟨336,5890,5,true,false,150055⟩]⟩,
   ⟨.face 56,[⟨337,5892,5,true,false,150083⟩]⟩,
   ⟨.face 57,[⟨338,5895,1,true,false,728⟩]⟩,
   ⟨.face 58,[⟨339,5898,6,true,true,60729⟩]⟩,
   ⟨.face 63,[⟨340,5901,1,false,false,368⟩]⟩]

theorem match82 : passed cols frame78 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 308 33) :=
  (batch columns_checked frame78_checked match82).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61587,![1,2,3,4,5,0]⟩,⟨61825,![1,2,3,4,5,0]⟩,⟨62519,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62067,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61588,![1,2,3,4,5,0]⟩,⟨61826,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62534,![1,2,3,4,5,0]⟩,⟨62068,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 54,[⟨802,7178,6,false,false,62090⟩]⟩]

theorem match189 : passed cols frame182 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 802 1) :=
  (batch columns_checked frame182_checked match189).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover82, ``cover189] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumPacked1725_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1725

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,2,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,4,5,3]⟩,⟨60526,![0,1,2,4,5,3]⟩,⟨60540,![0,1,2,4,5,3]⟩,⟨60550,![0,1,2,4,5,3]⟩,⟨60562,![0,1,2,4,5,3]⟩,⟨60572,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60579,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,2,4,5,3]⟩,⟨60525,![0,1,2,4,5,3]⟩,⟨60539,![0,1,2,4,5,3]⟩,⟨60549,![0,1,2,4,5,3]⟩,⟨60561,![0,1,2,4,5,3]⟩,⟨60571,![0,1,2,4,5,3]⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60580,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 0,[⟨5,5014,6,false,false,60550⟩]⟩,
   ⟨.column 5,[⟨6,5019,5,true,true,60540⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 5 2) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60582,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60593,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60595,![0,1,2,3,5,4]⟩,⟨60597,![0,1,2,3,5,4]⟩,⟨60599,![0,1,2,3,5,4]⟩,⟨60601,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60581,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60594,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60596,![0,1,2,3,5,4]⟩,⟨60598,![0,1,2,3,5,4]⟩,⟨60600,![0,1,2,3,5,4]⟩,⟨60602,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 2,[⟨7,5022,2,false,false,60504⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62165,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 3,[⟨8,5023,2,false,true,62140⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def groups67 : List Group :=
  [⟨.face 50,[⟨219,5614,2,true,true,303⟩]⟩,
   ⟨.face 59,[⟨220,5617,2,true,true,357⟩]⟩]

theorem match67 : passed cols frame6 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 219 2) :=
  (batch columns_checked frame6_checked match67).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,3,4,5,2]⟩,⟨60581,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,5,4]⟩,⟨60635,![0,1,2,3,5,4]⟩,⟨60637,![0,1,2,3,5,4]⟩,⟨60639,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,3,4,5,2]⟩,⟨60582,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60634,![0,1,2,3,5,4]⟩,⟨60636,![0,1,2,3,5,4]⟩,⟨60638,![0,1,2,3,5,4]⟩,⟨60640,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 2,[⟨9,5026,6,false,false,60633⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 9 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62150,![0,1,3,4,5,2]⟩,⟨62168,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60678,![0,1,2,3,4,5]⟩,⟨60680,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62181,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60677,![0,1,2,3,4,5]⟩,⟨60679,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 5,[⟨10,5031,6,false,false,60678⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 10 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def groups75 : List Group :=
  [⟨.face 10,[⟨279,5772,2,true,true,63⟩,⟨280,5773,6,false,false,60680⟩]⟩,
   ⟨.face 11,[⟨281,5778,6,false,false,60680⟩]⟩,
   ⟨.face 18,[⟨282,5781,6,false,false,60680⟩]⟩,
   ⟨.face 25,[⟨283,5786,2,true,true,153⟩,⟨284,5787,6,false,false,60680⟩]⟩,
   ⟨.face 26,[⟨285,5788,2,false,true,543⟩,⟨286,5789,2,true,true,159⟩,⟨287,5790,6,false,false,60680⟩]⟩,
   ⟨.face 27,[⟨288,5793,6,false,false,60680⟩]⟩,
   ⟨.face 29,[⟨289,5798,2,true,true,153⟩,⟨290,5799,6,false,false,60680⟩]⟩,
   ⟨.face 62,[⟨291,5802,6,false,false,60680⟩]⟩]

theorem match75 : passed cols frame8 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 279 13) :=
  (batch columns_checked frame8_checked match75).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,5,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60535,![0,1,3,4,5,2]⟩,⟨60597,![0,1,3,4,5,2]⟩,⟨60635,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60664,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60670,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60679,![0,1,2,3,5,4]⟩,⟨60681,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60536,![0,1,3,4,5,2]⟩,⟨60598,![0,1,3,4,5,2]⟩,⟨60636,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60663,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60669,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60680,![0,1,2,3,5,4]⟩,⟨60682,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 2,[⟨11,5036,2,true,true,60535⟩]⟩,
   ⟨.column 5,[⟨12,5040,4,false,false,64258⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 11 2) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62165,![0,1,3,4,5,2]⟩,⟨62177,![0,1,3,4,5,2]⟩,⟨60677,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60713,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60728,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60678,![0,1,3,4,5,2]⟩,⟨62192,![0,1,3,4,5,2]⟩,⟨60714,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60727,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 1,[⟨13,5043,6,false,false,60713⟩]⟩,
   ⟨.column 5,[⟨14,5048,5,false,false,60678⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 13 2) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def groups81 : List Group :=
  [⟨.face 28,[⟨305,5854,5,false,false,149698⟩]⟩,
   ⟨.face 61,[⟨306,5857,6,false,false,60728⟩]⟩,
   ⟨.face 62,[⟨307,5860,6,false,false,60728⟩]⟩]

theorem match81 : passed cols frame10 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 305 3) :=
  (batch columns_checked frame10_checked match81).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,9,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60575,![0,1,3,4,5,2]⟩,⟨60627,![0,1,3,4,5,2]⟩,⟨60655,![0,1,3,4,5,2]⟩,⟨60679,![0,1,3,4,5,2]⟩,⟨60699,![0,1,3,4,5,2]⟩,⟨60715,![0,1,3,4,5,2]⟩,⟨60721,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60727,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,3,4,5,2]⟩,⟨60628,![0,1,3,4,5,2]⟩,⟨60656,![0,1,3,4,5,2]⟩,⟨60680,![0,1,3,4,5,2]⟩,⟨60700,![0,1,3,4,5,2]⟩,⟨60716,![0,1,3,4,5,2]⟩,⟨60722,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60728,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 5,[⟨15,5053,5,false,false,60680⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 15 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62092,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,3,4,5]⟩,⟨60734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 5,[⟨16,5056,6,false,false,62197⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 16 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60729,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60731,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60733,![0,1,2,3,5,4]⟩,⟨60735,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60730,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60732,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60734,![0,1,2,3,5,4]⟩,⟨60736,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 1,[⟨17,5059,1,false,false,60501⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 17 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,3,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60732,![0,1,2,4,5,3]⟩,⟨60740,![0,1,2,4,5,3]⟩,⟨60750,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60755,![0,1,2,3,5,4]⟩,⟨60757,![0,1,2,3,5,4]⟩,⟨60759,![0,1,2,3,5,4]⟩,⟨60761,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60507,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60731,![0,1,2,4,5,3]⟩,⟨60739,![0,1,2,4,5,3]⟩,⟨60749,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60756,![0,1,2,3,5,4]⟩,⟨60758,![0,1,2,3,5,4]⟩,⟨60760,![0,1,2,3,5,4]⟩,⟨60762,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 5,[⟨18,5064,5,false,false,60739⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 18 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60736,![0,1,2,4,5,3]⟩,⟨60748,![0,1,2,4,5,3]⟩,⟨60754,![0,1,2,4,5,3]⟩,⟨60762,![0,1,2,4,5,3]⟩,⟨60766,![0,1,2,4,5,3]⟩,⟨60770,![0,1,2,4,5,3]⟩,⟨60772,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60735,![0,1,2,4,5,3]⟩,⟨60747,![0,1,2,4,5,3]⟩,⟨60753,![0,1,2,4,5,3]⟩,⟨60761,![0,1,2,4,5,3]⟩,⟨60765,![0,1,2,4,5,3]⟩,⟨60769,![0,1,2,4,5,3]⟩,⟨60771,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 0,[⟨19,5067,6,true,true,60753⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 19 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60518,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60729,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60773,![0,1,2,3,5,4]⟩,⟨60775,![0,1,2,3,5,4]⟩,⟨60777,![0,1,2,3,5,4]⟩,⟨60779,![0,1,2,3,5,4]⟩,⟨60781,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60730,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60774,![0,1,2,3,5,4]⟩,⟨60776,![0,1,2,3,5,4]⟩,⟨60778,![0,1,2,3,5,4]⟩,⟨60780,![0,1,2,3,5,4]⟩,⟨60782,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 1,[⟨20,5068,1,false,false,60517⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 20 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,2,4,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60520,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60731,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60774,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60783,![0,1,2,3,5,4]⟩,⟨60785,![0,1,2,3,5,4]⟩,⟨60787,![0,1,2,3,5,4]⟩,⟨60789,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60519,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60732,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60773,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60784,![0,1,2,3,5,4]⟩,⟨60786,![0,1,2,3,5,4]⟩,⟨60788,![0,1,2,3,5,4]⟩,⟨60790,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 3,[⟨21,5069,3,false,false,60732⟩]⟩,
   ⟨.column 5,[⟨22,5074,5,true,true,60774⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 21 2) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60560,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62224,![0,1,3,4,5,2]⟩,⟨60817,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60559,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,3,4,5,2]⟩,⟨62243,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 0,[⟨23,5077,6,true,true,62243⟩]⟩,
   ⟨.column 4,[⟨24,5080,4,true,true,62224⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 23 2) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def groups99 : List Group :=
  [⟨.face 34,[⟨461,6206,3,true,true,208⟩,⟨462,6207,6,false,false,60870⟩]⟩,
   ⟨.face 46,[⟨463,6212,3,true,true,232⟩]⟩,
   ⟨.face 51,[⟨464,6214,0,true,false,184207⟩]⟩,
   ⟨.face 59,[⟨465,6216,0,true,false,184255⟩]⟩]

theorem match99 : passed cols frame18 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 461 5) :=
  (batch columns_checked frame18_checked match99).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,2,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨60566,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60855,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60872,![0,1,2,3,4,5]⟩,⟨60874,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60565,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60856,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,4,5]⟩,⟨60873,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 1,[⟨25,5081,6,true,true,60856⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,2,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60580,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60771,![0,1,3,4,5,2]⟩,⟨60799,![0,1,3,4,5,2]⟩,⟨60835,![0,1,3,4,5,2]⟩,⟨60853,![0,1,3,4,5,2]⟩,⟨60869,![0,1,3,4,5,2]⟩,⟨60877,![0,1,3,4,5,2]⟩,⟨60879,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60579,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60772,![0,1,3,4,5,2]⟩,⟨60800,![0,1,3,4,5,2]⟩,⟨60836,![0,1,3,4,5,2]⟩,⟨60854,![0,1,3,4,5,2]⟩,⟨60870,![0,1,3,4,5,2]⟩,⟨60878,![0,1,3,4,5,2]⟩,⟨60880,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 0,[⟨26,5084,6,false,false,60853⟩]⟩,
   ⟨.column 3,[⟨27,5087,3,true,true,60771⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,7,9,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60716,![0,2,3,4,5,1]⟩,⟨60866,![0,2,3,4,5,1]⟩,⟨60960,![0,2,3,4,5,1]⟩,⟨61000,![0,2,3,4,5,1]⟩,⟨61044,![0,2,3,4,5,1]⟩,⟨61064,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61077,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60715,![0,2,3,4,5,1]⟩,⟨60865,![0,2,3,4,5,1]⟩,⟨60959,![0,2,3,4,5,1]⟩,⟨60999,![0,2,3,4,5,1]⟩,⟨61043,![0,2,3,4,5,1]⟩,⟨61063,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61078,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61084,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 4,[⟨28,5091,5,true,false,70175⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 28 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,9,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60728,![0,2,3,4,5,1]⟩,⟨60880,![0,2,3,4,5,1]⟩,⟨60972,![0,2,3,4,5,1]⟩,⟨61012,![0,2,3,4,5,1]⟩,⟨61056,![0,2,3,4,5,1]⟩,⟨61076,![0,2,3,4,5,1]⟩,⟨61084,![0,2,3,4,5,1]⟩,⟨61086,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60727,![0,2,3,4,5,1]⟩,⟨60879,![0,2,3,4,5,1]⟩,⟨60971,![0,2,3,4,5,1]⟩,⟨61011,![0,2,3,4,5,1]⟩,⟨61055,![0,2,3,4,5,1]⟩,⟨61075,![0,2,3,4,5,1]⟩,⟨61083,![0,2,3,4,5,1]⟩,⟨61085,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 3,[⟨29,5096,3,false,false,60971⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 29 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![1,2,3,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62307,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61096,![0,1,2,3,4,5]⟩]
        else ![⟨62092,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,3,5,4]⟩,⟨62306,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,3,4,5]⟩,⟨61095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 5,[⟨30,5099,5,false,false,62303⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 30 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def groups119 : List Group :=
  [⟨.face 24,[⟨547,6407,6,true,true,61095⟩]⟩,
   ⟨.face 28,[⟨548,6413,5,true,false,239743⟩,⟨549,6414,6,true,true,61095⟩]⟩,
   ⟨.face 48,[⟨550,6418,0,false,false,239938⟩]⟩,
   ⟨.face 49,[⟨551,6424,0,false,false,239946⟩,⟨552,6425,6,false,false,61096⟩]⟩,
   ⟨.face 51,[⟨553,6431,0,false,false,239966⟩]⟩,
   ⟨.face 53,[⟨554,6435,0,false,false,239986⟩]⟩,
   ⟨.face 55,[⟨555,6442,6,true,true,61095⟩]⟩,
   ⟨.face 57,[⟨556,6446,0,false,false,240026⟩]⟩,
   ⟨.face 59,[⟨557,6453,6,true,true,61095⟩]⟩]

theorem match119 : passed cols frame23 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 547 11) :=
  (batch columns_checked frame23_checked match119).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,1,2,3,4,5]⟩,⟨62334,![0,1,2,3,4,5]⟩,⟨61150,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 4,[⟨31,5100,3,true,false,62109⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 31 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def groups126 : List Group :=
  [⟨.face 0,[⟨591,6574,3,false,false,4⟩,⟨592,6575,6,true,true,61149⟩]⟩,
   ⟨.face 2,[⟨593,6576,3,false,false,16⟩,⟨594,6577,6,true,true,61149⟩]⟩,
   ⟨.face 3,[⟨595,6578,3,false,false,22⟩,⟨596,6579,6,true,true,61149⟩]⟩,
   ⟨.face 7,[⟨597,6582,6,true,true,61149⟩]⟩,
   ⟨.face 17,[⟨598,6585,6,true,true,61149⟩]⟩,
   ⟨.face 19,[⟨599,6588,6,true,true,61149⟩]⟩,
   ⟨.face 24,[⟨600,6591,6,true,true,61149⟩]⟩,
   ⟨.face 26,[⟨601,6594,6,true,true,61149⟩]⟩]

theorem match126 : passed cols frame24 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 591 11) :=
  (batch columns_checked frame24_checked match126).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,2,4,5,12],
   fun i b => (if b then ![⟨60517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61087,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨61151,![0,1,2,3,5,4]⟩,⟨61153,![0,1,2,3,5,4]⟩,⟨61155,![0,1,2,3,5,4]⟩,⟨61159,![0,1,2,3,5,4]⟩,⟨61161,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60518,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61088,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨61152,![0,1,2,3,5,4]⟩,⟨61154,![0,1,2,3,5,4]⟩,⟨61156,![0,1,2,3,5,4]⟩,⟨61160,![0,1,2,3,5,4]⟩,⟨61162,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨32,5101,0,true,true,60517⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 32 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,5,6,12],
   fun i b => (if b then ![⟨60529,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,3,4,5,2]⟩,⟨61149,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61197,![0,1,2,3,5,4]⟩,⟨61201,![0,1,2,3,5,4]⟩,⟨61203,![0,1,2,3,5,4]⟩,⟨61207,![0,1,2,3,5,4]⟩,⟨61209,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60530,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61100,![0,1,3,4,5,2]⟩,⟨61150,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61198,![0,1,2,3,5,4]⟩,⟨61202,![0,1,2,3,5,4]⟩,⟨61204,![0,1,2,3,5,4]⟩,⟨61208,![0,1,2,3,5,4]⟩,⟨61210,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 3,[⟨33,5104,3,false,false,61100⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 33 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,6,10,12],
   fun i b => (if b then ![⟨60549,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61121,![0,1,3,4,5,2]⟩,⟨61169,![0,1,3,4,5,2]⟩,⟨61207,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61256,![0,1,2,4,5,3]⟩,⟨61266,![0,1,2,4,5,3]⟩,⟨61270,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61273,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60550,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61122,![0,1,3,4,5,2]⟩,⟨61170,![0,1,3,4,5,2]⟩,⟨61208,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61255,![0,1,2,4,5,3]⟩,⟨61265,![0,1,2,4,5,3]⟩,⟨61269,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61274,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 4,[⟨34,5110,3,true,false,72951⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 34 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,3,4,5,12],
   fun i b => (if b then ![⟨60581,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61088,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61305,![0,1,2,3,5,4]⟩,⟨61307,![0,1,2,3,5,4]⟩,⟨61309,![0,1,2,3,5,4]⟩,⟨61311,![0,1,2,3,5,4]⟩,⟨61313,![0,1,2,3,5,4]⟩,⟨61315,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60582,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61087,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61306,![0,1,2,3,5,4]⟩,⟨61308,![0,1,2,3,5,4]⟩,⟨61310,![0,1,2,3,5,4]⟩,⟨61312,![0,1,2,3,5,4]⟩,⟨61314,![0,1,2,3,5,4]⟩,⟨61316,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨35,5111,0,false,false,60582⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 35 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,4,9,10,12],
   fun i b => (if b then ![⟨60655,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61192,![0,2,3,4,5,1]⟩,⟨61344,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61459,![0,1,3,4,5,2]⟩,⟨61479,![0,1,3,4,5,2]⟩,⟨61497,![0,1,3,4,5,2]⟩,⟨61503,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61509,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60656,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61191,![0,2,3,4,5,1]⟩,⟨61343,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61460,![0,1,3,4,5,2]⟩,⟨61480,![0,1,3,4,5,2]⟩,⟨61498,![0,1,3,4,5,2]⟩,⟨61504,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61510,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 4,[⟨36,5117,5,false,true,76765⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 36 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,5,8,9,12],
   fun i b => (if b then ![⟨60669,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61228,![0,2,3,4,5,1]⟩,⟨61368,![0,2,3,4,5,1]⟩,⟨61450,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61519,![0,1,3,4,5,2]⟩,⟨61535,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61553,![0,1,2,3,5,4]⟩,⟨61555,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60670,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61227,![0,2,3,4,5,1]⟩,⟨61367,![0,2,3,4,5,1]⟩,⟨61449,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61520,![0,1,3,4,5,2]⟩,⟨61536,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61554,![0,1,2,3,5,4]⟩,⟨61556,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 4,[⟨37,5122,4,true,true,61450⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 37 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,5,9,10,12],
   fun i b => (if b then ![⟨60679,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61238,![0,2,3,4,5,1]⟩,⟨61378,![0,2,3,4,5,1]⟩,⟨61460,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61529,![0,1,3,4,5,2]⟩,⟨61545,![0,1,3,4,5,2]⟩,⟨61553,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61559,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60680,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61237,![0,2,3,4,5,1]⟩,⟨61377,![0,2,3,4,5,1]⟩,⟨61459,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61530,![0,1,3,4,5,2]⟩,⟨61546,![0,1,3,4,5,2]⟩,⟨61554,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61560,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 0,[⟨38,5125,0,false,false,60680⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 38 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![2,3,4,5,12],
   fun i b => (if b then ![⟨60729,![1,2,3,4,5,0]⟩,⟨61087,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61599,![0,1,2,3,5,4]⟩,⟨61601,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61603,![0,1,2,3,5,4]⟩,⟨61605,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60730,![1,2,3,4,5,0]⟩,⟨61088,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61600,![0,1,2,3,5,4]⟩,⟨61602,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61604,![0,1,2,3,5,4]⟩,⟨61606,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 0,[⟨39,5126,0,true,true,60729⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 39 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![2,3,4,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61610,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62306,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,2,3,4,5]⟩,⟨61609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 5,[⟨40,5129,6,true,true,62441⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 40 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![2,3,4,11,12],
   fun i b => (if b then ![⟨60735,![1,2,3,4,5,0]⟩,⟨61097,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61606,![0,1,2,4,5,3]⟩,⟨61612,![0,1,2,4,5,3]⟩,⟨61616,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61618,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60736,![1,2,3,4,5,0]⟩,⟨61098,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,1,2,4,5,3]⟩,⟨61611,![0,1,2,4,5,3]⟩,⟨61615,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61617,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 0,[⟨41,5130,0,true,true,60735⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 41 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![2,3,5,7,12],
   fun i b => (if b then ![⟨60739,![1,2,3,4,5,0]⟩,⟨61101,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61601,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61620,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61629,![0,1,2,3,5,4]⟩,⟨61631,![0,1,2,3,5,4]⟩,⟨61635,![0,1,2,3,5,4]⟩,⟨61637,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60740,![1,2,3,4,5,0]⟩,⟨61102,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61602,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61619,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61630,![0,1,2,3,5,4]⟩,⟨61632,![0,1,2,3,5,4]⟩,⟨61636,![0,1,2,3,5,4]⟩,⟨61638,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 2,[⟨42,5133,6,false,false,61629⟩]⟩,
   ⟨.column 4,[⟨43,5136,4,false,false,61602⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 42 2) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![2,3,5,11,12],
   fun i b => (if b then ![⟨60747,![1,2,3,4,5,0]⟩,⟨61111,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61628,![0,1,2,4,5,3]⟩,⟨61638,![0,1,2,4,5,3]⟩,⟨61642,![0,1,2,4,5,3]⟩,⟨61646,![0,1,2,4,5,3]⟩,⟨61648,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60748,![1,2,3,4,5,0]⟩,⟨61112,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61606,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61627,![0,1,2,4,5,3]⟩,⟨61637,![0,1,2,4,5,3]⟩,⟨61641,![0,1,2,4,5,3]⟩,⟨61645,![0,1,2,4,5,3]⟩,⟨61647,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 5,[⟨44,5142,4,false,false,80278⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 44 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![2,3,6,11,12],
   fun i b => (if b then ![⟨60753,![1,2,3,4,5,0]⟩,⟨61123,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61611,![0,1,3,4,5,2]⟩,⟨61627,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61656,![0,1,2,4,5,3]⟩,⟨61660,![0,1,2,4,5,3]⟩,⟨61664,![0,1,2,4,5,3]⟩,⟨61666,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60754,![1,2,3,4,5,0]⟩,⟨61124,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61612,![0,1,3,4,5,2]⟩,⟨61628,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61655,![0,1,2,4,5,3]⟩,⟨61659,![0,1,2,4,5,3]⟩,⟨61663,![0,1,2,4,5,3]⟩,⟨61665,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 4,[⟨45,5147,4,false,false,61612⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 45 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover67, ``cover7, ``cover8, ``cover75, ``cover9, ``cover10, ``cover81, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover99, ``cover19, ``cover20, ``cover21, ``cover22, ``cover23, ``cover119, ``cover24, ``cover126, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame38 : Frame :=
  ⟨![2,3,10,11,12],
   fun i b => (if b then ![⟨60771,![1,2,3,4,5,0]⟩,⟨61147,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61617,![0,1,3,4,5,2]⟩,⟨61647,![0,1,3,4,5,2]⟩,⟨61665,![0,1,3,4,5,2]⟩,⟨61675,![0,1,3,4,5,2]⟩,⟨61677,![0,1,3,4,5,2]⟩,⟨61679,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60772,![1,2,3,4,5,0]⟩,⟨61148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61618,![0,1,3,4,5,2]⟩,⟨61648,![0,1,3,4,5,2]⟩,⟨61666,![0,1,3,4,5,2]⟩,⟨61676,![0,1,3,4,5,2]⟩,⟨61678,![0,1,3,4,5,2]⟩,⟨61680,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 0,[⟨46,5150,0,true,true,60771⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 46 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![2,4,6,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61163,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61608,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61681,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61711,![0,1,2,3,5,4]⟩,⟨61713,![0,1,2,3,5,4]⟩,⟨61715,![0,1,2,3,5,4]⟩,⟨61717,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61164,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61607,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61682,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61712,![0,1,2,3,5,4]⟩,⟨61714,![0,1,2,3,5,4]⟩,⟨61716,![0,1,2,3,5,4]⟩,⟨61718,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 5,[⟨47,5155,5,true,true,61681⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 47 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![2,4,7,10,12],
   fun i b => (if b then ![⟨60787,![1,2,3,4,5,0]⟩,⟨61183,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61614,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61697,![0,1,3,4,5,2]⟩,⟨61715,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61730,![0,1,2,4,5,3]⟩,⟨61734,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61737,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60788,![1,2,3,4,5,0]⟩,⟨61184,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61613,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61698,![0,1,3,4,5,2]⟩,⟨61716,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61729,![0,1,2,4,5,3]⟩,⟨61733,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61738,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 3,[⟨48,5156,6,true,true,61733⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 48 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![2,6,7,11,12],
   fun i b => (if b then ![⟨60843,![1,2,3,4,5,0]⟩,⟨61257,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61656,![0,2,3,4,5,1]⟩,⟨61718,![0,2,3,4,5,1]⟩,⟨61754,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61808,![0,1,2,4,5,3]⟩,⟨61812,![0,1,2,4,5,3]⟩,⟨61814,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60844,![1,2,3,4,5,0]⟩,⟨61258,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61655,![0,2,3,4,5,1]⟩,⟨61717,![0,2,3,4,5,1]⟩,⟨61753,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61807,![0,1,2,4,5,3]⟩,⟨61811,![0,1,2,4,5,3]⟩,⟨61813,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 3,[⟨49,5159,3,true,true,61656⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 49 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![2,7,8,9,10],
   fun i b => (if b then ![⟨60855,![1,2,3,4,5,0]⟩,⟨61275,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61770,![0,2,3,4,5,1]⟩,⟨61800,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61826,![0,1,2,3,4,5]⟩,⟨61828,![0,1,2,3,4,5]⟩]
        else ![⟨60856,![1,2,3,4,5,0]⟩,⟨61276,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61769,![0,2,3,4,5,1]⟩,⟨61799,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61825,![0,1,2,3,4,5]⟩,⟨61827,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 4,[⟨50,5163,5,true,false,84027⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 50 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,7,9,10,12],
   fun i b => (if b then ![⟨60865,![1,2,3,4,5,0]⟩,⟨61289,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61672,![0,2,3,4,5,1]⟩,⟨61734,![0,2,3,4,5,1]⟩,⟨61784,![0,2,3,4,5,1]⟩,⟨61810,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61827,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61833,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60866,![1,2,3,4,5,0]⟩,⟨61290,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61671,![0,2,3,4,5,1]⟩,⟨61733,![0,2,3,4,5,1]⟩,⟨61783,![0,2,3,4,5,1]⟩,⟨61809,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61828,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61834,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 0,[⟨51,5166,0,false,false,60866⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 51 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![3,4,5,7,12],
   fun i b => (if b then ![⟨60881,![1,2,3,4,5,0]⟩,⟨61307,![1,2,3,4,5,0]⟩,⟨61601,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61838,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61845,![0,1,2,3,5,4]⟩,⟨61847,![0,1,2,3,5,4]⟩,⟨61849,![0,1,2,3,5,4]⟩,⟨61851,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60882,![1,2,3,4,5,0]⟩,⟨61308,![1,2,3,4,5,0]⟩,⟨61602,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61837,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61846,![0,1,2,3,5,4]⟩,⟨61848,![0,1,2,3,5,4]⟩,⟨61850,![0,1,2,3,5,4]⟩,⟨61852,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 2,[⟨52,5167,6,false,false,61845⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 52 1) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![3,5,7,8,12],
   fun i b => (if b then ![⟨60915,![1,2,3,4,5,0]⟩,⟨61359,![1,2,3,4,5,0]⟩,⟨61629,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61846,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61895,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61915,![0,1,2,3,5,4]⟩,⟨61919,![0,1,2,3,5,4]⟩,⟨61921,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60916,![1,2,3,4,5,0]⟩,⟨61360,![1,2,3,4,5,0]⟩,⟨61630,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61845,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61896,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61916,![0,1,2,3,5,4]⟩,⟨61920,![0,1,2,3,5,4]⟩,⟨61922,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 3,[⟨53,5172,6,true,true,61916⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 53 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![5,7,8,9,12],
   fun i b => (if b then ![⟨61033,![1,2,3,4,5,0]⟩,⟨61535,![1,2,3,4,5,0]⟩,⟨61773,![1,2,3,4,5,0]⟩,⟨61915,![1,2,3,4,5,0]⟩,⟨61989,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62044,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,2,3,5,4]⟩,⟨62071,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨61034,![1,2,3,4,5,0]⟩,⟨61536,![1,2,3,4,5,0]⟩,⟨61774,![1,2,3,4,5,0]⟩,⟨61916,![1,2,3,4,5,0]⟩,⟨61990,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62043,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,3,5,4]⟩,⟨62072,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 4,[⟨54,5177,4,false,false,61990⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 54 1) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,4,5]⟩,⟨62095,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62096,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 1,[⟨68,5204,6,false,false,60504⟩]⟩,
   ⟨.face 2,[⟨69,5205,4,false,true,401⟩,⟨70,5206,4,true,true,17⟩,⟨71,5207,6,false,false,60504⟩]⟩,
   ⟨.face 8,[⟨72,5210,6,false,false,60504⟩]⟩,
   ⟨.face 10,[⟨73,5213,6,false,false,60504⟩]⟩,
   ⟨.face 26,[⟨74,5216,6,false,false,60504⟩]⟩,
   ⟨.face 28,[⟨75,5221,4,true,true,77⟩,⟨76,5222,6,true,true,60503⟩]⟩,
   ⟨.face 29,[⟨77,5229,4,true,true,83⟩]⟩,
   ⟨.face 30,[⟨78,5234,4,true,true,89⟩,⟨79,5235,6,true,true,60503⟩]⟩,
   ⟨.face 32,[⟨80,5238,4,false,true,581⟩,⟨81,5239,6,false,false,60504⟩]⟩,
   ⟨.face 34,[⟨82,5245,4,false,true,593⟩,⟨83,5246,4,true,true,209⟩,⟨84,5247,6,false,false,60504⟩]⟩,
   ⟨.face 48,[⟨85,5250,4,true,true,197⟩]⟩,
   ⟨.face 50,[⟨86,5255,4,true,true,209⟩,⟨87,5256,6,false,false,60504⟩]⟩,
   ⟨.face 60,[⟨88,5263,4,true,true,269⟩,⟨89,5264,6,true,true,60503⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 68 22) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,3,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,2,3,4,5]⟩,⟨62101,![0,1,2,3,4,5]⟩,⟨62102,![0,1,2,3,4,5]⟩,⟨62103,![0,1,2,3,4,5]⟩,⟨60507,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 30,[⟨90,5271,6,false,false,60508⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 90 1) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,5,4]⟩,⟨62102,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,3,5,4]⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 17,[⟨91,5274,5,false,false,108⟩]⟩,
   ⟨.face 18,[⟨92,5277,5,true,false,498⟩,⟨93,5278,6,true,true,60513⟩]⟩,
   ⟨.face 24,[⟨94,5281,6,true,true,60513⟩]⟩,
   ⟨.face 28,[⟨95,5286,5,false,false,174⟩,⟨96,5287,6,false,false,60514⟩]⟩,
   ⟨.face 34,[⟨97,5292,5,true,false,402⟩,⟨98,5293,6,true,true,60513⟩]⟩,
   ⟨.face 49,[⟨99,5296,6,true,true,60513⟩]⟩,
   ⟨.face 50,[⟨100,5299,5,false,false,114⟩]⟩,
   ⟨.face 56,[⟨101,5304,5,false,false,150⟩,⟨102,5305,6,true,true,60513⟩]⟩,
   ⟨.face 58,[⟨103,5310,6,true,true,60513⟩]⟩,
   ⟨.face 60,[⟨104,5315,5,false,false,174⟩,⟨105,5316,6,false,false,60514⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 91 15) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,3,5,4]⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨62107,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,5,4]⟩,⟨62099,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 16,[⟨106,5319,4,false,true,389⟩]⟩,
   ⟨.face 49,[⟨107,5322,6,false,false,60516⟩]⟩,
   ⟨.face 60,[⟨108,5327,4,true,true,269⟩,⟨109,5328,6,true,true,60515⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 106 4) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,4,5]⟩,⟨62110,![0,1,2,3,4,5]⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 1,[⟨110,5329,3,false,false,10⟩,⟨111,5330,6,true,true,60517⟩]⟩,
   ⟨.face 2,[⟨112,5331,3,false,false,16⟩,⟨113,5332,6,true,true,60517⟩]⟩,
   ⟨.face 3,[⟨114,5333,3,false,false,22⟩,⟨115,5334,6,true,true,60517⟩]⟩,
   ⟨.face 16,[⟨116,5339,3,false,false,100⟩,⟨117,5340,6,true,true,60517⟩]⟩,
   ⟨.face 17,[⟨118,5343,6,true,true,60517⟩]⟩,
   ⟨.face 18,[⟨119,5346,6,true,true,60517⟩]⟩,
   ⟨.face 19,[⟨120,5349,6,true,true,60517⟩]⟩,
   ⟨.face 24,[⟨121,5352,3,false,false,100⟩]⟩,
   ⟨.face 26,[⟨122,5355,3,false,false,112⟩]⟩,
   ⟨.face 29,[⟨123,5360,3,false,false,130⟩]⟩,
   ⟨.face 34,[⟨124,5363,6,true,true,60517⟩]⟩,
   ⟨.face 35,[⟨125,5366,6,true,true,60517⟩]⟩,
   ⟨.face 43,[⟨126,5369,6,true,true,60517⟩]⟩,
   ⟨.face 48,[⟨127,5374,6,true,true,60517⟩]⟩,
   ⟨.face 50,[⟨128,5379,6,true,true,60517⟩]⟩,
   ⟨.face 58,[⟨129,5384,6,true,true,60517⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 110 20) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62114,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62110,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 1,[⟨131,5391,6,true,true,60527⟩]⟩,
   ⟨.face 33,[⟨132,5392,3,false,false,202⟩,⟨133,5393,6,true,true,60527⟩]⟩,
   ⟨.face 34,[⟨134,5396,6,true,true,60527⟩]⟩,
   ⟨.face 35,[⟨135,5399,6,true,true,60527⟩]⟩,
   ⟨.face 45,[⟨136,5402,3,false,false,226⟩]⟩,
   ⟨.face 48,[⟨137,5405,6,true,true,60527⟩]⟩,
   ⟨.face 56,[⟨138,5408,3,false,false,292⟩]⟩,
   ⟨.face 57,[⟨139,5411,3,false,false,298⟩]⟩,
   ⟨.face 60,[⟨140,5416,3,false,false,316⟩]⟩,
   ⟨.face 61,[⟨141,5421,3,false,false,322⟩]⟩]

theorem match54 : passed cols frame53 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 131 11) :=
  (batch columns_checked frame53_checked match54).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62125,![0,1,2,3,4,5]⟩,⟨60535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 2,[⟨142,5424,4,false,false,17⟩]⟩,
   ⟨.face 9,[⟨143,5427,4,true,false,443⟩,⟨144,5428,6,true,true,60535⟩]⟩,
   ⟨.face 10,[⟨145,5429,4,true,false,449⟩,⟨146,5430,6,true,true,60535⟩]⟩,
   ⟨.face 11,[⟨147,5433,4,true,false,455⟩,⟨148,5434,6,true,true,60535⟩]⟩,
   ⟨.face 16,[⟨149,5437,4,false,false,5⟩]⟩,
   ⟨.face 40,[⟨150,5440,6,true,true,60535⟩]⟩,
   ⟨.face 50,[⟨151,5445,4,false,false,209⟩,⟨152,5446,6,false,false,60536⟩]⟩,
   ⟨.face 58,[⟨153,5451,4,false,false,257⟩,⟨154,5452,6,true,true,60535⟩]⟩]

theorem match55 : passed cols frame54 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 142 13) :=
  (batch columns_checked frame54_checked match55).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62109,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60538,![0,1,2,3,4,5]⟩,⟨60540,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60537,![0,1,2,3,4,5]⟩,⟨60539,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 0,[⟨155,5455,3,true,true,4⟩]⟩,
   ⟨.face 17,[⟨156,5460,3,true,true,106⟩,⟨157,5461,6,false,false,60540⟩]⟩,
   ⟨.face 18,[⟨158,5462,3,false,true,496⟩,⟨159,5463,3,true,true,112⟩,⟨160,5464,6,false,false,60540⟩]⟩,
   ⟨.face 20,[⟨161,5467,6,false,false,60540⟩]⟩,
   ⟨.face 27,[⟨162,5470,6,false,false,60540⟩]⟩,
   ⟨.face 28,[⟨163,5473,3,true,true,124⟩]⟩,
   ⟨.face 29,[⟨164,5478,3,true,true,130⟩]⟩,
   ⟨.face 30,[⟨165,5481,3,true,true,136⟩,⟨166,5482,6,true,true,60539⟩]⟩]

theorem match56 : passed cols frame55 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 155 12) :=
  (batch columns_checked frame55_checked match56).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,4,5,3]⟩,⟨62110,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,5,4]⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60542,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60541,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 0,[⟨167,5486,3,true,true,101476⟩]⟩,
   ⟨.face 34,[⟨168,5491,6,false,false,60542⟩]⟩]

theorem match57 : passed cols frame56 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 167 2) :=
  (batch columns_checked frame56_checked match57).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,4,5,3]⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 25,[⟨169,5494,6,true,true,60575⟩]⟩,
   ⟨.face 60,[⟨170,5496,2,false,false,111426⟩]⟩]

theorem match58 : passed cols frame57 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 169 2) :=
  (batch columns_checked frame57_checked match58).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,4,5,3]⟩,⟨60568,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62125,![0,1,2,4,5,3]⟩,⟨62133,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60567,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 42,[⟨171,5499,4,true,true,257⟩]⟩,
   ⟨.face 57,[⟨172,5502,6,false,false,60578⟩]⟩]

theorem match59 : passed cols frame58 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 171 2) :=
  (batch columns_checked frame58_checked match59).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60538,![0,1,2,4,5,3]⟩,⟨62134,![0,1,2,4,5,3]⟩,⟨60560,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62118,![0,1,2,4,5,3]⟩,⟨60537,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60559,![0,1,2,4,5,3]⟩,⟨62139,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 52,[⟨173,5505,6,true,true,60579⟩]⟩,
   ⟨.face 57,[⟨174,5508,6,true,true,60579⟩]⟩]

theorem match60 : passed cols frame59 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 173 2) :=
  (batch columns_checked frame59_checked match60).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 1,[⟨175,5509,2,true,true,9⟩,⟨176,5510,6,false,false,60582⟩]⟩,
   ⟨.face 2,[⟨177,5511,2,true,true,15⟩]⟩,
   ⟨.face 3,[⟨178,5512,2,true,true,21⟩]⟩,
   ⟨.face 8,[⟨179,5515,2,true,true,51⟩]⟩,
   ⟨.face 9,[⟨180,5518,2,true,true,57⟩]⟩,
   ⟨.face 16,[⟨181,5519,2,true,true,99⟩]⟩,
   ⟨.face 17,[⟨182,5520,2,true,true,105⟩]⟩,
   ⟨.face 18,[⟨183,5521,2,true,true,111⟩]⟩,
   ⟨.face 19,[⟨184,5522,2,true,true,117⟩]⟩,
   ⟨.face 25,[⟨185,5525,2,true,true,153⟩]⟩,
   ⟨.face 27,[⟨186,5528,2,true,true,165⟩]⟩,
   ⟨.face 31,[⟨187,5531,2,true,true,165⟩]⟩,
   ⟨.face 32,[⟨188,5532,2,true,true,195⟩]⟩,
   ⟨.face 33,[⟨189,5533,2,true,true,201⟩]⟩,
   ⟨.face 34,[⟨190,5534,2,true,true,207⟩,⟨191,5535,6,false,false,60582⟩]⟩,
   ⟨.face 35,[⟨192,5536,2,true,true,213⟩]⟩,
   ⟨.face 48,[⟨193,5537,2,true,true,291⟩]⟩,
   ⟨.face 49,[⟨194,5538,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨195,5539,2,true,true,303⟩,⟨196,5540,6,false,false,60582⟩]⟩,
   ⟨.face 51,[⟨197,5541,2,true,true,309⟩]⟩,
   ⟨.face 56,[⟨198,5544,2,true,true,339⟩]⟩,
   ⟨.face 58,[⟨199,5547,2,true,true,351⟩]⟩,
   ⟨.face 59,[⟨200,5550,2,true,true,357⟩]⟩]

theorem match61 : passed cols frame60 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 175 26) :=
  (batch columns_checked frame60_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover38, ``cover39, ``cover40, ``cover41, ``cover42, ``cover43, ``cover44, ``cover45, ``cover46, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame61 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62149,![0,1,2,3,4,5]⟩,⟨60596,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 2,[⟨201,5553,6,false,false,60596⟩]⟩,
   ⟨.face 6,[⟨202,5554,4,false,true,425⟩,⟨203,5555,4,true,true,41⟩,⟨204,5556,6,false,false,60596⟩]⟩,
   ⟨.face 21,[⟨205,5559,6,false,false,60596⟩]⟩,
   ⟨.face 28,[⟨206,5562,4,true,true,77⟩,⟨207,5563,6,true,true,60595⟩]⟩,
   ⟨.face 52,[⟨208,5566,4,true,true,221⟩]⟩,
   ⟨.face 60,[⟨209,5571,4,true,true,269⟩]⟩]

theorem match62 : passed cols frame61 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 201 9) :=
  (batch columns_checked frame61_checked match62).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,3,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62150,![0,1,2,3,4,5]⟩,⟨62151,![0,1,2,3,4,5]⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 30,[⟨210,5576,6,false,false,60598⟩]⟩,
   ⟨.face 58,[⟨211,5583,6,false,false,60598⟩]⟩]

theorem match63 : passed cols frame62 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 210 2) :=
  (batch columns_checked frame62_checked match63).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60624,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨62159,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60623,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 22,[⟨212,5586,6,false,false,60624⟩]⟩,
   ⟨.face 53,[⟨213,5589,6,false,false,60624⟩]⟩,
   ⟨.face 60,[⟨214,5592,5,true,true,174⟩]⟩]

theorem match64 : passed cols frame63 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 212 3) :=
  (batch columns_checked frame63_checked match64).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨62155,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62164,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 53,[⟨215,5595,6,true,true,60625⟩]⟩]

theorem match65 : passed cols frame64 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 215 1) :=
  (batch columns_checked frame64_checked match65).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,3,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,4,5,3]⟩,⟨62161,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60628,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62144,![0,1,2,4,5,3]⟩,⟨62150,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62165,![0,1,2,3,4,5]⟩,⟨60627,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 10,[⟨216,5604,6,true,true,60627⟩]⟩,
   ⟨.face 28,[⟨217,5609,6,false,false,60628⟩]⟩,
   ⟨.face 60,[⟨218,5613,5,false,false,123830⟩]⟩]

theorem match66 : passed cols frame65 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 216 3) :=
  (batch columns_checked frame65_checked match66).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62166,![0,1,2,3,4,5]⟩,⟨62167,![0,1,2,3,4,5]⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 5,[⟨221,5618,3,false,false,34⟩]⟩,
   ⟨.face 6,[⟨222,5619,3,false,false,40⟩,⟨223,5620,6,true,true,60633⟩]⟩,
   ⟨.face 7,[⟨224,5621,3,false,false,46⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 221 4) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62140,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62168,![0,1,2,3,4,5]⟩,⟨62169,![0,1,2,3,4,5]⟩,⟨60635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 9,[⟨225,5622,2,true,true,57⟩,⟨226,5623,6,false,false,60636⟩]⟩,
   ⟨.face 10,[⟨227,5624,2,true,true,63⟩,⟨228,5625,6,false,false,60636⟩]⟩,
   ⟨.face 11,[⟨229,5626,2,true,true,69⟩,⟨230,5627,6,false,false,60636⟩]⟩,
   ⟨.face 24,[⟨231,5633,2,true,true,147⟩,⟨232,5634,6,false,false,60636⟩]⟩,
   ⟨.face 25,[⟨233,5639,2,true,true,153⟩,⟨234,5640,6,false,false,60636⟩]⟩,
   ⟨.face 26,[⟨235,5643,6,false,false,60636⟩]⟩,
   ⟨.face 27,[⟨236,5647,2,true,true,165⟩]⟩,
   ⟨.face 28,[⟨237,5650,2,true,true,147⟩]⟩,
   ⟨.face 29,[⟨238,5653,6,false,false,60636⟩]⟩,
   ⟨.face 31,[⟨239,5656,6,false,false,60636⟩]⟩,
   ⟨.face 34,[⟨240,5661,6,false,false,60636⟩]⟩,
   ⟨.face 42,[⟨241,5664,6,false,false,60636⟩]⟩,
   ⟨.face 43,[⟨242,5667,6,false,false,60636⟩]⟩,
   ⟨.face 46,[⟨243,5670,6,false,false,60636⟩]⟩,
   ⟨.face 50,[⟨244,5677,6,false,false,60636⟩]⟩,
   ⟨.face 58,[⟨245,5682,6,false,false,60636⟩]⟩,
   ⟨.face 60,[⟨246,5687,6,false,false,60636⟩]⟩]

theorem match69 : passed cols frame67 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 225 22) :=
  (batch columns_checked frame67_checked match69).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62167,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 37,[⟨247,5688,6,false,false,60654⟩]⟩,
   ⟨.face 38,[⟨248,5691,6,false,false,60654⟩]⟩,
   ⟨.face 39,[⟨249,5694,6,false,false,60654⟩]⟩]

theorem match70 : passed cols frame68 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 247 3) :=
  (batch columns_checked frame68_checked match70).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,4,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨62175,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,3,4,5]⟩,⟨60655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 56,[⟨250,5698,5,false,false,130710⟩]⟩,
   ⟨.face 60,[⟨251,5702,5,false,false,130750⟩]⟩]

theorem match71 : passed cols frame69 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 250 2) :=
  (batch columns_checked frame69_checked match71).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60658,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62145,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62169,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60657,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 29,[⟨252,5707,2,false,false,153⟩]⟩,
   ⟨.face 33,[⟨253,5710,6,true,true,60657⟩]⟩,
   ⟨.face 34,[⟨254,5715,6,true,true,60657⟩]⟩,
   ⟨.face 35,[⟨255,5720,6,true,true,60657⟩]⟩,
   ⟨.face 41,[⟨256,5721,2,false,false,249⟩,⟨257,5722,6,true,true,60657⟩]⟩,
   ⟨.face 42,[⟨258,5725,6,true,true,60657⟩]⟩,
   ⟨.face 43,[⟨259,5728,6,true,true,60657⟩]⟩,
   ⟨.face 56,[⟨260,5731,6,true,true,60657⟩]⟩,
   ⟨.face 60,[⟨261,5734,2,false,false,339⟩]⟩,
   ⟨.face 61,[⟨262,5737,2,false,false,345⟩]⟩]

theorem match72 : passed cols frame70 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 252 11) :=
  (batch columns_checked frame70_checked match72).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62183,![0,1,2,3,4,5]⟩,⟨60670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,3,4,5,2]⟩,⟨62148,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62178,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 13,[⟨263,5740,6,false,false,60670⟩]⟩,
   ⟨.face 14,[⟨264,5741,4,false,true,473⟩,⟨265,5742,4,true,true,89⟩,⟨266,5743,6,false,false,60670⟩]⟩,
   ⟨.face 20,[⟨267,5746,4,false,true,413⟩,⟨268,5747,6,false,false,60670⟩]⟩,
   ⟨.face 29,[⟨269,5750,6,false,false,60670⟩]⟩,
   ⟨.face 44,[⟨270,5753,4,false,true,653⟩,⟨271,5754,6,false,false,60670⟩]⟩]

theorem match73 : passed cols frame71 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 263 9) :=
  (batch columns_checked frame71_checked match73).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62179,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60672,![0,1,2,3,4,5]⟩,⟨60674,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62166,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60671,![0,1,2,3,4,5]⟩,⟨60673,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 22,[⟨272,5755,3,false,false,136⟩,⟨273,5756,3,true,false,520⟩,⟨274,5757,6,true,true,60673⟩]⟩,
   ⟨.face 24,[⟨275,5760,3,true,false,484⟩,⟨276,5761,6,true,true,60673⟩]⟩,
   ⟨.face 26,[⟨277,5764,6,true,true,60673⟩]⟩,
   ⟨.face 31,[⟨278,5767,6,true,true,60673⟩]⟩]

theorem match74 : passed cols frame72 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 272 7) :=
  (batch columns_checked frame72_checked match74).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,3,4,5,2]⟩,⟨62151,![0,1,3,4,5,2]⟩,⟨62169,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62183,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60677,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60682,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62182,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60678,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60681,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 34,[⟨292,5809,6,false,false,60682⟩]⟩]

theorem match76 : passed cols frame73 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 292 1) :=
  (batch columns_checked frame73_checked match76).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩,⟨60716,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,3,4,5,2]⟩,⟨62161,![0,1,3,4,5,2]⟩,⟨62173,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62193,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60713,![0,1,2,3,4,5]⟩,⟨60715,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 16,[⟨293,5814,6,true,true,60715⟩]⟩,
   ⟨.face 18,[⟨294,5819,6,true,true,60715⟩]⟩,
   ⟨.face 20,[⟨295,5824,6,true,true,60715⟩]⟩,
   ⟨.face 26,[⟨296,5827,6,true,true,60715⟩]⟩,
   ⟨.face 60,[⟨297,5831,5,false,false,146238⟩]⟩]

theorem match77 : passed cols frame74 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 293 5) :=
  (batch columns_checked frame74_checked match77).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,3,4,5,2]⟩,⟨62163,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨62193,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62175,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 30,[⟨298,5834,6,true,true,60721⟩]⟩,
   ⟨.face 52,[⟨299,5837,6,true,true,60721⟩]⟩,
   ⟨.face 61,[⟨300,5840,6,true,true,60721⟩]⟩]

theorem match78 : passed cols frame75 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 298 3) :=
  (batch columns_checked frame75_checked match78).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,3,4,5,2]⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62183,![0,1,3,4,5,2]⟩,⟨62190,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 52,[⟨301,5843,6,false,false,60724⟩]⟩,
   ⟨.face 61,[⟨302,5846,6,false,false,60724⟩]⟩]

theorem match79 : passed cols frame76 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 301 2) :=
  (batch columns_checked frame76_checked match79).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60671,![0,1,3,4,5,2]⟩,⟨62191,![0,1,3,4,5,2]⟩,⟨60707,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60726,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨60672,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60708,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60725,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 56,[⟨303,5849,6,true,true,60725⟩]⟩,
   ⟨.face 61,[⟨304,5852,6,true,true,60725⟩]⟩]

theorem match80 : passed cols frame77 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 303 2) :=
  (batch columns_checked frame77_checked match80).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62091,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60732,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60731,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 3,[⟨341,5902,5,false,true,408⟩,⟨342,5903,5,true,true,24⟩,⟨343,5904,6,false,false,60732⟩]⟩,
   ⟨.face 6,[⟨344,5905,5,true,true,42⟩,⟨345,5906,6,false,false,60732⟩]⟩,
   ⟨.face 7,[⟨346,5907,6,false,false,60732⟩]⟩,
   ⟨.face 10,[⟨347,5908,5,true,true,66⟩,⟨348,5909,6,false,false,60732⟩,⟨349,5910,6,true,true,60731⟩]⟩,
   ⟨.face 11,[⟨350,5911,5,false,true,456⟩,⟨351,5912,5,true,true,72⟩,⟨352,5913,6,false,false,60732⟩]⟩,
   ⟨.face 12,[⟨353,5916,5,true,true,78⟩]⟩,
   ⟨.face 13,[⟨354,5919,5,true,true,84⟩]⟩,
   ⟨.face 14,[⟨355,5920,5,true,true,90⟩,⟨356,5921,6,false,false,60732⟩]⟩,
   ⟨.face 15,[⟨357,5922,5,true,true,96⟩,⟨358,5923,6,false,false,60732⟩]⟩,
   ⟨.face 18,[⟨359,5926,6,false,false,60732⟩]⟩,
   ⟨.face 22,[⟨360,5929,6,false,false,60732⟩]⟩,
   ⟨.face 26,[⟨361,5934,5,true,true,162⟩,⟨362,5935,6,false,false,60732⟩]⟩,
   ⟨.face 27,[⟨363,5938,6,false,false,60732⟩]⟩,
   ⟨.face 30,[⟨364,5941,6,false,false,60732⟩]⟩,
   ⟨.face 50,[⟨365,5946,5,true,true,114⟩,⟨366,5947,6,false,false,60732⟩,⟨367,5948,6,true,true,60731⟩]⟩,
   ⟨.face 54,[⟨368,5951,5,true,true,138⟩]⟩,
   ⟨.face 58,[⟨369,5954,5,true,true,162⟩]⟩,
   ⟨.face 59,[⟨370,5959,5,true,true,168⟩,⟨371,5960,6,false,false,60732⟩]⟩,
   ⟨.face 62,[⟨372,5965,5,true,true,186⟩,⟨373,5966,6,false,false,60732⟩]⟩]

theorem match83 : passed cols frame79 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 341 33) :=
  (batch columns_checked frame79_checked match83).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 33,[⟨374,5967,1,true,false,584⟩,⟨375,5968,6,true,true,60735⟩]⟩,
   ⟨.face 36,[⟨376,5969,1,true,false,602⟩,⟨377,5970,6,true,true,60735⟩]⟩,
   ⟨.face 37,[⟨378,5971,1,true,false,608⟩,⟨379,5972,6,true,true,60735⟩]⟩,
   ⟨.face 40,[⟨380,5973,1,true,false,626⟩,⟨381,5974,6,true,true,60735⟩]⟩,
   ⟨.face 41,[⟨382,5975,1,true,false,632⟩,⟨383,5976,6,true,true,60735⟩]⟩,
   ⟨.face 44,[⟨384,5977,6,true,true,60735⟩]⟩,
   ⟨.face 45,[⟨385,5978,6,true,true,60735⟩]⟩,
   ⟨.face 48,[⟨386,5981,6,true,true,60735⟩]⟩,
   ⟨.face 49,[⟨387,5984,6,true,true,60735⟩]⟩,
   ⟨.face 50,[⟨388,5987,6,true,true,60735⟩]⟩,
   ⟨.face 54,[⟨389,5990,6,true,true,60735⟩]⟩,
   ⟨.face 58,[⟨390,5993,6,true,true,60735⟩]⟩,
   ⟨.face 63,[⟨391,5996,1,false,false,368⟩]⟩]

theorem match84 : passed cols frame80 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 374 18) :=
  (batch columns_checked frame80_checked match84).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60740,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,3,4,5]⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62202,![0,1,2,3,4,5]⟩,⟨60739,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 30,[⟨392,6001,4,false,false,89⟩]⟩]

theorem match85 : passed cols frame81 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 392 1) :=
  (batch columns_checked frame81_checked match85).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62096,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62199,![0,1,2,3,5,4]⟩,⟨62202,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60748,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,5,4]⟩,⟨62204,![0,1,2,3,5,4]⟩,⟨62205,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60747,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 34,[⟨393,6006,6,true,true,60747⟩]⟩]

theorem match86 : passed cols frame82 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 393 1) :=
  (batch columns_checked frame82_checked match86).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover62, ``cover63, ``cover64, ``cover65, ``cover66, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover83, ``cover84, ``cover85, ``cover86] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumPacked1725_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1725

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame83 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60760,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62102,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62209,![0,1,2,3,5,4]⟩,⟨62211,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60759,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 2,[⟨394,6009,5,false,false,18⟩]⟩,
   ⟨.face 16,[⟨395,6012,5,false,false,102⟩]⟩,
   ⟨.face 28,[⟨396,6019,5,false,false,174⟩]⟩,
   ⟨.face 30,[⟨397,6024,5,false,false,186⟩,⟨398,6025,6,false,false,60760⟩]⟩,
   ⟨.face 34,[⟨399,6028,5,true,false,402⟩]⟩,
   ⟨.face 58,[⟨400,6031,5,true,false,546⟩,⟨401,6032,6,true,true,60759⟩]⟩,
   ⟨.face 60,[⟨402,6039,5,false,false,174⟩]⟩]

theorem match87 : passed cols frame83 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 394 9) :=
  (batch columns_checked frame83_checked match87).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62210,![0,1,2,3,5,4]⟩,⟨62212,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60762,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62103,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,4,5,3]⟩,⟨62207,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60761,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 2,[⟨403,6042,6,false,false,60762⟩]⟩,
   ⟨.face 18,[⟨404,6047,4,true,true,17⟩,⟨405,6048,6,false,false,60762⟩]⟩,
   ⟨.face 32,[⟨406,6051,4,false,true,581⟩,⟨407,6052,6,false,false,60762⟩]⟩,
   ⟨.face 42,[⟨408,6055,4,true,true,257⟩]⟩,
   ⟨.face 58,[⟨409,6058,4,false,true,641⟩,⟨410,6059,6,false,false,60762⟩]⟩]

theorem match88 : passed cols frame84 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 403 8) :=
  (batch columns_checked frame84_checked match88).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,4,5,3]⟩,⟨62205,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,2,4,5,3]⟩,⟨62214,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 0,[⟨411,6064,1,false,false,2⟩]⟩,
   ⟨.face 34,[⟨412,6067,1,false,false,194⟩]⟩,
   ⟨.face 49,[⟨413,6072,1,false,false,296⟩,⟨414,6073,6,true,true,60771⟩]⟩,
   ⟨.face 56,[⟨415,6076,6,true,true,60771⟩]⟩]

theorem match89 : passed cols frame85 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 411 5) :=
  (batch columns_checked frame85_checked match89).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60774,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,3,4,5]⟩,⟨62217,![0,1,2,3,4,5]⟩,⟨60773,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 1,[⟨416,6077,6,false,false,60774⟩]⟩,
   ⟨.face 3,[⟨417,6078,6,false,false,60774⟩]⟩,
   ⟨.face 19,[⟨418,6081,6,false,false,60774⟩]⟩,
   ⟨.face 25,[⟨419,6084,3,true,true,106⟩]⟩,
   ⟨.face 50,[⟨420,6089,6,false,false,60774⟩]⟩]

theorem match90 : passed cols frame86 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 416 5) :=
  (batch columns_checked frame86_checked match90).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62112,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60786,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60785,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 2,[⟨421,6090,6,false,false,60786⟩]⟩,
   ⟨.face 3,[⟨422,6091,6,false,false,60786⟩]⟩,
   ⟨.face 11,[⟨423,6092,6,false,false,60786⟩]⟩,
   ⟨.face 14,[⟨424,6093,6,false,false,60786⟩]⟩]

theorem match91 : passed cols frame87 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 421 4) :=
  (batch columns_checked frame87_checked match91).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62224,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60790,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62114,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62217,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60789,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 2,[⟨425,6096,3,false,false,16⟩]⟩,
   ⟨.face 3,[⟨426,6099,3,false,false,22⟩]⟩,
   ⟨.face 14,[⟨427,6104,3,false,false,40⟩]⟩,
   ⟨.face 32,[⟨428,6107,3,false,false,196⟩]⟩,
   ⟨.face 33,[⟨429,6110,3,false,false,202⟩]⟩,
   ⟨.face 35,[⟨430,6111,3,false,false,214⟩,⟨431,6112,6,true,true,60789⟩]⟩,
   ⟨.face 46,[⟨432,6115,3,false,false,232⟩]⟩,
   ⟨.face 48,[⟨433,6120,6,true,true,60789⟩]⟩,
   ⟨.face 50,[⟨434,6125,3,false,false,304⟩,⟨435,6126,6,true,true,60789⟩]⟩,
   ⟨.face 58,[⟨436,6129,6,true,true,60789⟩]⟩,
   ⟨.face 59,[⟨437,6132,3,false,false,310⟩]⟩]

theorem match92 : passed cols frame88 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 425 13) :=
  (batch columns_checked frame88_checked match92).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60800,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62118,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62197,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62224,![0,1,2,4,5,3]⟩,⟨62225,![0,1,2,4,5,3]⟩,⟨62226,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 49,[⟨438,6136,3,true,false,166095⟩]⟩,
   ⟨.face 63,[⟨439,6143,6,false,false,60800⟩]⟩]

theorem match93 : passed cols frame89 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 438 2) :=
  (batch columns_checked frame89_checked match93).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60811,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60812,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62236,![0,1,2,3,4,5]⟩,⟨60815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 8,[⟨440,6144,6,true,true,60815⟩]⟩,
   ⟨.face 11,[⟨441,6147,6,true,true,60815⟩]⟩]

theorem match94 : passed cols frame90 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 440 2) :=
  (batch columns_checked frame90_checked match94).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60818,![0,1,2,3,4,5]⟩,⟨60820,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62229,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60817,![0,1,2,3,4,5]⟩,⟨60819,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 16,[⟨442,6148,6,false,false,60820⟩]⟩,
   ⟨.face 30,[⟨443,6151,6,true,true,60819⟩]⟩,
   ⟨.face 58,[⟨444,6153,5,false,false,170542⟩]⟩]

theorem match95 : passed cols frame91 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 442 3) :=
  (batch columns_checked frame91_checked match95).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62134,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62208,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,4,5,3]⟩,⟨62244,![0,1,2,4,5,3]⟩,⟨62245,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60854,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60853,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 58,[⟨445,6157,1,false,true,180005⟩]⟩]

theorem match96 : passed cols frame92 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 445 1) :=
  (batch columns_checked frame92_checked match96).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62137,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60856,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60866,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60855,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60865,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 2,[⟨446,6162,5,true,true,18⟩]⟩,
   ⟨.face 24,[⟨447,6165,5,true,true,150⟩]⟩,
   ⟨.face 30,[⟨448,6168,5,true,true,186⟩]⟩,
   ⟨.face 50,[⟨449,6173,5,true,true,114⟩,⟨450,6174,6,false,false,60866⟩]⟩,
   ⟨.face 59,[⟨451,6177,6,false,false,60866⟩]⟩,
   ⟨.face 60,[⟨452,6181,2,true,true,182984⟩]⟩]

theorem match97 : passed cols frame93 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 446 7) :=
  (batch columns_checked frame93_checked match97).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62138,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62212,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨62242,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60858,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60868,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60857,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60867,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 26,[⟨453,6186,4,false,false,65⟩,⟨454,6187,6,true,true,60867⟩]⟩,
   ⟨.face 40,[⟨455,6190,6,true,true,60867⟩]⟩,
   ⟨.face 43,[⟨456,6193,4,true,false,647⟩,⟨457,6194,6,true,true,60867⟩]⟩,
   ⟨.face 50,[⟨458,6199,4,false,false,209⟩,⟨459,6200,6,false,false,60868⟩,⟨460,6201,6,true,true,60867⟩]⟩]

theorem match98 : passed cols frame94 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 453 8) :=
  (batch columns_checked frame94_checked match98).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,3,4,5,2]⟩,⟨62238,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60880,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62245,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨60872,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60879,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 8,[⟨466,6221,1,false,false,50⟩]⟩,
   ⟨.face 25,[⟨467,6226,1,false,false,152⟩]⟩,
   ⟨.face 42,[⟨468,6229,1,false,false,242⟩]⟩,
   ⟨.face 43,[⟨469,6234,1,false,false,248⟩]⟩,
   ⟨.face 48,[⟨470,6237,6,true,true,60879⟩]⟩,
   ⟨.face 50,[⟨471,6240,6,true,true,60879⟩]⟩,
   ⟨.face 62,[⟨472,6242,2,false,true,186713⟩]⟩,
   ⟨.face 63,[⟨473,6248,1,false,false,368⟩,⟨474,6249,2,false,false,186718⟩]⟩]

theorem match100 : passed cols frame95 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 466 9) :=
  (batch columns_checked frame95_checked match100).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60890,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62141,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60889,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 7,[⟨475,6250,6,true,true,60889⟩]⟩]

theorem match101 : passed cols frame96 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 475 1) :=
  (batch columns_checked frame96_checked match101).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60896,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60895,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 0,[⟨476,6251,2,true,true,3⟩]⟩,
   ⟨.face 1,[⟨477,6252,2,true,true,9⟩]⟩,
   ⟨.face 2,[⟨478,6253,2,true,true,15⟩]⟩,
   ⟨.face 3,[⟨479,6254,2,true,true,21⟩]⟩,
   ⟨.face 16,[⟨480,6255,2,true,true,99⟩]⟩,
   ⟨.face 17,[⟨481,6256,2,true,true,105⟩]⟩,
   ⟨.face 18,[⟨482,6257,2,true,true,111⟩]⟩,
   ⟨.face 19,[⟨483,6258,2,true,true,117⟩]⟩,
   ⟨.face 32,[⟨484,6259,2,true,true,195⟩]⟩,
   ⟨.face 33,[⟨485,6260,2,true,true,201⟩]⟩,
   ⟨.face 35,[⟨486,6261,2,true,true,213⟩]⟩,
   ⟨.face 48,[⟨487,6262,2,true,true,291⟩]⟩,
   ⟨.face 49,[⟨488,6263,2,true,true,297⟩]⟩,
   ⟨.face 51,[⟨489,6264,2,true,true,309⟩]⟩]

theorem match102 : passed cols frame97 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 476 14) :=
  (batch columns_checked frame97_checked match102).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨60916,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62200,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60915,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 14,[⟨490,6267,6,false,false,60916⟩]⟩]

theorem match103 : passed cols frame98 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 490 1) :=
  (batch columns_checked frame98_checked match103).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62161,![0,2,3,4,5,1]⟩,⟨62211,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62251,![0,1,3,4,5,2]⟩,⟨62261,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,3,4,5]⟩,⟨60960,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60959,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 30,[⟨491,6272,6,true,true,60959⟩]⟩,
   ⟨.face 58,[⟨492,6276,5,false,true,203941⟩]⟩]

theorem match104 : passed cols frame99 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 491 2) :=
  (batch columns_checked frame99_checked match104).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60964,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60963,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 1,[⟨493,6277,6,true,true,60963⟩]⟩,
   ⟨.face 49,[⟨494,6278,2,false,false,297⟩]⟩,
   ⟨.face 59,[⟨495,6281,2,false,false,357⟩]⟩]

theorem match105 : passed cols frame100 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 493 3) :=
  (batch columns_checked frame100_checked match105).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62214,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨62265,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60972,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62165,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,3,4,5,2]⟩,⟨62274,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60971,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 60,[⟨496,6285,1,false,false,207418⟩]⟩,
   ⟨.face 62,[⟨497,6289,1,false,false,207438⟩]⟩]

theorem match106 : passed cols frame101 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 496 2) :=
  (batch columns_checked frame101_checked match106).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62247,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60976,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,4,5]⟩,⟨62279,![0,1,2,3,4,5]⟩,⟨60975,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 11,[⟨498,6290,6,false,false,60976⟩]⟩]

theorem match107 : passed cols frame102 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 498 1) :=
  (batch columns_checked frame102_checked match107).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62170,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60994,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60993,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 3,[⟨499,6291,6,false,false,60994⟩]⟩,
   ⟨.face 7,[⟨500,6292,6,false,false,60994⟩]⟩,
   ⟨.face 11,[⟨501,6293,6,false,false,60994⟩]⟩,
   ⟨.face 15,[⟨502,6294,6,false,false,60994⟩]⟩]

theorem match108 : passed cols frame103 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 499 4) :=
  (batch columns_checked frame103_checked match108).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62222,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60998,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62172,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62277,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60997,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 39,[⟨503,6295,3,false,false,238⟩,⟨504,6296,6,true,true,60997⟩]⟩,
   ⟨.face 62,[⟨505,6299,6,true,true,60997⟩]⟩]

theorem match109 : passed cols frame104 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 503 3) :=
  (batch columns_checked frame104_checked match109).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,4,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62173,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,4,5]⟩,⟨61000,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62223,![0,2,3,4,5,1]⟩,⟨62251,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60999,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 62,[⟨506,6304,6,true,true,60999⟩]⟩]

theorem match110 : passed cols frame105 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 506 1) :=
  (batch columns_checked frame105_checked match110).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62174,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62252,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61002,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61001,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 35,[⟨507,6307,6,false,false,61002⟩]⟩,
   ⟨.face 41,[⟨508,6310,2,true,true,249⟩]⟩,
   ⟨.face 43,[⟨509,6311,2,true,true,261⟩,⟨510,6312,6,false,false,61002⟩,⟨511,6313,6,true,true,61001⟩]⟩,
   ⟨.face 50,[⟨512,6320,4,false,false,214526⟩,⟨513,6321,6,false,false,61002⟩]⟩,
   ⟨.face 62,[⟨514,6324,6,false,false,61002⟩]⟩]

theorem match111 : passed cols frame106 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 507 8) :=
  (batch columns_checked frame106_checked match111).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,4,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62282,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61012,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62177,![0,2,3,4,5,1]⟩,⟨62226,![0,2,3,4,5,1]⟩,⟨62254,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,3,4,5,2]⟩,⟨62286,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61011,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 56,[⟨515,6329,6,true,true,61011⟩]⟩,
   ⟨.face 63,[⟨516,6335,2,false,false,217182⟩,⟨517,6336,6,false,false,61012⟩]⟩]

theorem match112 : passed cols frame107 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 515 3) :=
  (batch columns_checked frame107_checked match112).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60812,![0,2,3,4,5,1]⟩,⟨62259,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61034,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60811,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62295,![0,1,2,3,4,5]⟩,⟨61033,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 12,[⟨518,6337,4,false,false,77⟩,⟨519,6338,4,true,false,461⟩,⟨520,6339,6,true,true,61033⟩]⟩,
   ⟨.face 44,[⟨521,6342,4,true,false,653⟩,⟨522,6343,6,true,true,61033⟩]⟩,
   ⟨.face 60,[⟨523,6346,4,false,false,269⟩]⟩]

theorem match113 : passed cols frame108 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 518 6) :=
  (batch columns_checked frame108_checked match113).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame109 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62276,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61036,![0,1,2,3,4,5]⟩,⟨61038,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62234,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61035,![0,1,2,3,4,5]⟩,⟨61037,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 20,[⟨524,6347,3,false,true,508⟩,⟨525,6348,3,true,true,124⟩,⟨526,6349,6,false,false,61038⟩]⟩,
   ⟨.face 29,[⟨527,6352,6,false,false,61038⟩]⟩]

theorem match114 : passed cols frame109 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 524 4) :=
  (batch columns_checked frame109_checked match114).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61042,![0,1,2,3,4,5]⟩,⟨61044,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62261,![0,2,3,4,5,1]⟩,⟨62278,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61041,![0,1,2,3,4,5]⟩,⟨61043,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 24,[⟨528,6353,2,true,false,531⟩,⟨529,6354,6,true,true,61043⟩]⟩]

theorem match115 : passed cols frame110 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 528 2) :=
  (batch columns_checked frame110_checked match115).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60714,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62274,![0,2,3,4,5,1]⟩,⟨62285,![0,2,3,4,5,1]⟩,⟨61042,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60713,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61041,![0,2,3,4,5,1]⟩,⟨62300,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 42,[⟨530,6356,4,true,true,237400⟩]⟩]

theorem match116 : passed cols frame111 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 530 1) :=
  (batch columns_checked frame111_checked match116).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60872,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62286,![0,2,3,4,5,1]⟩,⟨62296,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61086,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60871,![0,2,3,4,5,1]⟩,⟨62275,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61085,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 48,[⟨531,6361,6,true,true,61085⟩]⟩,
   ⟨.face 52,[⟨532,6364,6,true,true,61085⟩]⟩,
   ⟨.face 63,[⟨533,6367,1,false,false,368⟩]⟩]

theorem match117 : passed cols frame112 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 531 3) :=
  (batch columns_checked frame112_checked match117).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,3,4,5]⟩,⟨62304,![0,1,2,3,4,5]⟩,⟨61088,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61087,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 8,[⟨534,6368,0,false,true,433⟩,⟨535,6369,6,false,false,61088⟩]⟩,
   ⟨.face 12,[⟨536,6370,0,false,true,457⟩,⟨537,6371,0,true,true,73⟩,⟨538,6372,6,false,false,61088⟩]⟩,
   ⟨.face 25,[⟨539,6375,0,true,true,145⟩]⟩,
   ⟨.face 29,[⟨540,6380,0,true,true,169⟩,⟨541,6381,6,false,false,61088⟩]⟩,
   ⟨.face 36,[⟨542,6384,0,true,true,217⟩]⟩,
   ⟨.face 49,[⟨543,6389,0,true,true,289⟩,⟨544,6390,6,true,true,61087⟩]⟩,
   ⟨.face 51,[⟨545,6397,0,true,true,301⟩]⟩,
   ⟨.face 57,[⟨546,6402,0,true,true,337⟩]⟩]

theorem match118 : passed cols frame113 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 534 13) :=
  (batch columns_checked frame113_checked match118).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61091,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61092,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 36,[⟨558,6454,6,false,false,61098⟩]⟩,
   ⟨.face 40,[⟨559,6455,6,false,false,61098⟩]⟩,
   ⟨.face 44,[⟨560,6456,6,false,false,61098⟩]⟩,
   ⟨.face 48,[⟨561,6459,0,true,true,289⟩]⟩,
   ⟨.face 49,[⟨562,6462,0,true,true,289⟩,⟨563,6463,6,true,true,61097⟩]⟩,
   ⟨.face 53,[⟨564,6466,0,true,true,313⟩]⟩,
   ⟨.face 57,[⟨565,6469,0,true,true,337⟩]⟩]

theorem match120 : passed cols frame114 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 558 8) :=
  (batch columns_checked frame114_checked match120).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨62093,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,2,3,4,5]⟩,⟨62311,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62312,![0,1,2,3,4,5]⟩,⟨61100,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 0,[⟨566,6471,0,true,true,240484⟩]⟩,
   ⟨.face 9,[⟨567,6474,6,false,false,61100⟩]⟩,
   ⟨.face 24,[⟨568,6479,4,true,true,53⟩]⟩,
   ⟨.face 29,[⟨569,6484,4,true,true,83⟩]⟩,
   ⟨.face 33,[⟨570,6487,6,false,false,61100⟩]⟩,
   ⟨.face 51,[⟨571,6492,4,true,true,215⟩]⟩,
   ⟨.face 56,[⟨572,6499,4,true,true,245⟩]⟩,
   ⟨.face 60,[⟨573,6508,4,true,true,269⟩]⟩]

theorem match121 : passed cols frame115 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 566 8) :=
  (batch columns_checked frame115_checked match121).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,2,3,5,4]⟩,⟨62317,![0,1,2,3,5,4]⟩,⟨62319,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61108,![0,1,2,3,4,5]⟩,⟨61110,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61107,![0,1,2,3,4,5]⟩,⟨61109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 18,[⟨574,6511,6,true,true,61109⟩]⟩,
   ⟨.face 28,[⟨575,6516,6,true,true,61109⟩]⟩,
   ⟨.face 49,[⟨576,6519,0,false,false,289⟩]⟩]

theorem match122 : passed cols frame116 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 574 3) :=
  (batch columns_checked frame116_checked match122).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62098,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,2,3,5,4]⟩,⟨62326,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61122,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62323,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61121,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 1,[⟨577,6522,6,false,false,61122⟩]⟩,
   ⟨.face 25,[⟨578,6525,6,false,false,61122⟩]⟩,
   ⟨.face 51,[⟨579,6528,5,true,true,120⟩]⟩,
   ⟨.face 56,[⟨580,6533,5,true,true,150⟩]⟩,
   ⟨.face 60,[⟨581,6540,5,true,true,174⟩]⟩]

theorem match123 : passed cols frame117 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 577 5) :=
  (batch columns_checked frame117_checked match123).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61113,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨62099,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,5,4]⟩,⟨62325,![0,1,2,3,5,4]⟩,⟨62327,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 56,[⟨582,6545,4,false,false,245⟩]⟩,
   ⟨.face 60,[⟨583,6552,4,false,false,269⟩]⟩]

theorem match124 : passed cols frame118 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 582 2) :=
  (batch columns_checked frame118_checked match124).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61108,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨61134,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61148,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,4,5,3]⟩,⟨61107,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61133,![0,1,2,4,5,3]⟩,⟨62330,![0,1,2,4,5,3]⟩,⟨62331,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61147,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 24,[⟨584,6557,6,false,false,61148⟩]⟩,
   ⟨.face 56,[⟨585,6562,0,false,true,721⟩,⟨586,6563,0,true,true,337⟩,⟨587,6564,6,false,false,61148⟩]⟩,
   ⟨.face 57,[⟨588,6567,0,false,true,721⟩,⟨589,6568,6,false,false,61148⟩]⟩,
   ⟨.face 60,[⟨590,6573,6,false,false,61148⟩]⟩]

theorem match125 : passed cols frame119 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 584 7) :=
  (batch columns_checked frame119_checked match125).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,2,3,4,5]⟩,⟨62342,![0,1,2,3,4,5]⟩,⟨61156,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61155,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 12,[⟨602,6595,6,false,false,61156⟩]⟩]

theorem match127 : passed cols frame120 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 602 1) :=
  (batch columns_checked frame120_checked match127).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,2,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,2,3,4,5]⟩,⟨62346,![0,1,2,3,4,5]⟩,⟨61164,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62343,![0,1,2,3,4,5]⟩,⟨62344,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 0,[⟨603,6598,6,false,false,61164⟩]⟩]

theorem match128 : passed cols frame121 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 603 1) :=
  (batch columns_checked frame121_checked match128).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62344,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61168,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61167,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 0,[⟨604,6599,5,false,false,6⟩]⟩]

theorem match129 : passed cols frame122 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 604 1) :=
  (batch columns_checked frame122_checked match129).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62342,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61178,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61194,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61177,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61193,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 44,[⟨605,6600,6,true,true,61193⟩]⟩]

theorem match130 : passed cols frame123 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 605 1) :=
  (batch columns_checked frame123_checked match130).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,2,5,6,9],
   fun i b => (if b then ![⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61199,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62361,![0,1,2,3,4,5]⟩,⟨61204,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62356,![0,1,2,3,5,4]⟩,⟨61200,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61203,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 0,[⟨606,6605,4,true,true,5⟩]⟩,
   ⟨.face 8,[⟨607,6608,4,true,true,53⟩]⟩,
   ⟨.face 11,[⟨608,6611,4,false,true,455⟩,⟨609,6612,6,false,false,61204⟩]⟩,
   ⟨.face 17,[⟨610,6615,6,false,false,61204⟩]⟩,
   ⟨.face 41,[⟨611,6618,4,false,true,635⟩,⟨612,6619,6,false,false,61204⟩]⟩,
   ⟨.face 56,[⟨613,6624,4,true,true,245⟩]⟩,
   ⟨.face 57,[⟨614,6629,4,true,true,251⟩,⟨615,6630,6,false,false,61204⟩]⟩]

theorem match131 : passed cols frame124 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 606 10) :=
  (batch columns_checked frame124_checked match131).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62357,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61206,![0,1,2,3,4,5]⟩,⟨61208,![0,1,2,3,4,5]⟩]
        else ![⟨62121,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62333,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61205,![0,1,2,3,4,5]⟩,⟨61207,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 18,[⟨616,6635,6,true,true,61207⟩]⟩,
   ⟨.face 19,[⟨617,6638,6,true,true,61207⟩]⟩,
   ⟨.face 21,[⟨618,6641,3,true,false,514⟩,⟨619,6642,6,true,true,61207⟩]⟩,
   ⟨.face 23,[⟨620,6647,6,true,true,61207⟩]⟩,
   ⟨.face 24,[⟨621,6650,3,false,false,100⟩]⟩,
   ⟨.face 28,[⟨622,6655,3,false,false,124⟩]⟩,
   ⟨.face 29,[⟨623,6658,3,false,false,130⟩]⟩]

theorem match132 : passed cols frame125 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 616 8) :=
  (batch columns_checked frame125_checked match132).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61224,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61236,![0,1,2,3,4,5]⟩,⟨61238,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,4,5,3]⟩,⟨61223,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61235,![0,1,2,3,4,5]⟩,⟨61237,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 9,[⟨624,6661,6,false,false,61238⟩]⟩,
   ⟨.face 17,[⟨625,6664,0,true,true,97⟩]⟩,
   ⟨.face 26,[⟨626,6667,6,false,false,61238⟩]⟩]

theorem match133 : passed cols frame126 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 624 3) :=
  (batch columns_checked frame126_checked match133).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,4,5,3]⟩,⟨61260,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61270,![0,1,2,3,4,5]⟩]
        else ![⟨62132,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61259,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61269,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 24,[⟨627,6670,5,false,false,150⟩]⟩,
   ⟨.face 27,[⟨628,6673,6,true,true,61269⟩]⟩,
   ⟨.face 32,[⟨629,6680,5,false,false,6⟩]⟩,
   ⟨.face 33,[⟨630,6685,5,false,false,12⟩]⟩,
   ⟨.face 48,[⟨631,6690,5,false,false,102⟩]⟩,
   ⟨.face 56,[⟨632,6693,5,false,false,150⟩]⟩]

theorem match134 : passed cols frame127 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 627 6) :=
  (batch columns_checked frame127_checked match134).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61205,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61254,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61274,![0,1,2,3,4,5]⟩]
        else ![⟨62134,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62350,![0,1,3,4,5,2]⟩,⟨61206,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61253,![0,1,2,4,5,3]⟩,⟨62368,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61273,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 48,[⟨633,6696,6,true,true,61273⟩]⟩,
   ⟨.face 53,[⟨634,6699,6,true,true,61273⟩]⟩,
   ⟨.face 60,[⟨635,6704,3,false,false,316⟩]⟩]

theorem match135 : passed cols frame128 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 633 3) :=
  (batch columns_checked frame128_checked match135).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61235,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨61287,![0,1,3,4,5,2]⟩,⟨61295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61304,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,3,4,5,2]⟩,⟨61236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61288,![0,1,3,4,5,2]⟩,⟨61296,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61303,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 41,[⟨636,6707,6,false,false,61304⟩]⟩,
   ⟨.face 48,[⟨637,6710,0,true,true,289⟩]⟩]

theorem match136 : passed cols frame129 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 636 2) :=
  (batch columns_checked frame129_checked match136).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61306,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62369,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61305,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 2,[⟨638,6711,2,false,true,399⟩]⟩,
   ⟨.face 40,[⟨639,6714,2,true,true,243⟩]⟩,
   ⟨.face 50,[⟨640,6715,6,false,false,61306⟩]⟩]

theorem match137 : passed cols frame130 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 638 3) :=
  (batch columns_checked frame130_checked match137).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,3,4,9,10],
   fun i b => (if b then ![⟨62144,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,2,4,5,3]⟩,⟨62379,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,3,4,5]⟩,⟨61344,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61343,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 51,[⟨641,6722,6,true,true,61343⟩]⟩]

theorem match138 : passed cols frame131 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 641 1) :=
  (batch columns_checked frame131_checked match138).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62310,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61352,![0,1,2,3,4,5]⟩]
        else ![⟨62146,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62388,![0,1,2,3,4,5]⟩,⟨61351,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 28,[⟨642,6727,4,false,false,77⟩]⟩,
   ⟨.face 52,[⟨643,6732,4,false,false,221⟩]⟩,
   ⟨.face 60,[⟨644,6739,4,false,false,269⟩]⟩]

theorem match139 : passed cols frame132 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 642 3) :=
  (batch columns_checked frame132_checked match139).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,3,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62391,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61368,![0,1,2,3,4,5]⟩]
        else ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,1,2,3,4,5]⟩,⟨62397,![0,1,2,3,4,5]⟩,⟨61367,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 25,[⟨645,6744,6,false,false,61368⟩]⟩]

theorem match140 : passed cols frame133 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 645 1) :=
  (batch columns_checked frame133_checked match140).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61398,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62324,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61397,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 29,[⟨646,6747,6,false,false,61398⟩]⟩,
   ⟨.face 60,[⟨647,6752,5,true,true,174⟩]⟩]

theorem match141 : passed cols frame134 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 646 2) :=
  (batch columns_checked frame134_checked match141).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62388,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61384,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61400,![0,1,2,3,4,5]⟩]
        else ![⟨62155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61383,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62402,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61399,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 60,[⟨648,6757,4,false,false,269⟩]⟩]

theorem match142 : passed cols frame135 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 648 1) :=
  (batch columns_checked frame135_checked match142).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,3,4,5,2]⟩,⟨61369,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61411,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62405,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61430,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62330,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61370,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨61412,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61429,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 60,[⟨649,6760,6,true,true,61429⟩]⟩]

theorem match143 : passed cols frame136 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 649 1) :=
  (batch columns_checked frame136_checked match143).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62408,![0,1,2,3,4,5]⟩,⟨62409,![0,1,2,3,4,5]⟩,⟨61436,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62369,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61435,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 3,[⟨650,6763,6,true,true,61435⟩]⟩,
   ⟨.face 8,[⟨651,6764,2,false,false,51⟩]⟩,
   ⟨.face 11,[⟨652,6765,6,true,true,61435⟩]⟩,
   ⟨.face 31,[⟨653,6768,6,true,true,61435⟩]⟩,
   ⟨.face 47,[⟨654,6771,6,true,true,61435⟩]⟩,
   ⟨.face 56,[⟨655,6776,6,true,true,61435⟩]⟩]

theorem match144 : passed cols frame137 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 650 6) :=
  (batch columns_checked frame137_checked match144).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover114, ``cover115, ``cover116, ``cover117, ``cover118, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame138 : Frame :=
  ⟨![1,4,5,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62415,![0,1,2,3,4,5]⟩,⟨62416,![0,1,2,3,4,5]⟩,⟨61450,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61449,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 0,[⟨656,6777,0,true,true,1⟩]⟩,
   ⟨.face 9,[⟨657,6778,6,false,false,61450⟩]⟩,
   ⟨.face 25,[⟨658,6781,0,true,true,145⟩]⟩]

theorem match145 : passed cols frame138 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 656 3) :=
  (batch columns_checked frame138_checked match145).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61474,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61473,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 5,[⟨659,6782,5,false,false,36⟩]⟩]

theorem match146 : passed cols frame139 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 659 1) :=
  (batch columns_checked frame139_checked match146).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62407,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61478,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62348,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62423,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61477,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 39,[⟨660,6785,6,false,false,61478⟩]⟩,
   ⟨.face 52,[⟨661,6788,6,false,false,61478⟩]⟩]

theorem match147 : passed cols frame140 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 660 2) :=
  (batch columns_checked frame140_checked match147).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61482,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62380,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62409,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61481,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 35,[⟨662,6793,6,true,true,61481⟩]⟩]

theorem match148 : passed cols frame141 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 662 1) :=
  (batch columns_checked frame141_checked match148).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61485,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61506,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61486,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61505,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 36,[⟨663,6794,6,false,false,61506⟩]⟩,
   ⟨.face 40,[⟨664,6795,0,true,true,241⟩]⟩,
   ⟨.face 45,[⟨665,6796,6,false,false,61506⟩]⟩]

theorem match149 : passed cols frame142 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 663 3) :=
  (batch columns_checked frame142_checked match149).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨62178,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61200,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62432,![0,1,2,3,4,5]⟩,⟨61520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61199,![0,2,3,4,5,1]⟩,⟨62387,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 45,[⟨666,6799,6,false,false,61520⟩]⟩,
   ⟨.face 60,[⟨667,6804,4,true,true,269⟩]⟩]

theorem match150 : passed cols frame143 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 666 2) :=
  (batch columns_checked frame143_checked match150).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62359,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61522,![0,1,2,3,4,5]⟩,⟨61524,![0,1,2,3,4,5]⟩]
        else ![⟨62179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62406,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61521,![0,1,2,3,4,5]⟩,⟨61523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 23,[⟨668,6807,6,true,true,61523⟩]⟩]

theorem match151 : passed cols frame144 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 668 1) :=
  (batch columns_checked frame144_checked match151).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨62181,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62389,![0,2,3,4,5,1]⟩,⟨62408,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61528,![0,1,2,3,4,5]⟩,⟨61530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61527,![0,1,2,3,4,5]⟩,⟨61529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 9,[⟨669,6810,2,true,true,57⟩]⟩,
   ⟨.face 11,[⟨670,6815,6,false,false,61530⟩]⟩,
   ⟨.face 19,[⟨671,6820,6,false,false,61530⟩]⟩,
   ⟨.face 24,[⟨672,6823,2,true,true,147⟩]⟩,
   ⟨.face 26,[⟨673,6828,6,false,false,61530⟩]⟩,
   ⟨.face 27,[⟨674,6831,6,false,false,61530⟩]⟩,
   ⟨.face 28,[⟨675,6834,2,true,true,147⟩]⟩]

theorem match152 : passed cols frame145 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 669 7) :=
  (batch columns_checked frame145_checked match152).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61224,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62415,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62433,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61552,![0,1,2,3,4,5]⟩,⟨61554,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61223,![0,2,3,4,5,1]⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61551,![0,1,2,3,4,5]⟩,⟨61553,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 13,[⟨676,6837,0,false,false,73⟩]⟩,
   ⟨.face 20,[⟨677,6840,0,false,false,121⟩]⟩,
   ⟨.face 30,[⟨678,6843,6,true,true,61553⟩]⟩,
   ⟨.face 31,[⟨679,6846,6,true,true,61553⟩]⟩]

theorem match153 : passed cols frame146 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 676 4) :=
  (batch columns_checked frame146_checked match153).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61528,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61571,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61586,![0,1,2,3,4,5]⟩]
        else ![⟨62192,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62403,![0,2,3,4,5,1]⟩,⟨62424,![0,2,3,4,5,1]⟩,⟨61527,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61572,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 41,[⟨680,6849,6,true,true,61585⟩]⟩,
   ⟨.face 60,[⟨681,6852,2,false,false,339⟩]⟩]

theorem match154 : passed cols frame147 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 680 2) :=
  (batch columns_checked frame147_checked match154).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![2,3,4,5,7],
   fun i b => (if b then ![⟨1,id⟩,⟨62302,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,3,4,5]⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨61602,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61601,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 6,[⟨682,6853,6,false,false,61602⟩]⟩,
   ⟨.face 10,[⟨683,6854,0,false,true,445⟩,⟨684,6855,6,false,false,61602⟩]⟩,
   ⟨.face 14,[⟨685,6856,6,false,false,61602⟩]⟩,
   ⟨.face 18,[⟨686,6859,6,false,false,61602⟩]⟩,
   ⟨.face 26,[⟨687,6862,6,false,false,61602⟩]⟩,
   ⟨.face 30,[⟨688,6865,6,false,false,61602⟩]⟩,
   ⟨.face 63,[⟨689,6870,0,true,true,373⟩]⟩]

theorem match155 : passed cols frame148 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 682 8) :=
  (batch columns_checked frame148_checked match155).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![2,3,4,5,11],
   fun i b => (if b then ![⟨62195,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61606,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62304,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 49,[⟨690,6876,0,true,true,373168⟩]⟩,
   ⟨.face 51,[⟨691,6882,0,true,true,373192⟩]⟩]

theorem match156 : passed cols frame149 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 690 2) :=
  (batch columns_checked frame149_checked match156).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61608,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62305,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61607,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 0,[⟨692,6885,5,false,false,6⟩]⟩,
   ⟨.face 1,[⟨693,6888,5,false,false,12⟩]⟩,
   ⟨.face 2,[⟨694,6889,5,false,false,18⟩,⟨695,6890,6,true,true,61607⟩]⟩,
   ⟨.face 8,[⟨696,6893,5,false,false,54⟩]⟩,
   ⟨.face 9,[⟨697,6896,5,false,false,60⟩]⟩,
   ⟨.face 10,[⟨698,6897,6,true,true,61607⟩]⟩,
   ⟨.face 11,[⟨699,6898,5,false,false,72⟩,⟨700,6899,6,true,true,61607⟩]⟩,
   ⟨.face 14,[⟨701,6900,6,true,true,61607⟩]⟩,
   ⟨.face 15,[⟨702,6901,6,false,false,61608⟩]⟩]

theorem match157 : passed cols frame150 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 692 11) :=
  (batch columns_checked frame150_checked match157).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,3,4,7,10],
   fun i b => (if b then ![⟨62196,![1,2,3,4,5,0]⟩,⟨62307,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,4,5,3]⟩,⟨62440,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,3,4,5]⟩,⟨61614,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61613,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 63,[⟨703,6906,6,true,true,61613⟩]⟩]

theorem match158 : passed cols frame151 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 703 1) :=
  (batch columns_checked frame151_checked match158).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61091,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61616,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨61092,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 38,[⟨704,6907,6,true,true,61615⟩]⟩,
   ⟨.face 42,[⟨705,6908,0,true,false,637⟩,⟨706,6909,6,true,true,61615⟩]⟩,
   ⟨.face 46,[⟨707,6910,6,true,true,61615⟩]⟩,
   ⟨.face 50,[⟨708,6913,0,true,false,685⟩,⟨709,6914,6,true,true,61615⟩]⟩,
   ⟨.face 54,[⟨710,6917,6,true,true,61615⟩]⟩,
   ⟨.face 58,[⟨711,6920,6,true,true,61615⟩]⟩,
   ⟨.face 63,[⟨712,6923,0,false,false,373⟩]⟩]

theorem match159 : passed cols frame152 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 704 9) :=
  (batch columns_checked frame152_checked match159).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![2,3,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62308,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61618,![0,1,2,3,4,5]⟩]
        else ![⟨62197,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,4,5,3]⟩,⟨62441,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61617,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 49,[⟨713,6929,0,false,false,375786⟩,⟨714,6930,6,false,false,61618⟩]⟩,
   ⟨.face 51,[⟨715,6936,0,false,false,375802⟩,⟨716,6937,6,false,false,61618⟩]⟩,
   ⟨.face 54,[⟨717,6941,1,true,true,375832⟩]⟩,
   ⟨.face 56,[⟨718,6948,0,true,false,375843⟩,⟨719,6949,1,true,true,375848⟩,⟨720,6950,6,true,true,61617⟩]⟩,
   ⟨.face 58,[⟨721,6954,1,true,true,375864⟩]⟩,
   ⟨.face 59,[⟨722,6959,6,true,true,61617⟩]⟩,
   ⟨.face 60,[⟨723,6965,0,true,false,375875⟩,⟨724,6966,6,true,true,61617⟩]⟩]

theorem match160 : passed cols frame153 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 713 12) :=
  (batch columns_checked frame153_checked match160).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨62198,![1,2,3,4,5,0]⟩,⟨62309,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62443,![0,1,2,3,4,5]⟩,⟨62444,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62445,![0,1,2,3,4,5]⟩,⟨61620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 27,[⟨725,6969,6,false,false,61620⟩]⟩,
   ⟨.face 63,[⟨726,6976,4,true,true,287⟩]⟩]

theorem match161 : passed cols frame154 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 725 2) :=
  (batch columns_checked frame154_checked match161).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨62315,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61634,![0,1,2,3,4,5]⟩,⟨61636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,1,2,3,5,4]⟩,⟨62451,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61633,![0,1,2,3,4,5]⟩,⟨61635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 16,[⟨727,6979,0,true,true,97⟩]⟩,
   ⟨.face 30,[⟨728,6984,6,false,false,61636⟩]⟩,
   ⟨.face 31,[⟨729,6989,6,false,false,61636⟩]⟩]

theorem match162 : passed cols frame155 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 727 3) :=
  (batch columns_checked frame155_checked match162).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61654,![0,1,2,3,4,5]⟩]
        else ![⟨62206,![1,2,3,4,5,0]⟩,⟨62323,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62455,![0,1,2,3,5,4]⟩,⟨62457,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 18,[⟨730,6992,6,true,true,61653⟩]⟩,
   ⟨.face 27,[⟨731,6995,6,true,true,61653⟩]⟩,
   ⟨.face 63,[⟨732,7000,5,false,false,192⟩]⟩]

theorem match163 : passed cols frame156 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 730 3) :=
  (batch columns_checked frame156_checked match163).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨62207,![1,2,3,4,5,0]⟩,⟨61113,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62456,![0,1,2,3,5,4]⟩,⟨62458,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61114,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 63,[⟨733,7005,4,true,true,287⟩]⟩]

theorem match164 : passed cols frame157 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 733 1) :=
  (batch columns_checked frame157_checked match164).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨62208,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,3,4,5,2]⟩,⟨62448,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62459,![0,1,2,4,5,3]⟩,⟨62460,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 1,[⟨734,7011,1,false,false,8⟩,⟨735,7012,4,false,true,388209⟩]⟩,
   ⟨.face 17,[⟨736,7015,1,false,false,104⟩]⟩,
   ⟨.face 33,[⟨737,7018,1,false,false,200⟩]⟩,
   ⟨.face 48,[⟨738,7021,1,false,false,290⟩]⟩,
   ⟨.face 51,[⟨739,7022,1,false,false,296⟩]⟩,
   ⟨.face 59,[⟨740,7025,6,true,true,61665⟩]⟩]

theorem match165 : passed cols frame158 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 734 7) :=
  (batch columns_checked frame158_checked match165).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,3,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61672,![0,1,2,3,4,5]⟩]
        else ![⟨62211,![1,2,3,4,5,0]⟩,⟨62329,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62451,![0,1,3,4,5,2]⟩,⟨62457,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62462,![0,1,2,3,4,5]⟩,⟨61671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 26,[⟨741,7030,6,true,true,61671⟩]⟩,
   ⟨.face 63,[⟨742,7034,0,false,false,390746⟩]⟩]

theorem match166 : passed cols frame159 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 741 2) :=
  (batch columns_checked frame159_checked match166).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61133,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61633,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61676,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61134,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,3,4,5,2]⟩,⟨61634,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62461,![0,1,2,4,5,3]⟩,⟨62462,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 34,[⟨743,7037,0,true,true,205⟩,⟨744,7038,6,true,true,61675⟩]⟩,
   ⟨.face 59,[⟨745,7041,0,false,true,733⟩,⟨746,7042,6,false,false,61676⟩]⟩]

theorem match167 : passed cols frame160 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 743 4) :=
  (batch columns_checked frame160_checked match167).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![2,3,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62331,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62462,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61680,![0,1,2,3,4,5]⟩]
        else ![⟨62214,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,1,3,4,5,2]⟩,⟨62460,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61679,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 60,[⟨747,7046,1,true,true,393288⟩]⟩]

theorem match168 : passed cols frame161 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 747 1) :=
  (batch columns_checked frame161_checked match168).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![2,4,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,1,2,3,4,5]⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨61682,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62463,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61681,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 0,[⟨748,7047,3,false,false,4⟩,⟨749,7048,3,true,false,388⟩]⟩,
   ⟨.face 1,[⟨750,7049,3,false,false,10⟩,⟨751,7050,6,true,true,61681⟩]⟩,
   ⟨.face 2,[⟨752,7051,3,false,false,16⟩,⟨753,7052,6,true,true,61681⟩]⟩,
   ⟨.face 11,[⟨754,7053,6,true,true,61681⟩]⟩,
   ⟨.face 18,[⟨755,7056,6,true,true,61681⟩]⟩,
   ⟨.face 19,[⟨756,7059,6,true,true,61681⟩]⟩]

theorem match169 : passed cols frame162 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 748 9) :=
  (batch columns_checked frame162_checked match169).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62344,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 2,[⟨757,7060,6,false,false,61714⟩]⟩,
   ⟨.face 3,[⟨758,7061,6,false,false,61714⟩]⟩,
   ⟨.face 10,[⟨759,7062,6,false,false,61714⟩]⟩,
   ⟨.face 14,[⟨760,7063,6,false,false,61714⟩]⟩,
   ⟨.face 15,[⟨761,7064,6,false,false,61714⟩]⟩]

theorem match170 : passed cols frame163 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 757 5) :=
  (batch columns_checked frame163_checked match170).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62346,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62465,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62476,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 34,[⟨762,7065,3,false,false,208⟩,⟨763,7066,6,true,true,61717⟩]⟩,
   ⟨.face 48,[⟨764,7071,6,true,true,61717⟩]⟩]

theorem match171 : passed cols frame164 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 762 3) :=
  (batch columns_checked frame164_checked match171).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨62229,![1,2,3,4,5,0]⟩,⟨62357,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62464,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61750,![0,1,2,3,4,5]⟩,⟨61752,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61749,![0,1,2,3,4,5]⟩,⟨61751,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 15,[⟨765,7076,3,true,true,46⟩]⟩,
   ⟨.face 17,[⟨766,7079,3,true,true,106⟩]⟩,
   ⟨.face 18,[⟨767,7082,6,false,false,61752⟩]⟩,
   ⟨.face 23,[⟨768,7085,3,false,true,526⟩]⟩,
   ⟨.face 27,[⟨769,7086,6,false,false,61752⟩]⟩]

theorem match172 : passed cols frame165 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 765 5) :=
  (batch columns_checked frame165_checked match172).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame166 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨62364,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62451,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61770,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61782,![0,1,2,3,4,5]⟩,⟨61784,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62471,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61769,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61781,![0,1,2,3,4,5]⟩,⟨61783,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 18,[⟨770,7089,0,true,true,109⟩]⟩,
   ⟨.face 24,[⟨771,7092,0,true,true,145⟩]⟩]

theorem match173 : passed cols frame166 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 770 2) :=
  (batch columns_checked frame166_checked match173).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62457,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61800,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61810,![0,1,2,3,4,5]⟩]
        else ![⟨62241,![1,2,3,4,5,0]⟩,⟨62367,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61799,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61809,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 11,[⟨772,7095,6,true,true,61809⟩]⟩,
   ⟨.face 25,[⟨773,7098,5,false,false,156⟩]⟩,
   ⟨.face 26,[⟨774,7101,6,true,true,61809⟩]⟩,
   ⟨.face 35,[⟨775,7106,5,false,false,24⟩]⟩]

theorem match174 : passed cols frame167 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 772 4) :=
  (batch columns_checked frame167_checked match174).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨62242,![1,2,3,4,5,0]⟩,⟨61249,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61802,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61250,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62458,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62485,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61801,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 11,[⟨776,7109,6,false,false,61812⟩]⟩,
   ⟨.face 27,[⟨777,7112,6,false,false,61812⟩]⟩,
   ⟨.face 42,[⟨778,7115,4,true,true,257⟩]⟩]

theorem match175 : passed cols frame168 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 776 3) :=
  (batch columns_checked frame168_checked match175).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61253,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61750,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61814,![0,1,2,3,4,5]⟩]
        else ![⟨62243,![1,2,3,4,5,0]⟩,⟨61254,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62478,![0,2,3,4,5,1]⟩,⟨61749,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61813,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 50,[⟨779,7119,6,true,true,61813⟩]⟩,
   ⟨.face 63,[⟨780,7122,3,false,false,334⟩]⟩]

theorem match176 : passed cols frame169 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 779 2) :=
  (batch columns_checked frame169_checked match176).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![3,5,6,7,8],
   fun i b => (if b then ![⟨62255,![1,2,3,4,5,0]⟩,⟨62385,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62506,![0,1,2,3,4,5]⟩,⟨61896,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62443,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61895,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 63,[⟨781,7127,4,true,true,287⟩]⟩]

theorem match177 : passed cols frame170 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 781 1) :=
  (batch columns_checked frame170_checked match177).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨62266,![1,2,3,4,5,0]⟩,⟨62399,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61942,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62455,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61941,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 22,[⟨782,7130,6,false,false,61942⟩]⟩,
   ⟨.face 63,[⟨783,7133,5,true,true,192⟩]⟩]

theorem match178 : passed cols frame171 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 782 2) :=
  (batch columns_checked frame171_checked match178).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61383,![1,2,3,4,5,0]⟩,⟨62456,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61944,![0,1,2,3,4,5]⟩]
        else ![⟨62267,![1,2,3,4,5,0]⟩,⟨61384,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62516,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 63,[⟨784,7136,4,false,false,287⟩]⟩]

theorem match179 : passed cols frame172 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 784 1) :=
  (batch columns_checked frame172_checked match179).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![4,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62489,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61972,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62522,![0,1,2,3,4,5]⟩,⟨62523,![0,1,2,3,4,5]⟩,⟨61971,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 8,[⟨785,7137,6,false,false,61972⟩]⟩,
   ⟨.face 9,[⟨786,7138,6,false,false,61972⟩]⟩]

theorem match180 : passed cols frame173 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 785 2) :=
  (batch columns_checked frame173_checked match180).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![4,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62530,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62417,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 11,[⟨787,7139,5,false,false,72⟩]⟩,
   ⟨.face 47,[⟨788,7140,6,true,true,62013⟩]⟩]

theorem match181 : passed cols frame174 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 787 2) :=
  (batch columns_checked frame174_checked match181).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62421,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62500,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62523,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 42,[⟨789,7141,6,true,true,62021⟩]⟩]

theorem match182 : passed cols frame175 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 789 1) :=
  (batch columns_checked frame175_checked match182).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![5,6,7,8,9],
   fun i b => (if b then ![⟨62287,![1,2,3,4,5,0]⟩,⟨62427,![1,2,3,4,5,0]⟩,⟨61743,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62535,![0,1,2,3,4,5]⟩,⟨62044,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61744,![1,2,3,4,5,0]⟩,⟨62505,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62043,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 63,[⟨790,7144,4,true,true,287⟩]⟩]

theorem match183 : passed cols frame176 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 790 1) :=
  (batch columns_checked frame176_checked match183).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨62290,![1,2,3,4,5,0]⟩,⟨62430,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62507,![1,2,3,4,5,0]⟩,⟨62522,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩,⟨62054,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62051,![0,1,2,3,4,5]⟩,⟨62053,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 15,[⟨791,7147,2,true,true,69⟩]⟩,
   ⟨.face 26,[⟨792,7150,6,false,false,62054⟩]⟩,
   ⟨.face 30,[⟨793,7153,6,false,false,62054⟩]⟩]

theorem match184 : passed cols frame177 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 791 3) :=
  (batch columns_checked frame177_checked match184).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![5,7,8,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨62433,![1,2,3,4,5,0]⟩,⟨61769,![1,2,3,4,5,0]⟩,⟨62512,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,3,4,5]⟩,⟨62070,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61770,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62527,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,2,3,4,5]⟩,⟨62069,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 18,[⟨794,7158,0,true,true,109⟩]⟩,
   ⟨.face 28,[⟨795,7161,0,true,true,169⟩]⟩,
   ⟨.face 31,[⟨796,7162,6,false,false,62070⟩]⟩]

theorem match185 : passed cols frame178 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 794 3) :=
  (batch columns_checked frame178_checked match185).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61799,![1,2,3,4,5,0]⟩,⟨62515,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,4,5]⟩]
        else ![⟨62297,![1,2,3,4,5,0]⟩,⟨62435,![1,2,3,4,5,0]⟩,⟨61800,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62530,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62079,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 30,[⟨797,7165,5,true,false,570⟩,⟨798,7166,6,true,true,62079⟩]⟩]

theorem match186 : passed cols frame179 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 797 2) :=
  (batch columns_checked frame179_checked match186).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62300,![1,2,3,4,5,0]⟩,⟨61571,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨62532,![1,2,3,4,5,0]⟩,⟨62051,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61572,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 43,[⟨799,7169,6,false,false,62086⟩]⟩,
   ⟨.face 58,[⟨800,7172,6,false,false,62086⟩]⟩]

theorem match187 : passed cols frame180 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 799 2) :=
  (batch columns_checked frame180_checked match187).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨62301,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61815,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62533,![1,2,3,4,5,0]⟩,⟨62536,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨61816,![1,2,3,4,5,0]⟩,⟨62518,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 53,[⟨801,7175,6,true,true,62087⟩]⟩]

theorem match188 : passed cols frame181 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 801 1) :=
  (batch columns_checked frame181_checked match188).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section SumComplete1725
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1725_00
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1725_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1725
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
  (Covers.append (Covers.append (Covers.append (Covers.append cover168 cover169) (Covers.append cover170 (Covers.append cover171 cover172))) (Covers.append (Covers.append cover173 (Covers.append cover174 cover175)) (Covers.append cover176 (Covers.append cover177 cover178)))) (Covers.append (Covers.append (Covers.append cover179 cover180) (Covers.append cover181 (Covers.append cover182 cover183))) (Covers.append (Covers.append cover184 (Covers.append cover185 cover186)) (Covers.append cover187 (Covers.append cover188 cover189)))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered packet7_covered)))

theorem complete : Covers (List.range 803) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1725

-- cert29 section MultiArith1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1725

/-! Interpret the four determinant blocks of the point 1725 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1725 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1725.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1725.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1725.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1725.bindings base B r
  have low' : Trace414.Low (MinorProducts1725.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1725.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1725.truth base B r,MinorProducts1725.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1725.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1725.sound prod
    (SumBatch1725.all SumBatch1725.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section MultiEnd1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1725

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1725
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x6e9518850,0x4c1418000) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1725

-- cert29 section Point1725Section
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1725Keys
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1725

/-! Qualitative permanence for all 11 signed applications of point 1725.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1725Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1725Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1725.required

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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1725Section

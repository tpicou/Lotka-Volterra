import Maths.SixSpeciesClassification.Hybrid.DirectRefute740
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.Portfolio740Resident
import Maths.SixSpeciesClassification.Hybrid.LastThreeConnective
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
import Maths.SixSpeciesClassification.Hybrid.PortfolioDirectKeys

-- cert36 section MultiRefute740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 740 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section MultiPrefix740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4555
def cramer : Clauses := (raw.drop 4555).take 197
def walls : Clauses := (raw.drop 4752).take 154
def columns : Clauses := (raw.drop 4906).take 158
def incidence : Clauses := (raw.drop 5064).take 1810
def gains : Clauses := (raw.drop 6874).take 704
def ordered : Clauses := (raw.drop 7578).take 318
def connected : Clauses := (raw.drop 7896).take 1626
def saturation : Clauses := (raw.drop 9522).take 110
def portfolios : Clauses := raw.drop 9632
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9633 ∧
    weak.length = 4555 ∧
    cramer.length = 197 ∧
    walls.length = 154 ∧
    columns.length = 158 ∧
    incidence.length = 1810 ∧
    gains.length = 704 ∧
    ordered.length = 318 ∧
    connected.length = 1626 ∧
    saturation.length = 110 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9633 := by decide +kernel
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
  refine join 4555 h0 ?_
  refine join 197 h1 ?_
  rw [List.drop_drop]
  refine join 154 h2 ?_
  rw [List.drop_drop]
  refine join 158 h3 ?_
  rw [List.drop_drop]
  refine join 1810 h4 ?_
  rw [List.drop_drop]
  refine join 704 h5 ?_
  rw [List.drop_drop]
  refine join 318 h6 ?_
  rw [List.drop_drop]
  refine join 1626 h7 ?_
  rw [List.drop_drop]
  refine join 110 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section MultiGraph740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/740.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section MultiPortfolio740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio740Resident
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 740 excludes subsets of the given
8-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio740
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (Portfolio740Resident.group))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (Portfolio740Resident.key) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine Portfolio740Resident.not_saturated diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (Portfolio740Resident.key) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (Portfolio740Resident.key) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio740

-- cert36 section MultiTrace740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph740

/-! One group of 8 faces at point 740. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62571,524200,572083,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 2922,10482,11742,13002,14262,20562,23082,2962,10522,11782,13042,14302,20602,23122,25682,28202,25702,28222,25722,28242,3202,10762,
    12022,13282,14542,20842,23362,30922,32182,33442,41002,43642,43662,3362,10922,12182,13442,14702,21002,23522,31082,32342,33602,41162,
    51242,52502,26162,28682,43802,53882,3502,11062,12322,13582,14842,21142,23662,31222,32482,33742,41302,51382,52642,61462,21162,23682,
    31242,32502,33762,61482,3562,11122,12382,21202,41362,51442,52702,61522,3642,11202,12462,13722,14982,21282,23802,31362,32622,33882,
    41442,51522,52782,61602,403,1663,2923,4183,5443,6703,7963,9223,10483,11743,13003,14263,15523,16783,18043,19303,20563,21823,
    23083,24343,26863,345644,345645,345646,266264,266265,266266,186884,186885,186886,107504,107505,107506,28124,29383,30643,31903,33163,34423,35683,
    36943,38203,39463,40723,41983,43243,44503,45763,47023,48283,49543,50803,52063,53323,54583,55843,57103,58363,59623,60883,62143,63403,
    64663,65923,67183,68443,69703,70963,72223,73483,74743,76003,77263,78523,409,443,1703,2963,4223,5483,6743,8003,9263,10523,
    11783,13043,14303,15563,16823,18083,19343,20603,21863,23123,24383,25643,26903,29423,30683,31943,33203,34463,35723,36983,38243,39503,
    40763,42023,43283,360804,360805,360806,281424,281425,281426,202044,202045,202046,122664,44543,45803,47063,48323,49583,50843,52103,53363,54623,
    55883,57143,58403,59663,60923,62183,63443,380964,380965,380966,301584,301585,301586,222204,222205,222206,142824,142825,142826,63444,64703,65963,
    67223,68483,69743,71003,72263,73523,74783,76043,77303,78563,449,683,1943,3203,4463,5723,6983,8243,9503,10763,12023,13283,
    14543,15803,17063,18323,19583,20843,22103,23363,24623,25883,27143,28403,29663,30923,32183,33443,34703,35963,37223,38483,39743,41003,
    42263,44783,46043,47303,48563,49823,51083,52343,371124,371125,371126,291744,291745,291746,212364,212365,212366,132984,132985,132986,53604,53605,
    53608,54863,56123,57383,58643,59903,61163,62423,63683,64943,66203,67463,68723,69983,71243,72503,73763,75023,76283,77543,78803,689,
    843,2103,3363,4623,5883,7143,8403,9663,10923,12183,13443,14703,15963,17223,18483,19743,21003,22263,23523,24783,26043,27303,
    28563,29823,31083,32343,33603,34863,36123,37383,38643,39903,41163,42423,43683,44943,46203,47463,48723,49983,51243,52503,55023,56283,
    57543,58803,60063,61323,62583,63843,65103,66363,67623,68883,70143,388924,388925,388926,309544,309545,309546,230164,230165,230166,150784,150785,
    150786,71404,71405,71407,72663,73923,75183,76443,77703,78963,849,983,2243,3503,4763,6023,7283,8543,9803,11063,12323,13583,
    14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,343704,343705,343706,264324,264325,264326,184944,184945,184946,105564,105565,105566,
    26184,26185,26186,26187,27443,28703,29963,31223,32483,33743,35003,36263,37523,38783,40043,41303,42563,43823,45083,46343,47603,48863,
    50123,51383,52643,53903,55163,56423,57683,58943,60203,61463,63983,65243,66503,384024,384025,384026,304644,304645,304646,225264,225265,225266,
    145884,145885,145886,66504,66506,66507,67763,69023,70283,71543,72803,74063,75323,76583,77843,79103,989,1003,2263,3523,4783,6043,
    7303,8563,9823,11083,12343,13603,14863,16123,17383,18643,19903,21163,22423,23683,24943,26203,27463,28723,29983,31243,32503,33763,
    35023,36283,37543,38803,40063,41323,42583,43843,45103,46363,47623,48883,50143,51403,52663,53923,55183,56443,57703,58963,60223,61483,
    62743,65263,66523,67783,69043,70303,389084,389085,389086,309704,309705,309706,230324,230325,230326,150944,150945,150946,71564,71565,71567,72823,
    74083,75343,76603,77863,79123,1009,1043,2303,3563,4823,6083,7343,8603,9863,11123,12383,13643,14903,16163,17423,18683,19943,
    21203,22463,23723,24983,26243,27503,28763,30023,31283,32543,33803,35063,36323,37583,38843,40103,41363,42623,43883,361404,361405,361406,
    282024,282025,282026,202644,202645,202646,123264,45143,46403,47663,48923,50183,51443,52703,53963,55223,56483,57743,59003,60263,61523,62783,
    64043,381564,381565,381566,302184,302185,302186,222804,222805,222806,143424,143425,143426,64044,64045,64048,65303,67823,69083,70343,71603,72863,
    74123,75383,76643,77903,79163,1049,1123,2383,3643,4903,6163,7423,8683,9943,11203,12463,13723,14983,16243,17503,18763,20023,
    21283,22543,23803,25063,26323,27583,28843,30103,31363,32623,33883,35143,36403,37663,38923,40183,41443,42703,43963,45223,46483,47743,
    49003,50263,51523,52783,54043,55303,56563,57823,59083,60343,61603,380384,380385,380386,301004,301005,301006,221624,221625,221626,142244,142245,
    142246,62864,62865,62866,62868,64123,65383,66643,67903,69163,70423,72943,74203,75463,76723,77983,79243,1129,53,1313,3833,5093,
    6353,7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,29033,30293,31553,32813,
    34073,35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,56753,58013,59273,60533,
    61793,63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,173,1433,2693,3953,5213,6473,7733,
    8993,11513,12773,14033,15293,16553,17813,19073,20333,21593,22853,24113,25373,26633,27893,29153,30413,31673,32933,34193,35453,36713,
    37973,39233,40493,41753,43013,44273,45533,46793,48053,49313,50573,51833,53093,54353,55613,56873,58133,59393,60653,61913,63173,64433,
    65693,66953,68213,69473,70733,71993,73253,74513,75773,77033,78293,179,193,1453,2713,3973,5233,6493,7753,9013,10273,12793,
    14053,15313,16573,17833,19093,20353,21613,22873,24133,25393,26653,27913,29173,30433,31693,32953,34213,35473,36733,37993,39253,40513,
    41773,43033,44293,45553,46813,48073,49333,50593,51853,53113,54373,55633,56893,58153,59413,60673,61933,63193,64453,65713,66973,68233,
    69493,70753,72013,73273,74533,75793,77053,78313,199,213,1473,2733,3993,5253,6513,7773,9033,10293,11553,14073,15333,16593,
    17853,19113,20373,21633,22893,24153,25413,26673,27933,29193,30453,31713,32973,34233,35493,36753,38013,39273,40533,41793,43053,44313,
    45573,46833,48093,49353,50613,51873,53133,54393,55653,56913,58173,59433,60693,61953,63213,64473,65733,66993,68253,69513,70773,72033,
    73293,74553,75813,77073,78333,219,233,1493,2753,4013,5273,6533,7793,9053,10313,11573,12833,15353,16613,17873,19133,20393,
    21653,22913,24173,25433,26693,27953,29213,30473,31733,32993,34253,35513,36773,38033,39293,40553,41813,43073,44333,45593,46853,48113,
    49373,50633,51893,53153,54413,55673,56933,58193,59453,60713,61973,63233,64493,65753,67013,68273,69533,70793,72053,73313,74573,75833,
    77093,78353,239,333,1593,2853,4113,5373,6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,
    25533,26793,28053,29313,30573,31833,33093,34353,35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,
    53253,54513,55773,57033,58293,59553,60813,62073,63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,
    373,1633,2893,4153,5413,6673,7933,9193,10453,11713,12973,14233,15493,16753,18013,19273,20533,21793,24313,25573,26833,28093,
    29353,30613,31873,33133,34393,35653,36913,38173,39433,40693,41953,43213,44473,45733,46993,48253,49513,50773,52033,53293,54553,55813,
    57073,58333,59593,60853,62113,63373,64633,65893,67153,68413,69673,70933,72193,73453,74713,75973,77233,78493,379,493,1753,3013,
    4273,5533,6793,8053,9313,10573,11833,13093,14353,15613,16873,18133,19393,20653,21913,23173,24433,25693,26953,28213,29473,31993,
    33253,34513,35773,37033,38293,39553,40813,42073,43333,44593,45853,47113,48373,49633,50893,52153,53413,54673,55933,57193,58453,59713,
    60973,62233,63493,64753,66013,67273,68533,69793,71053,72313,73573,74833,76093,77353,78613,499,513,1773,3033,4293,5553,6813,
    8073,9333,10593,11853,13113,14373,15633,16893,18153,19413,20673,21933,23193,24453,25713,26973,28233,29493,30753,33273,34533,35793,
    37053,38313,39573,40833,42093,43353,44613,45873,47133,48393,49653,50913,52173,53433,54693,55953,57213,58473,59733,60993,62253,63513,
    64773,66033,67293,68553,69813,71073,72333,73593,74853,76113,77373,78633,519,533,1793,3053,4313,5573,6833,8093,9353,10613,
    11873,13133,14393,15653,16913,18173,19433,20693,21953,23213,24473,25733,26993,28253,29513,30773,32033,34553,35813,37073,38333,39593,
    40853,42113,43373,44633,45893,47153,48413,49673,50933,52193,53453,54713,55973,57233,58493,59753,61013,62273,63533,64793,66053,67313,
    68573,69833,71093,72353,73613,74873,76133,77393,78653,539,653,1913,3173,4433,5693,6953,8213,9473,10733,11993,13253,14513,
    15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,33413,34673,35933,37193,38453,39713,42233,43493,
    44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,62393,63653,64913,66173,67433,68693,69953,71213,
    72473,73733,74993,76253,77513,78773,659,813,2073,3333,4593,5853,7113,8373,9633,10893,12153,13413,14673,15933,17193,18453,
    19713,20973,22233,23493,24753,26013,27273,28533,29793,31053,32313,33573,34833,36093,37353,38613,39873,41133,42393,43653,44913,46173,
    47433,48693,49953,52473,53733,54993,56253,57513,58773,60033,61293,62553,63813,65073,66333,67593,68853,70113,71373,72633,73893,75153,
    76413,77673,78933,819,833,2093,3353,4613,5873,7133,8393,9653,10913,12173,13433,14693,15953,17213,18473,19733,20993,22253,
    23513,24773,26033,27293,28553,29813,31073,32333,33593,34853,36113,37373,38633,39893,41153,42413,43673,44933,46193,47453,48713,49973,
    51233,53753,55013,56273,57533,58793,60053,61313,62573,63833,65093,66353,67613,68873,70133,71393,72653,73913,75173,76433,77693,78953,
    839,973,2233,3493,4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,23653,24913,26173,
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

theorem portfolio_checked : MultiPortfolio740.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x6ec470a08,0x688010008) t arithmetic) :
    WallInput.Required (0x6ec470a08,0x688010008) :=
  MultiPortfolio740.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section MultiCramer740
-- Generated by generate.py from the portfolio core at 740 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary740
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x6ec470a08,0x688010008)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x915d0f47b6568bb2b2420bf98608553c619c92a32d48fc7492339c488ce391c40b481d5291547a47adc185ffc03c590790e4e9473e30929a9848f3df922b0748844e8c80aa42d9f191bb764814bd914be547a52c90dc5447359b906cc346c60a92920348eb4a922272487bb991b2e1480c28914350479c9790d3bf472d068b29624182a990642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c480393913abb47940285e6013c3f4890cb2a4724718fec0846454f8f7c7745d5be
          else
            0x92c62a491f7192bd954916dc924e0448a74b92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda48962191cd49482690915db847b6ff929b4148f488922bb04884f791bc1f481566914c8e47a5d59292ac48ebf392231b487c629143f9479d4090d468472daf8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d8c9a6942f3b091d535482e7c86807b3cd9c292abc2490509923c314895788c91d442eb1b91cca04825e78c2243427b8a
        else
          if p < 3 then
            0x8c9c6442f5ab91d73048307792adbd490704923e2c48977391ce9b4827e2915f0a47b85192a52848fe6f923597488ede91c606481f4d91567547afbc92c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca8c932642ec6d91cdf2482739915e6147b7a88bb404420d4b92a47f48fdc69234ee488e359155cc47af1390e63b473f82929bea48f531922c594885a091bcc848160f914d3747a67e90dda64736ed906e1546c75c
          else
            0x922328487c6f914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef8ca64b42ff9292b7a44910eb92481348a15a8c9db642f6fd91d8824831c98c2e2542876c92c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a008
      else
        if p < 6 then
          if p < 5 then
            0x91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b592a48c48fdd39234fb488e429155d947af2090e648473f8f929bf748f53e922c664885ad91bcd548161c90ddb34736fa906e2246c76992c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec38c9b1f42f46691d5eb482f3292ac784905bf923ce748962e91cd5648269d915dc547b70c86090b3c6252929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a4736519292b948ec00
          else
            0x92bf9d4918e492500c48a95392b70849104f92477748a0be8c9d1a42f66191d7e648312d92ae734907ba923ee248982991cf51482898915fc047b907860b063c644d92c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a01591d73d48308492adca490711923e394897808c93dc42ed2391cea84827ef915f1747b85e92a53548fe7c9235a4488eeb91c613481f5a91568247afc990e6f147403892c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c
        else
          if p < 7 then
            0x924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92c6ed49203492b5c3490f0a924632489f7992ad2e490675923d9d4896e4915e7b47b7c2929c0448f54b922c734885ba914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a1678c9dc342f70a91d88f4831d68683d53cdd1c92c832492179
          else
            0x92c84c49219392b72249106992479148a0d892ae8d4907d4923efc489843915fda47b92192c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892a54f48fe969235be488f0591569c47afe390e70b47405292ca3a49238192c9914922d892c0fc491a4392516b48aab292c8e849222f92c05349199a9250c248aa0992b7be49110592482d48a17491d89c4831e392c7964920dd92bf01491848
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e8c9dea42f73191d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d48315492ae9a4907e1923f0948985091cf784828bf915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a18191d8a94831f0
          else
            0x92a3e448fd2b923453488d9a91c4c2481e0991553147ae788600773c59be90e5a0473ee7929b4f48f496922bbe48850591bc2d481574914c9c47a5e3906d7a46c6c19292ba48ec01922329487c7091b398480cdf914407479d4e90d476472dbd9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b
        else
          if p < 11 then
            0x924626489f6d91d695482fdc8c2c3842857f92ad22490669923d914896d891ce004827478c23a3427cea915e6f47b7b692a48d48fdd49234fc488e4391c56b481eb29155da47af2190e649473f908b3bec419533929bf848f53f922c674885ae91bcd648161d8c1279426bc090ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a75992b50e490e5592457d489ec48c9b2042f46791d5ec482f338681323cda7992ac794905c0923ce848962f91cd5748269e915dc647b70d
          else
            0x86832d3cdc7492ae744907bb923ee348982a8c948642edcd91cf524828998c24f5427e3c915fc147b9088bb564420eab860b073c644e92c78a4920d192bef549183c924f6448a8ab8ca50742fe4e92b660490fa79246cf48a01691d73e4830858c2ce142862892adcb490712923e3a48978191cea94827f0915f1847b85f92a53648fe7d9235a5488eec8c8b4842e48f91c614481f5b91568347afca90e6f247403992c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe
      else
        if p < 14 then
          if p < 13 then
            0x915e7c47b7c392a49a48fde1923509488e509155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a699906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b91d8904831d78c2e3342877a8683d63cdd1d92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf8c9d1b42f66291d7e748312e
          else
            0x92b7bf49110692482e48a17591d89d4831e492c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b92ae814907c8923ef048983791cf5f4828a6915fce47b91592c7974920de92bf02491849924f7148a8b892b66d490fb49246dc48a02391d74b48309292a54348fe8a9235b2488ef991c621481f6891569047afd792c6ee49203592be594917a0924ec848a80f92b5c4490f0b924633489f7a91d6a2482fe992ad2f490676923d9e4896e591ce0d482754
        else
          if p < 15 then
            0x92479248a0d991d80148314892ae8e4907d5923efd4898448c94a042ede791cf6c4828b3915fdb47b9228bb57e420ec592c7a44920eb92bf0f491856924f7e48a8c58ca52142fe6892b67a490fc19246e948a03091d75848309f8c2cfb42864292ade549072c923e5448979b91cec348280a915f3247b87992a55048fe979235bf488f0691c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab392c8e949223092c05449199b9250c348aa0a
          else
            0x9250dd48aa2492b7d949112092484848a18f91d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e68c9d4242f68991d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c8f649223d92c0614919a89250d048aa178ca67342ffba92b7cc49111392483b48a18291d8aa4831f18c2e4d42879492c84d49219492bfb84918ff92502748a96e92b72349106a
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x9155e847af2f90e657473f9e929c0648f54d91bce448162b90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c8c9df842f73f91d8c448320b8c2e674287ae92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b5
          else
            0x8c9d2942f67091d7f548313c92ae824907c9923ef148983891cf604828a7915fcf47b916860b153c645c92c7984920df92bf0349184a924f7248a8b992b66e490fb591d74c48309392add9490720923e4848978f91ceb74827fe915f2647b86d92a54448fe8b9235b3488efa91c622481f6991569147afd890e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c91d6a3482fea92ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde292350a488e51
        else
          if p < 19 then
            0x923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692ade649072d923e5548979c91cec448280b8c2467427dae92a55148fe989235c0488f0791c62f481f7690e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b92b7c049110792482f48a1768c9dd242f71991d89e4831e58683e43cdd2b92c84149218892bfac4918f392501b48a96292b71749105e92478648a0cd
          else
            0x91d8b84831ff8c2e5b4287a292c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b4898528c94ae42edf591cf7a4828c1915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a18391d8ab4831f28c2e4e42879592c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6
      else
        if p < 22 then
          if p < 21 then
            0x9235c1488f0891569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d8c9df942f74091d8c548320c86840b3cdd5292ca5649239d92c9ad4922f492c118491a5f92518748aace92c90449224b92c06f4919b69250de48aa258ca68142ffc892b7da49112192484948a190
          else
            0x9247a148a0e891d81048315792ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac292c8f849223f92c0634919aa9250d248aa1992b7ce49111592483d48a18491d8ac4831f392c84f49219692b72549106c92479448a0db92ae904907d7923eff489846915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc391d75a4830a192ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe99
        else
          if p < 23 then
            0x923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae992ca644923ab92c9bb49230292c126491a6d92519548aadc92c91249225992c07d4919c49250ec48aa3392b7e849112f92485748a19e91d8c648320d92ca5749239e92c9ae4922f592c119491a6092518848aacf92c90549224c92c0704919b79250df48aa2692b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d92b732491079
          else
            0x92c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa278ca68342ffca92b7dc49112392484b48a19291d8ba4832018c2e5d4287a492c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x41e9a5803ba4417a143bcfb77fcc13307afd8a41ab3546387942948427bd78d3037328a692ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a08c9dfc42f74391d8c848320f92ca7f4923c692ca724923b992c9c9492310
          else
            0x3c51c48588ec308d793b72a279c4a142fcee4284c88681248c927d86788f420ca23c6245805ea142da9a3cc0ac8ba23136a6be8c78be85ef3f857fae30843b3af9d38c2ad88677e636b73f42e2868c19ae3cc8984203648055634193d33be9767fe5d23094bc426a608ba18885f72b804cce8b31f785879a3636847a32e0411bad3b71507f6dac301c968c78153cb76e8b98f385ee96804439857f057fd4a87a2a4b8ab9d13b68bb3014012a69a440a3873af92a73a0cc244fb68bffef3caed9
        else
          if p < 27 then
            0x42e3e54204c341953285918e7a3cd442db50426bbf8b33568588f9411d0c2a739842fcfb8c2b8e8c22f93cd1e3420caf805eae8c8160426b168ba23e418bf47fddf3308cdd8c78cb8b99a93bd90230844840a43d3cdd0f42fee98c9d0d4286c386831f8c9478867a8a420e9d3c644080609c8ca4f98c2cd342ed163cd3288bb4ad860a5036b93a8c8b3a86714c42055f3c5b0280575e42fd9742f5028681cd8679388609a7805f4a42e3d88bab6f3c5a593beac87a3cc78c81fc3cc15541fc21
          else
            0x8c9ddd3cdd3642f67b42ede68bb57d3c646742fe6742f5d24286418c93f63cd34f420e1b3c63be42e4a88bac3f8592513096de8ca70e8ca6658c2e3f3cdd2942fe5a8c9c7e42863442ed303cd3428bb4c736b9548c9bd58c93408609c142db5d8ba2f485890642877942fef68c2d8942edcc8c24f43cd3de420eaa8060a942fe4d8c9c718c2ce0427d928bb4ba860a5d80600042e48e8c1bb642056c8b3c948592373641217a3d7d42fda48c9bc88c2c378c93333cd28c8bb4118609b4805f57
      else
        if p < 30 then
          if p < 29 then
            0x36b00a3bead636407930961c42db5186681c8b33577fde9d411d0d3b72b0741a5242fcfc8c2b8f42ebd28c22fa86789d420cb036b7f64273ac8670088baad436af618b3b438590e6363fd07a3c2c8c8161426b173cc0ba8ba23f804d858ac31d35c7aa79c4068c78cc8c093b3cb8258b99aa8044f08b2a197fd55f85102b79bb7174111440a43e354f848ca7358ca68c42f73e8c2e663cdd508ca72842ffc64287a08ca5d642f6888c2db08c94ac867abe420ed13c64748060d08ca71b8ca672
          else
            0x42f7188c2e408683e342ff044286de86833a8c9493867aa5420eb83c645b8060b742fe5b8c9c7f4286353cdbd88c8b5586716742057a8057798ca46b8c9bd68c2c453cdb2f8c93413cd29a420d6636b8ac42e3f33c5a743beae37a3ce242db5e8668298ba2f5804e3b3b72bd8c2d8a867a9836b9f18c9c723cdbcb8c93dd427d933cd3368bb4bb8060018c1bb742056d3c5b1036b0b34195dc3beb7f7fe7db3096c58c9bc93cdb228c93343cd28d8bb412805f5842e3e68670b14204c43c5a67
        else
          if p < 31 then
            0x420eb98060b88ca51542863642ed328c245a8679fd420e1036b95642e49d8c1bc542057b8b3ca33641307a3d8c8ca46c42858d42ec89427cf8867954420d6736b8ad42e3f44204d285919d7a3ce38c1287418cac3637f2411d1b86840a42ffc78c9deb4287a13cdd448ca5d78c2db142edf43cd4068bb58b860b2e36ba188c9dde3cdd3742ff1142f67c868347867ab2860b218060c442f5d386829e8c93f73cd350420e1c36b96242e4a98671748bac408601e33beb997a3d988ca70f8ca666
          else
            if p < 32 then
              0x8ca72b42ffc98c9ded4287a33cdd4642ff208c9d444286fa42edf63cd4088bb58d36ba1a8ca71e8ca6758c9de08c2e4f3cdd398c9d378c94a2860b2342fe6a4286448c93f93cd352420e1e36b9648c8b644205893beb9b8c2e688ca72a8c9dec3cdd4542ff1f8c9d438c2db2427e648bb58c860b2f8060d28ca71d8c9ddf3cdd3842ff128c9d368c2da58c94a13cd3fa8bb57f860b228060c542fe698c93f83cd3518c8b638c1bd24195f73beb9a42ffae8c2e4142ff058c2d988c25033cd3ed
            else
              0x4300818ca6918c2e6b43008042ffd742f74286840d43007342f73586840042ff2142f68c4286fb8c94b03cd409420ed53c647843008c43007f42ffd64287b086840c

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62570 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62570 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary740

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary740 (table)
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

theorem cramer_checked : cramer.length = 197 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section WallGroup740
-- Generated by generate.py from 740 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer740

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup740
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary740 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4753 through 4778.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,4],false,5), ⟨60501,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60501,false)]⟩,
   ⟨2,[(835,false),(60501,false)]⟩,
   ⟨3,[(836,false),(60501,false)]⟩,
   ⟨4,[(837,false),(60501,false)]⟩,
   ⟨7,[(840,false),(60501,false)]⟩,
   ⟨8,[(841,false),(60501,false)]⟩,
   ⟨9,[(842,false),(60501,false)]⟩,
   ⟨10,[(843,false),(60501,false)]⟩,
   ⟨11,[(844,false),(60501,false)]⟩,
   ⟨12,[(845,false),(60501,false)]⟩,
   ⟨13,[(846,false),(60501,false)]⟩,
   ⟨16,[(849,false),(60501,false)]⟩,
   ⟨17,[(850,false),(60501,false)]⟩,
   ⟨18,[(851,false),(60501,false)]⟩,
   ⟨19,[(852,false),(60501,false)]⟩,
   ⟨20,[(853,false),(60501,false)]⟩,
   ⟨21,[(854,false),(60501,false)]⟩,
   ⟨22,[(855,false),(60501,false)]⟩,
   ⟨23,[(856,false),(60501,false)]⟩,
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

-- Optional core positions 4779 through 4779.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,9],true,5), ⟨60528,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨22,[(855,false),(60528,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4780 through 4808.
def bundle2 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60592,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨1,[(834,false),(60592,false)]⟩,
   ⟨2,[(835,false),(60592,false)]⟩,
   ⟨3,[(836,false),(60592,false)]⟩,
   ⟨8,[(841,false),(60592,false)]⟩,
   ⟨9,[(842,false),(60592,false)]⟩,
   ⟨10,[(843,false),(60592,false)]⟩,
   ⟨11,[(844,false),(60592,false)]⟩,
   ⟨16,[(849,false),(60592,false)]⟩,
   ⟨17,[(850,false),(60592,false)]⟩,
   ⟨18,[(851,false),(60592,false)]⟩,
   ⟨19,[(852,false),(60592,false)]⟩,
   ⟨24,[(857,false),(60592,false)]⟩,
   ⟨25,[(858,false),(60592,false)]⟩,
   ⟨26,[(859,false),(60592,false)]⟩,
   ⟨27,[(860,false),(60592,false)]⟩,
   ⟨32,[(865,false),(60592,false)]⟩,
   ⟨33,[(866,false),(60592,false)]⟩,
   ⟨34,[(867,false),(60592,false)]⟩,
   ⟨35,[(868,false),(60592,false)]⟩,
   ⟨40,[(873,false),(60592,false)]⟩,
   ⟨41,[(874,false),(60592,false)]⟩,
   ⟨42,[(875,false),(60592,false)]⟩,
   ⟨43,[(876,false),(60592,false)]⟩,
   ⟨48,[(881,false),(60592,false)]⟩,
   ⟨49,[(882,false),(60592,false)]⟩,
   ⟨50,[(883,false),(60592,false)]⟩,
   ⟨51,[(884,false),(60592,false)]⟩,
   ⟨56,[(889,false),(60592,false)]⟩,
   ⟨57,[(890,false),(60592,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4809 through 4814.
def bundle3 : Bundle :=
  ⟨(![0,1,3,4,10],true,5), ⟨60598,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨20,[(853,false),(60598,false),(62143,false)]⟩,
   ⟨21,[(854,false),(60598,false),(62143,false)]⟩,
   ⟨22,[(855,false),(60598,false),(62143,false)]⟩,
   ⟨23,[(856,false),(60598,false),(62143,false)]⟩,
   ⟨28,[(861,false),(60598,false),(62143,false)]⟩,
   ⟨29,[(862,false),(60598,false),(62143,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4815 through 4821.
def bundle4 : Bundle :=
  ⟨(![0,3,4,7,11],true,2), ⟨60926,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨18,[(851,false),(60926,false)]⟩,
   ⟨35,[(868,false),(60926,false)]⟩,
   ⟨42,[(875,false),(60926,false)]⟩,
   ⟨48,[(881,false),(60926,false)]⟩,
   ⟨49,[(882,false),(60926,false)]⟩,
   ⟨56,[(889,false),(60926,false)]⟩,
   ⟨57,[(890,false),(60926,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4822 through 4823.
def bundle5 : Bundle :=
  ⟨(![0,3,4,8,11],false,1), ⟨60929,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨52,[(885,false),(60929,false),(62264,true)]⟩,
   ⟨60,[(893,false),(60929,false),(62264,true)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4824 through 4825.
def bundle6 : Bundle :=
  ⟨(![0,3,7,8,11],true,4), ⟨60958,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨62213,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨38,[(871,false),(60958,false)]⟩,
   ⟨39,[(872,false),(60958,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4826 through 4855.
def bundle7 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61106,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨2,[(835,false),(61106,false)]⟩,
   ⟨4,[(837,false),(61106,false)]⟩,
   ⟨6,[(839,false),(61106,false)]⟩,
   ⟨8,[(841,false),(61106,false)]⟩,
   ⟨10,[(843,false),(61106,false)]⟩,
   ⟨12,[(845,false),(61106,false)]⟩,
   ⟨16,[(849,false),(61106,false)]⟩,
   ⟨18,[(851,false),(61106,false)]⟩,
   ⟨20,[(853,false),(61106,false)]⟩,
   ⟨22,[(855,false),(61106,false)]⟩,
   ⟨24,[(857,false),(61106,false)]⟩,
   ⟨26,[(859,false),(61106,false)]⟩,
   ⟨28,[(861,false),(61106,false)]⟩,
   ⟨30,[(863,false),(61106,false)]⟩,
   ⟨32,[(865,false),(61106,false)]⟩,
   ⟨34,[(867,false),(61106,false)]⟩,
   ⟨36,[(869,false),(61106,false)]⟩,
   ⟨38,[(871,false),(61106,false)]⟩,
   ⟨40,[(873,false),(61106,false)]⟩,
   ⟨42,[(875,false),(61106,false)]⟩,
   ⟨44,[(877,false),(61106,false)]⟩,
   ⟨46,[(879,false),(61106,false)]⟩,
   ⟨48,[(881,false),(61106,false)]⟩,
   ⟨50,[(883,false),(61106,false)]⟩,
   ⟨52,[(885,false),(61106,false)]⟩,
   ⟨54,[(887,false),(61106,false)]⟩,
   ⟨56,[(889,false),(61106,false)]⟩,
   ⟨58,[(891,false),(61106,false)]⟩,
   ⟨60,[(893,false),(61106,false)]⟩,
   ⟨62,[(895,false),(61106,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4856 through 4859.
def bundle8 : Bundle :=
  ⟨(![1,2,3,5,9],true,0), ⟨61124,![0,1,2,3,4,5]⟩,
   ![⟨62093,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨24,[(857,false),(61124,false),(62093,false)]⟩,
   ⟨28,[(861,false),(61124,false),(62093,false)]⟩,
   ⟨56,[(889,false),(61124,false),(62093,false)]⟩,
   ⟨60,[(893,false),(61124,false),(62093,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4860 through 4860.
def bundle9 : Bundle :=
  ⟨(![1,2,4,6,9],false,5), ⟨61183,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨24,[(857,false),(61183,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4861 through 4873.
def bundle10 : Bundle :=
  ⟨(![1,3,5,8,10],false,0), ⟨61361,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨14,[(847,false),(61361,false)]⟩,
   ⟨22,[(855,false),(61361,false)]⟩,
   ⟨24,[(857,false),(61361,false)]⟩,
   ⟨28,[(861,false),(61361,false)]⟩,
   ⟨30,[(863,false),(61361,false)]⟩,
   ⟨36,[(869,false),(61361,false)]⟩,
   ⟨38,[(871,false),(61361,false)]⟩,
   ⟨44,[(877,false),(61361,false)]⟩,
   ⟨48,[(881,false),(61361,false)]⟩,
   ⟨50,[(883,false),(61361,false)]⟩,
   ⟨52,[(885,false),(61361,false)]⟩,
   ⟨54,[(887,false),(61361,false)]⟩,
   ⟨56,[(889,false),(61361,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4874 through 4877.
def bundle11 : Bundle :=
  ⟨(![1,3,5,9,10],true,0), ⟨61366,![0,1,2,3,4,5]⟩,
   ![⟨62150,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62328,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62388,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨20,[(853,false),(61366,false),(62150,false)]⟩,
   ⟨28,[(861,false),(61366,false),(62150,false)]⟩,
   ⟨52,[(885,false),(61366,false),(62150,false)]⟩,
   ⟨60,[(893,false),(61366,false),(62150,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4878 through 4878.
def bundle12 : Bundle :=
  ⟨(![1,4,6,9,10],false,5), ⟨61463,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62359,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨30,[(863,false),(61463,false),(62427,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4879 through 4883.
def bundle13 : Bundle :=
  ⟨(![2,3,5,7,10],true,0), ⟨61626,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨26,[(859,false),(61626,false)]⟩,
   ⟨34,[(867,false),(61626,false)]⟩,
   ⟨42,[(875,false),(61626,false)]⟩,
   ⟨54,[(887,false),(61626,false)]⟩,
   ⟨58,[(891,false),(61626,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4884 through 4886.
def bundle14 : Bundle :=
  ⟨(![3,4,6,7,11],true,2), ⟨61870,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨11,[(844,false),(61870,false)]⟩,
   ⟨43,[(876,false),(61870,false)]⟩,
   ⟨58,[(891,false),(61870,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4887 through 4905.
def bundle15 : Bundle :=
  ⟨(![3,5,7,8,10],false,0), ⟨61919,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨6,[(839,false),(61919,false)]⟩,
   ⟨10,[(843,false),(61919,false)]⟩,
   ⟨14,[(847,false),(61919,false)]⟩,
   ⟨16,[(849,false),(61919,false)]⟩,
   ⟨18,[(851,false),(61919,false)]⟩,
   ⟨20,[(853,false),(61919,false)]⟩,
   ⟨24,[(857,false),(61919,false)]⟩,
   ⟨26,[(859,false),(61919,false)]⟩,
   ⟨28,[(861,false),(61919,false)]⟩,
   ⟨30,[(863,false),(61919,false)]⟩,
   ⟨38,[(871,false),(61919,false)]⟩,
   ⟨42,[(875,false),(61919,false)]⟩,
   ⟨46,[(879,false),(61919,false)]⟩,
   ⟨48,[(881,false),(61919,false)]⟩,
   ⟨50,[(883,false),(61919,false)]⟩,
   ⟨52,[(885,false),(61919,false)]⟩,
   ⟨54,[(887,false),(61919,false)]⟩,
   ⟨56,[(889,false),(61919,false)]⟩,
   ⟨58,[(891,false),(61919,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4906 through 4906.
def bundle16 : Bundle :=
  ⟨(![4,6,8,9,11],true,1), ⟨62026,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62558,![0,2,3,4,5,1]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62567,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨53,[(886,false),(62026,false),(62567,true)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup740

-- cert36 section WallGroups740
-- Generated by generate.py from 740 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup740

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup740
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary740 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := ((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary740.free] at h
  exact active s h

theorem rows_length : rows.length = 154 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup740

-- cert36 section MinorProducts740
-- Generated by generate.py from 740 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,244 product atoms used by the optional
point-740 core. A second packed table selects 1,251 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts740
open Maths.Counterexample
open MinorDictionary740 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 103773 then
    if x < 92981 then
      if x < 72863 then
        if x < 66114 then
          0xf28ded53102410000ed4d10122f28bed4e101210000ecf710012f28decf810011f299ecbd0fca60000ecbe0fca50000ec7f0fca2f2bfec800fca10000ecdd0fc9ef28decde0fc9df2bf00000fa8b0000f2a20fa88f28eecb60f9960000ecb50f9950000ecbe0f992f28becbd0f991f2bfec610f98ff2bff28e0f8a9f28df2bf0f8a1f28becaf0f8930000ecb00f890f2bfec550f88f0000ec560f88cf28dec660f5b70000ec650f5b40000ec550f4cbf28eec550f4ca0000ec560f4c9f28eec560f4c80000ec570f4c6f28bec580f4c5
        else
          0xf297eebe11c9c0000eeb111a77f297eeb211a74f28deeb21185f0000eeb11185cf367ec571185b0000ec5811858f28dee66117970000ee6511794f28dee60116db0000ee5f116d8f28dee3a111db0000ee39111d8f28ded9d109af0000ed9e109ac0000edbb1098af28bedbc10989f299ed75109860000ed76109850000edb91094af289edba109490000ed7310946f298ed7410945f28ded91108230000ed9210820f28bed82103e70000ed81103e40000ed55103e3f299ed56103e0f28ded561025f0000ed551025c0000ed5410242
      else
        if x < 81046 then
          0xeeca13c95f297efe213a1a0000efe113a19f297efde139b20000efdd139b10000efdc1397ff297efdb1397cf297efb61331e0000efb51331df297efb0132560000efaf13255f29a000012c0e0000f3b812c0d0000f2da12c0af368000012c090000ef87126d6f28def88126d50000ecbd126d2f367ecbe126d1f2bfeeb2125130000eeb112510f297eee91249e0000eeea1249d0000eee71246ff297eee81246c0000eec311e37f297eec411e340000eeed11d46f28deeee11d450000ec7511d42f367ec7611d410000eebd11c9f
        else
          0xff28c16b32018f000016b310183f28c16b2b0003f28c16b2a0183000016b290003000016b2801c7f28b16a3f0047000016a3c0218f28916a3b0098000016a3801bbf28b16a2f003bf28b16a2e01bb000016a2d003b000016a2c0035f28b16a2a01b5000016a29000bf28b169ee018b0000169ed0005f28b169ea01850000169e90039f28a169d601b90000169d50009f28a169b601890000169b50000f1e81573ef28bf1e71573d0000f0ed1573af2bff0ee15739f28df44215493f28ef09113c9a0000f09213c99f2f9eec913c96
    else
      if x < 96268 then
        if x < 93237 then
          0x78000016c3401f2f28e16c330072f28e16c3201f2000016c310072000016c3001ecf28e16c2f006c000016c2c0192f28e16bb30012f28e16bb20192000016bb10012000016bb0000cf28e16bae018c000016bad0006f28e16baa0186000016ba90208000016b9f0088f28d16b9c021ff28c16b9b009f000016b9801f0000016b830070f28d16b8001f5f28c16b770075000016b7401eff28c16b73006f000016b70000a000016b3e018af28d16b3d000af28d16b3c0004000016b3a0184f28d16b390015f28c16b360195000016b35
        else
          0xc4f296178080243f294177f300c30000177f00248f292177ef00c80000177ec0242f292177eb00c20000177e801e4f2951756b006400001756801e2f2911754b00620000175480240f28e16ca700c0000016ca402ce000016ca3014ef28d16ca002e5f28c16c9f0165000016c9c0228f28e16c7700a8000016c7402b6000016c730136f28d16c700204f28e16c470084000016c4402a9f28c16c430129000016c4001fef28e16c3f007e000016c3c02a3f28c16c3b0123000016c3801f8f28e16c370078f28e16c3601f8000016c35
      else
        if x < 99901 then
          0x6300001863a01e3f2a31863901b500001842b0035f2a51842800ae000017a7e022ef29a17a7d010d000017a7a028df29917a790096000017a4e0216f29a17a4d00f5000017a4a0275f29917a49001d00001790a019df2991790901990000178bb0019f297178b801810000178ab0001f297178a802b600001787f0136f2961787c02d8f2921787b0158000017878012af2961786c012400001786a02a4f2961786902a9f29417857012900001785402a3f29417853012300001785000ca00001780e024af2961780d00caf2961780c
        else
          0x9600001955a0216f2b21955901b600001949b0036f2b21949800990000194120219f2af1941100a900001940e0229f2a81940d02110000193fb0091f2a8193f80017000018b360197f29718b35010d000018afe028df2a618afd0153000018afa02d3f2a418af900fb000018ae2027bf2a618ae10151000018ade02d1f29e18add00f5000018ada0275f2a618ad90216f2a61883f009600001883c0124f2a51883a01e6f2a6187cf00660000187cc0124f28b187ca007ef2991864201fe000018641007cf28b1863e01fc00001863d
  else
    if x < 118623 then
      if x < 117196 then
        if x < 115753 then
          0x212f2bd1c33f009200001c33c021100001c33b0091f2b91c338006400001c2ea01e4f2951c2e9009f00001969a021ff2b01969900aa000019696022af2ad19695009300001968a0213f2b0196890211f2a91967b0091000019678006300001965a01e3f2b019659006200001964e01e2f2ad1964d00ba000019596023af2b219595015f00001959202dff2af19591016af2ac1958e02ea00001958d00ae00001957e022ef2b21957d015300001957a02d3f2af19579009c000019562021cf2b219561015100001955e02d1f2a81955d
        else
          0x3500001c9ca01b5f2bf1c9c901af00001c9c7002ff2bf1c9c4001700001c9b60197f2bf1c9b5001100001c9b20191f2bf1c9b1018b00001c9af000b00001c9ae018bf2bf1c9ad000bf2bf1c9ac000500001c9aa0185f2bf1c9a90245f2a61c8ab00c500001c8a802d3f2be1c70b015300001c7080151f2ba1c6fa02d100001c6f900f3f2be1c68a027300001c689009600001c5da0216f2b21c5d9015100001c47a02d1f2b91c479012a00001c43202aaf2951c431012100001c42e02a1f2b91c42d012400001c42a02a4f2951c429
      else
        if x < 118299 then
          0x93f28b1ce18006cf2bf1cdd601e900001cdd30069f28b1cdd0025df2c21ccd300dd00001ccd001caf2c01cbe3004a00001cbe0019af2c01cbc3001a00001cbc0028700001ca170107f2bf1ca1400fb00001ca0e027bf2bf1ca0d00f500001ca0a0275f2bf1ca09026300001c9ff00e3f2bf1c9fc025700001c9f700d700001c9f60257f2bf1c9f500d7f2bf1c9f4024b00001c9ef00cb00001c9ee024bf2bf1c9ed00cbf2bf1c9ec00c500001c9ea0245f2bf1c9e901bb00001c9cf003b00001c9ce01bbf2bf1c9cd003bf2bf1c9cc
        else
          0x96f2c31cf5e009600001cf5c02d300001cf5b02d3f28b1cf590153f28b1cf58006cf2c31cf1602a900001cf130129f28b1cf100066f2c31cf0e02a300001cf0b0123f28b1cf0800b4f2bf1ce4e023400001ce4d009900001ce4a0219f2c21ce4900a8f2bf1ce3e022800001ce3d00a500001ce3a0225f28b1ce39009800001ce360218f2c11ce3500a2f2bf1ce32022200001ce31009f00001ce2e021ff28b1ce2d009200001ce2a0212f2c11ce29009cf2bf1ce26021900001ce230099f28b1ce200096f2bf1ce1e021300001ce1b
    else
      if x < 123538 then
        if x < 119897 then
          0x1f800001d457007800001d45601f8f2c71d4550078f2c71d454006c00001d44e01ecf2c71d44d006600001d44a01e6f2c71d4490202f2c61d39f008200001d39c01fcf2c61d39b007c00001d3980070f2c61d39201f000001d39101eaf2c61d38f006a00001d38c019100001d3330011f2bf1d330018500001d32b0005f2bf1d3280204f2c51d14f008400001d14c01fef2c51d14b007e00001d148006f00001d07201eff28c1d071002200001d05e01a2f2c41d05d009cf2c31cf6602d900001cf630159f28b1cf600216f2c31cf5f
        else
          0x2bcf2cd1e2910263f2c21e1d700e300001e1d4008200001e1960202f2cd1e195007c00001e19201fcf2cd1e191008000001e1660200f2c91e165007a00001e16201faf2c91e1610053f2c21e12e01d300001e12d002200001e12a01a2f2cd1e12901a3f2c21e0d7002300001e0d400a800001d4860228f2c71d4850136f2c61d48202b600001d48100a200001d47e0222f2c71d47d0130f2c61d47a02b000001d479020a00001d463020af2c71d461008af2c71d460008400001d45e0204f2c71d45d007e00001d45a01fef2c71d459
      else
        if x < 133962 then
          0x2a3f2a320b4901fe0000209cf007ef2d4209cc01fc0000209cb007cf2c2209c800f5f2e02086e027500002086d015300002086a02d3f2a220869025df2e02085300dd00002085001d0f2dd20767005000002076401caf2dd20763004a00002076002b600001ea8f0136f2cf1ea8c02d8f2cc1ea8b015800001ea88012a00001ea7e02aaf2cf1ea7d012400001ea7a02a4f2cf1ea7902baf2cc1ea73013a00001ea7000cbf2c31e9ee024b00001e9ed007e00001e98201fef2c71e981006c00001e96e01ecf2c71e96d013c00001e292
        else
          0x22af2e92289f00aa00002289c00a900002289a0229f2e422899009300002287a0213f2b02287901faf2e92286f007a00002286c01f900002286b0079f2e42286801ef00002285b006ff2b02285801e2f2e9228570062000022854023af2ed2279b00ba00002279802ea000022797016af2e822794022ef2ed2278b00ae0000227880096000020bc20216f2e120bc10124000020bbe02a4f2e020bbd0124f2e020bbc0153000020bba02d3f2a320bb90066000020b5201e6f2e120b510124000020b4e02a4f2c220b4d0123000020b4a

private def productPage1 (x : Nat) : Nat :=
  if x < 236962 then
    if x < 177300 then
      if x < 159781 then
        if x < 157839 then
          0xa900002688c00ae00002688a022ef2ee26889009600002686a0216f2ee2686902b90000266eb0139f2f6266e8028df2e1266ab010d0000266a80169f2f52649a02e900002649900ae00002638a022ef2ed2638901fc00002609b007cf2cd26098023af2ee2301b00ba00002301802ea000023017016af2eb23014022ef2ee2300b00ae0000230080222f2ee22ffb00a2000022ff802d2000022ff70152f2eb22ff40216f2ee22feb0096000022fe801fef2ee22fbf007e000022fbc013cf2c622fba0064f2c622e4a01e4000022e49
        else
          0x16500002702202e5f2fc27021027b000026fff00fbf2fd26ffc0257000026fd700d7f2fd26fd40251000026fd300d1f2fd26fd00257000026b3f00d7f2fb26b3c0251000026b3b00d1f2fb26b380047000026abe01c7f2fb26abd0041000026aba01c1f2fb26ab90011000026a7a0191f2fb26a7900c0000026a260240f2f926a2501f2f2f9269f101e60000269eb0066f2f9269e802c2f2cf26973014200002697002b9f2f72696f013900002696c02a4f2cf2694b0124000026948023400002689300b4f2ee268900229f2f72688f
      else
        if x < 164197 then
          0x2a800002814f0128f2922814c00d5f30528106025500002810500cff30528102024f00002810100c9f305280fe02490000280fd00e00000280fa0260f292280f900c3f305280f602430000280f500da0000280f2025af292280f100c80000280ee0248f292280ed00c20000280ea0242f292280e901f800002805f0078f3002805c007200002805a01f2f300280590012000027fba0192f30027fb902b6f30627f7f0136000027f7c02b0f30627f7b0130000027f780068000027e4e01e8f29127e4d011f000027026029ff2fd27025
        else
          0x2baf2a62b493013a00002b490011f00002a8a6029ff3192a8a5016500002a8a202e5f3172a8a1017500002a89e02f5f3122a89d025100002a81f00d1f3192a81c0004f2f92932e018400002932d000200002932a0182f29a293290240f30d2912700c0000029124029ff30c29123011f00002912002f5f30a2911f017500002911c012a000028d7e02aaf30928d7d00d7f2fd28cf60257000028cf5006cf30328c6e01ec000028c6d02b600002817f0136f3072817c02b000002817b0130f307281780135f3052816602b5000028165
    else
      if x < 203630 then
        if x < 201445 then
          0xe9f336312e202690000312e101a9f33631223002900003122002d1f33130d8b0151000030d880130f30930d5602b0000030d55016500003002602e5f33230025017500003002202f5f32e300210212f2bd2fc3b009200002fc380070f3062fbfe01f000002fbfd0035f30e2d1ae01b500002d1ad003200002d1aa01b2f2b22d1a9009f00002c59e021ff3252c59d00c000002c4a60240f3272c4a5016500002c4a202e5f3242c4a1017500002c49e02f5f31e2c49d02bc00002b49b013cf2fd2b49802a3f31b2b497012300002b494
        else
          0x2d3000031b6d0152f2c331b6a02d2000031b69012ff2fd31b3e02af000031b3d0122f33731b3a02a2000031b390129f2fd31b3602a9000031b350128f2c331b3202a8000031b310123f2fd31b2e02a3000031b2d0122f2c331b2a02a2000031b29011f000031926029ff3383192502870000316170107f337316140072f3373152602af000031523012ff2fb3152000a8f3333143e022800003143d00a500003143a0225f2fb3143900a2f333314360222000031435009f000031432021ff2fb3143100eff336312e6026f0000312e5
      else
        if x < 211215 then
          0x136f3423390e02b600003390d02b0f3423390b0130f3423390a02b000003390902c0f2cc338f701400000338f402baf2cc338f3013a0000338f00128f2cc338ee02a80000338ed0122f2cc338ea02a20000338e9025700003387f00d7f3373387c01f8f33c337ff00780000337fc01f2f33c337fb00720000337f802af0000332db012ff305332d80024f33a31c4e01a4000031c4d001ef33a31c4a019e000031c4902e5f33831ba70165f33831ba60165000031ba402f0f33731ba30170f33731ba20170000031ba00153f2fd31b6e
        else
          0x2f5f35a39da101f0000039bdf0070f33b39bdc00c00000395260240f35f39525017500003952202f5f357395210124f35637bd202d3f31b37bcf0153000037bcc02d2000037bcb0152f2e137bc8013cf33837ba602bc000037ba5013a000037ba202baf2e137ba10124f33837b7202a3f31b37b6f0123000037b6c02a2000037b6b0122f2e137b68028100003788f0101f3563788c02dff31a3788b015f000037888011f000036f26029ff35436f250175000036f2202f5f35036f2102cef34333f27014e000033f2402b6f3423390f
  else
    if x < 282803 then
      if x < 259799 then
        if x < 253994 then
          0x2a9f36f3e02900d000003dfd60250f3713dfd500f200003dfd20272f36d3dfd100ca00003dfce024af3713dfcd00c200003dfaa0242f36d3dfa9007ef3683defa01fe00003def9001d00003def6019df3723def5006300003def201e3f36f3def101e400003d34b0064f3673d34802f5f3653d0a7017500003d0a40130f3423d05e02b000003d05d017500003ce2602f5f3643ce2502f5f3633cba7017500003cba4017500003c92602f5f3623c925020800003c7af0088f3403c7ac00c0000039da60240f36039da50175000039da2
        else
          0x129f3803f6d4024af3823f68f00ca00003f68c00c800003f66e0248f37e3f66d012a00003f4ee02aaf3813f4ed006800003f3ce01e8f37d3f3cd006200003f3ca01e2f37d3f3c90197f3693eb37001700003eb3400dd00003ea92025df37a3ea91012300003ea8e02a3f3773ea8d0139f28e3ea88025100003e9bf00d1f3683e9bc024d00003e9bb00cdf28e3e9b801bb00003e487003bf3673e4840031f3743e4820204f3753e1c7008400003e1c402a9f3733e1c3012900003e1c000e300003e02e0263f3723e02d012900003e02a
      else
        if x < 267081 then
          0xd7f372412be02570000412bd00c80000412ba0248f387412b900d1f372412b602510000412b500c20000412b20242f387412b10287f389410ef01070000410ec02d8f386410eb01580000410e802dd0000410e7015df382410e400fbf389410d6027b0000410d50151f382410d00281f3714102301010000410200272f3864101f00f200004101c027d00004101b00fdf29641018006c000040b3601ecf37840b350061f38140b3201e1000040b310066000040b2e01e6f37840b2d0061f29540b2a01e1000040b2902a900003f6d7
        else
          0x840000450b002c2f374450af01420000450ac02a9f3a3450ab01290000450a801ecf3a64507b006c000045078012af37445076003cf3a64502201bc0000450210219f3a344f930099000044f900182f3924252b000200004252800320000417da01b2f38d417d901a40000414930024f38c41490002300004141201a3f38b41411013600004137e02b6f3894137d015800004137a02d8f3874137902aa00004136f012a00004136e02aaf3894136d012af3894136c012400004136a02a4f38941369012200004134a02a2f38741349
    else
      if x < 318785 then
        if x < 299642 then
          0x2d10000492790151000049278027bf3984920300fb0000492000151000048ffa02d1f2ba48ff902c2f38248fdb0142000048fd802a9f3b048fd70129000048fd400f9f3b048f920279000048f9100caf38248f32009c000048ee2021cf3a648ee102d1f2b948d7b0151f2b948d7a02d1000048d790151000048d78012a000048d3202aaf38148d310218f3af48c470098000048c440099000046a160219f3ac46a150092000046a0a0212f3a946a090070f378469d601f00000469d500620000469d201e2f3a9469d10204f3a6450b3
        else
          0x115f3c24dd3e029500004dd3d01fef3c54d95b007e00004d958006400004d88a01e4f3c44d8890202f3c24d59f008200004d59c00e800004ccfe0268f3bf4ccfd010a00004ccfa028af3bb4ccf900dc00004ccf2025cf3bf4ccf100da00004ccc2025af3bb4ccc1002f00004bba601aff3b84bba5008000004bba20200f3b64bba1001d00004bb92019df3b84bb91005000004bb6601d0f3b64bb65004a00004bb6201caf3b64bb61002000004bb4601a0f3b64bb45001a00004bb42019af3b64bb4102d1f2bb4927b0151f2bb4927a
      else
        if x < 332761 then
          0x10a0000513d6028af3d3513d50115f2ce513d202950000513d101fef3c650ee7007e000050ee401f9000050ee30079f2cd50ee0012400004fdfa02a4f3d14fdf902c0f3ce4fdf7014000004fdf400c5f3b94fd6a024500004fd69006c00004fcee01ecf3c54fced02c2f3d04f817014200004f814025cf3d04f7b300dc00004f7b000e000004f7860260f3cc4f7850204f3c34f6f7008400004f6f4008000004f4e60200f3cb4f4e5007a00004f4e201faf3cb4f4e1006000004dd4601e0f3c74dd45011f00004dd42029ff3b24dd41
        else
          0x1caf3dd52ae100f5f3db51e8a0275000051e890041f3db51e5201c1000051e51021cf3da51ddb009c000051dd8027bf3d951dd700fb000051dd40023f3d951c9201a3000051c910165000051a7e02e5f38951a7d0158000051a7a02d8f3d551a79015df3d151a7602dd000051a750142f3d65171602c200005171502bcf3d651713013c00005171002baf3d4516e3013a0000516e0020a0000515bf008af3c8515bc01faf3d4515bb007a0000515b8029300005148f0113f3d65148c0169f3d05148a01190000513da0299f3bf513d9

private def productPage2 (x : Nat) : Nat :=
  if x < 386792 then
    if x < 359412 then
      0x1f5000057be70075f3a457be401e8f3ec57be30068000057be00204f3f057abb0084000057ab802c2f3c257ab70142000057ab4019cf3c2578df001c0000578dc01990000578db0019f2e3578d8009cf3e854de40159f39754de202d9000054de10066f3db54c4c0063f39754c4a01e3000054c49009cf3e7548d0012a0000548ce02aaf3e6548cd01590000548ca02d9f395548c902040000546db0084f3d9546d802020000546d70082f3b8546d401d0f3e354467005000005446401caf3e354463004a000054460004a000052ae2
    else
      if x < 366880 then
        0x9300005990a0213f3ac5990902080000598ff0088f3c6598fc01faf3f2598fb007a0000598f801fc0000598f3007cf3c6598f00053f3e1598b601d30000598b500b4f3f15839202340000583910228f3f15838700a800005838402d80000583830158f3ee583800204f3f15834b008400005834802c2f3c458347014200005834400a900005821a0229f2e65821901fcf3c4581ef007c0000581ec01f90000581eb0079f2e6581e8003bf3db5819201bb0000581910229f2e457c1b00a9000057c180200f3ec57bf70080000057bf4
      else
        0x281f4035e6e7010100005e6e402b0f4025e6e3013000005e6e00275f4035e6d300f500005e6d002a4f4025e6cf012400005e6cc02d200005e6cb0152f36d5e6c800d7f4035e69e025700005e69d0250f4025e65b00d000005e65801c7f3fc5d8bf004700005d8bc01c1f3fc5d8bb004100005d8b801a9f3fc5d89f002900005d89c01eff3fb5d89b006f00005d8980197f3fc5d87f001700005d87c02d1f2f75c20b015100005c208012a00005c1d202aaf3d15c1d1021cf3f15c0f3009c00005c0f0022af3f25992300aa000059920
  else
    if x < 449291 then
      if x < 407033 then
        0x1240000635ee02a4f41a635ed0152f387635ea02d20000635e90251f4036353b00d100006353802b00000623830130f4186238002aa00006237f012af4186237c02a400006237b02a4f418623790124f4186237802b000006177b0130f4166177800c80000616ee0248f37e616ed00c20000616ea0242f37e616e9007800006165e01f8f4086165d01920000615bb0192f408615b90012f408615b80018f4085f236019800005f23501eff4065f1f3006f00005f1f00287f4035e6ef010700005e6ec02b6f4025e6eb013600005e6e8
      else
        0x15100006db08022800006d9ff00a8f4336d9fc021cf4336d9f102e5f4376cda7016500006cda4009800006c9c20218f3af6c9c101f600006c9870076f4156c984021c000069b0f009cf43369b0c00c0000068ea60240f43068ea50165000068ea202e5f42d68ea1011f0000660a6029ff426660a501650000660a202e5f424660a1025700006602700d7f4266602400470000659be01c7f425659bd00c00000643260240f41c64325011f000064322029ff41b6432101360000635fe02b6f41a635fd01300000635fa02b0f41a635f9
    else
      if x < 486614 then
        0x2b5000076cd50145f45776cd002baf3d476963013a00007696000e9f446768e202690000768e102b6f4577578d02b0f45775789014000007577602c0f3ce7577502a9f45273fb70129000073fb402b9f44c73fb30139000073fb002100000724e70090f44c724e4006c0000724ce01ecf44c724cd0088f44b724220208000072421012ff4467172e02af00007172d0145f33771728026f000070fc700eff44670fc400e8000070f820268f44570f8100d10000703720251f4427037101b500007034b0035f4427034802d1f3316db0b
      else
        0xfffff00000000fffff00000000fffff00000000fffff02e900007fd230169f3667fd200136f4577fa6602b600007fa65020e00007f1b7008ef4557f1b40240f4697d02700c000007d0240076f44b7ce6601f600007ce650240f4687c7a700c000007c7a40136f4677b1fc016500007b1fa02e5f4287b1f90158f4657b1f602d800007b1f502c200007b1b30142f4437b1b002c0f3e77b1af014000007b1ac029ff4657a527011f00007a52402dff41a76cf7015f000076cf402dd000076cf3015df34276cf00135f45976cd6

private def productPage (x : Nat) : Nat :=
  if x < 142921 then
    productPage0 x
  else
    if x < 338658 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1d2998e4d8e940c7248749a639203a4731bdf1d2218ded8e904c6f4c747c6379e3a383186a1d1a98c308e8bcc2ed474586175a3a2930baa1d13185d00e874c1c74743460e2a3a14306c71d08983618e82cc0d9c7410606c63a02300371cff980198e7e4bd7c873ec5ebe039f32f5e71cf817af20e7a8bd76c73ce5ebae39e12efa11cef177cc8e754bb30873a45d98039cc2ecb71ce4976598e718bb2bc73805d3fa39ba2e9e51cda174dc8e6c4ba6c4735c5d35a39ab2e9a51cd1170928e67cb8474732c5bcc439932de5e1cc816f2e0e634b7960730e5bca639842de4f
        else
          0x1d9a1dae00ecb8eb938765675c983b253ad161d911d68a0ec70eb1f87632758e83b133995a1d881ccac0ec28e5c08760e72e003afe3842a1d7d9c2140ebe0e107c75ea708363aec374831d749ba3f8eb98dd1dc75c66e8e63add36f391d6d1b7988eb50db76875a26dbb03ac836d4e1d629b6a20eafcd6a9875786b5383ab6357d31d599abe78eac0d5f1c755a6af863aa7355de1d521aaea0ea78d3d98753669eb83a923491d1d479a48a8ea30d24447512692123a80346c61d3e9a35e8e9dcd124874e8689123a6e335921d3599ac48e97cc743474b863a0a3a5631c9f
      else
        if x < 3 then
          0x1e10a21448f07910a047830884cc3c154425c1e07a212d0f031109407806883743c00441b81dfea20db8efe9106d877e88835c3bf1441ac1df5a20d18efa11067c77c48832e3bdf441931deb220c10ef4d105fc77a0882f63bcd441781dd921f5f0eebd0fad0775887d643ba943ea81dd021f470ee750fa2c773487d143b9743e871dca21f420ee390f9fc771687cfc3b8843e7b1dc121ee50edfd0f71c76f287b7c3b7643dbb1db821ec18edb50f5fc76c287a463b5e43d1f1daaa02dd8ed49016dc769e80b5e3b4c405ab1da31fedd8ecf4ed738767476b983b373b5c2
        else
          0x1e7e233e20f3d919f0879e68cf703ce4460421e70a301c0f36d17f8879b08bfb03ccc445f61e64a22f60f319117a4798688bc03cc0445de1e5ea22ea0f2dd11598796888ab83cb1445591e57222a88f295113587944889983c9f444ca1e4e222600f259112f87926889683c90444b21e46a22540f211112987902889463c7e444a21e3da224f8f1e11127078de889343c6c444971e34a22498f1991124078ba8891c3c5a444841e28a218d0f13910c587896886263c48443101e21221858f0fd10c1c7872885fe3c36442fb1e182216e8f0b510b547854885a43c27442c8
    else
      if x < 6 then
        if x < 5 then
          0x1ee5a50460f715262f87b84931683dbf498b01edca4bb70f6d925d907b6692ec03dad492c71ed5249618f69d24aec7b489256e3da1492ae1ecf249560f661232047b2a918f03d8c46f7a1ec4a37bc0f6191bdb87b068ded83d7d46eea1ebd237740f5dd1bb787ae88ddb83d6e46b1e1eb5a358e0f5951a8c47ac48d4523d5946a011eab234fc8f5411a5f47a9a8d2ea3d4a469721ea3a34b40f5051a5187a768d27c3d384693c1e9aa349d8f4bd1a4187a588d1f83d26468fa1e91a34780f4691a0a87a2e8d0503d14468261e872340d0f42119f687a0a8cfa03cff467ce
        else
          0x1f45aa45e0fa1530f387d04987983e7f4c3c21f3e261e00f9d930e787ce6987383e6d4c3721f35261b40f99130c387cc2986183e5b4c2ea1f2c261740f949303087c9e981803e4c4c0b61f24a605a0f919302ac7c869814e3e3d4c07a1f1d2603c0f8dd301b87c68980d83e2e4c0261f15a60120f8a1300687c4a980303e1f4c00e1f0e260060f8592f7447c2697b923e0d4bc361f0525e1a0f81d2f0a87c08978503dfe4bbf11efda5df48f7d5286887be4943403dec4a0fa1ef4a507c0f799283b87bc6941d83ddd4a0a61eed250520f75d282687ba8941303dce4a08e
      else
        if x < 7 then
          0x1fe32aeee8fef5577347f74abb943fb755dc81fda2aee28feb9576f87f56abb783f6f55d6d1fb62aeb50fda5575a07eccabaca3f6055d5e1faeaaeae0fd5d575547ea8aba9a3f4e55d221fa5aae900fd15574587e84aba283f3955d0d1f9b2ae850fccd574207e60aba0a3f2a55cfe1f93aae7e0fbdd568087de8ab3f03eee555221f75aaa8c0fb95553bc7dc4aa9d63ed95539f1f6b2a9cd8fb41546387d9aaa3183ec454d6e1f60aa6b60faed532587d70a99283eb554c8a1f592a6440fab1531f87d52a98f83ea0549be1f4eaa4da0fa5d526c47d28a93523e8e548be
        else
          0x204c2b6a2102555b4e48124ada62408c56d2c2044ab690902195b4648100ad5d6407d56ae7203d2b56f101dd5ab7080e2ad576406e56ab72035ab557101a15aab080caad544406256aa0202e2b54b901655aa4c80acad514405356a8820282b53f101355a9f0808ead4e8404456a692020ab530900ed5a9708070ad4a2403556a492017ab4c2100b15a5e48052ad2e240235667a20102b3381006958ea8802eac74040055634a20012b1a00ffd9579147fe6abc783fed55e2a1ff52af140ff91578787fc2abc383fdb55dfd1fec2aefa8ff3d577947f98abbc43fc955de0
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x20c72bebd1062d5f5e08310afade418557d6b20be2be94905e55f49482ecafa42417057d1a20b6abe8c1059d5f43882c8afa18415b57d0520ac2be81105555f40082a4af9fa414957cea20a32be74105015f378827aaf9b8413757ade209a2bd6a104b95eb488256af590412557ab720912bd59904715eab88232af54840fe57999207dabcc8903d55e60481e4af2f240ec573ee2074ab9f21038d5cf8881c0ae7b040da57156206bab8aa103455c468819cae23040bc56e34205cab714902d95b884815aadc3c40aa56e1c2053ab70a102915b8448142adc1a409e56e09
        else
          0x213630ca5109a58651c84ccc327c42636193c212eb0c7d10969863c084a8c2c6c42516162c2125b0b151092185880847eb7f5a423c5bfa5211cadfd1108d96fe608460b7ef4422d5bf782113adfb7108916fdb0843cb7eb4421b5bf502107adee5908316f71c840cb790c42035bc8420feade25107e96f12083e2b4f6c41ee5a7b420f42d2c310795695f083beb498441dc5a4c020eb2d25b1074d692d0839ab486441ca5a43020e22d2131070569090836ab471641b25a38720d7ad1bf106b168df0834cb450c41a35a27c20ceabec9106695f640832eafb0e419457d83
      else
        if x < 11 then
          0x2196347f910ca5a3fa0864cd1fca432368fdd218eb47e110c69a3ee08628d1e7c431168f3421873479810c21a2b78860ad15b642ff679de217e33cea10bd99e73885e6cf39842ed6796e217533cb610b919e53885c2cf28842db67941216c33c9c90b499e444859ecf21242cc679062164b3c7e10b0d9db488580ced9042bd676c5215d33b5e90ad19da888562ced3042a8623462152b11a210a8988ce8853ec4670429c62336214cb119710a5988cb08520c43ec428d621f42145310f510a1d887a08508c43bc4281621dc213db0eb6909e18759484eac3ac2427261d59
        else
          0x223cba7be911cdd3de488e0e9ee24458741bd222aba0da9113dd06c48898e835244467403a2221ba01c110f5d00b88874e8058443473f6e2218b9fb61104dcf9c88820e7ce0440a73dd5220239ee091005cf6e08754e78b443a773c5021d239e2710e85cf1108736e77c4439873bd821c939cdc90e3dce6c48718e735c4389739a421c1b9ccf10e01ce67086f4e727c43777393c21b8b9a6090db9cd2e486d0e68044365733f821afb96e790d71cb72c86ace553c435372a9c21a6b90e890d29c87248688d20a4434169048219f3482290ceda40f4866ad2044433269018
    else
      if x < 14 then
        if x < 13 then
          0x22ad3d43c11539e9b8c8a96f4dbe45457a54b22a13d2a3914f1e11f48a72f08ea45337847122983c234914a9e10cc8a4ef085e4521783ed228f3c1f291461e0c4c8a2af061e450f7830722863c18191419e0bec8a06f05ee4500782ee227ebc176113dde0b8c89e8f05be44f1782d622773c16a11389e0b2889bef059044d9782be226b3c15e11341e0474899af022a44c77810e22623c086112f9dfcb88976efe5844b577e7e22593bf3a112b1df9c88952efcd0449d77aea224d3bd7411251d41c88922ea0e0448e750662245ba83211215d3ff48904e9fea447c74f85
        else
          0x230a4944c1183a4a00c8c1724ffe460590072230148038117fe401988bf9200c845f68f4b222f9c7a54117b63cfec8bd51e7ee45e48750b22f0c3a839177a1d3f88bb70e9f845d5850da22e94286c11732137c88b9309be045c684de622e1c26f211702137688b7b09bb045b781dd122da40ee4916c6077188b5d03b7845ab81dba22d440ed811689fe7c88b3eff3e0459c7f9e622ccbfcf211659fe7688b26ff3b0458d7f85d22c53fc2a91611ee62c8b02f730e457e7b97e22bdbdcbe115d5ecdd88ae4f66d8456f7b36a22b63d9b0115a5ecd788accf66a8455d7a87a
      else
        if x < 15 then
          0x23794aa7591bbe5539c8dd32a9be46e6954db236bca97b11b5254bd08da32a5d846ce952ea2365ca97411b2254b808d852a49646bf95247235e4a91f91ae6548ec8d672a37646b0951b72356ca8d791aaa546ac8d492a34646a19519f234f4a8cb91a6e5464c8d2b2a3164692951872347ca8bf91a32545ec8d0d296e4468394b7023374a122919ae508f08ccb27ee8466293f69232fc9fb0919664f2ec8cad2796e465393cae232849e561192a4f28c8c8f2793e464493c962320c9e4a118ee4e2cc8c712715e4632938a72317c9c51918a64d9a88c4d26cc04617928a2
        else
          0x23ee55fb311f66afd908fa74e6f047d0a736e23e6d39b211f2a9cd848f8f4e6b247c1a72f323df5397791eee9cb988f714e5c847b2a725823d7d392711eb29c9108f534e48247a6a723923d0534d691e769a6908f354d3444797a699823c8d26b911e3a935c08f1749acc4788a4d6423bfcdebb11df26f5b08edb3565e476a9ab2b23b3cd59391d7a6ac8c8eb73563e47589ab1b23a94d57311d3e6ab708e93355b447469aad0239d4d56591cde6ab1c8e633557e472e9aabb23944d4be91c966a5d48e3f34ffc471c9a7f4238b4d3f911c4e69fa08e1b33122470a99889

private def refPage1 (x : Nat) : Nat :=
  if x < 21 then
    if x < 18 then
      if x < 17 then
        0x245edd6ca922eaeb634916f75b1048b1ba55624575d2a6122aee9528915174a80489fba08a244e5d04412266e81f8912d740f84890b9f822446dcfc01222ae7dd8910f73ee84881b9f6a243f5cfb4121e2e7bf890eb73df8486fb9cef24365ce75921a6e738890cd739c04863b9cd624305ce6a1216ade78490af6f3b24833b71f624185b8f6120aadc46c904f6e2344824b7117240f5b5391206eda9c0902b6c5ec4812b62ec24065adb912026d6dc090076ae1a4800b570523fd56c7911fdeb63c08fe95b1cc47f1ad8e423f5d69ce91fa2b4e548fc557ee447dfabf70
      else
        0x24c4e1c0b1261b0e05093018659c497dc32c424bd61961125df0cae092e98656a4971c32ad24b5e1941925a30c9fc92cb864e4495fc306a24ae61830125670c17892ad860a84953c305124a8618249252b08688928f843404944c219724a0e10c9924ef086289271843104935c217f2499610bd924b2f921492537c8fa4923be3ad24905f1d21246af8d28922f7c690490bbdeca24845ef641240af6da891ff7b6d048f9bdb5e247b5edae1239ef069891c97833848debbfb6246dddfda12362efea891ab77f5048d2bbf9a24665de9e92326ef4d4918d77a6248c3bbd29
    else
      if x < 19 then
        0x252aed2661293f4f9089499a7c804a46d3e1e2521e9f0e128f74f60c9475a7afe4a37d3d76251a69eba128bb3c86894579e4204a28cf20e2512e79021288b3c808943f9e3f04a19cf172250b678b41284f3c59094159e0ce4a07cf0632500e775d127fb3bac093f18df0449f5c6f7824f6623c7127a711e3093c787b7249e0c3db124ed61e1b1275f0f0d093a3874f449cec3a7824e5e1d37127230e9b0937f8749a49bcc3a4a24dce1d24126db0e91493618747c49adc3a3c24d3e1cef126930e770933d87076499bc383724cc61c17126570e0b0931f87046498cc381f
      else
        if x < 20 then
          0x259e7406f12ce7a0350965bccdf44b2ae66f82593f337712c9399bb0963dccdac4b1be66d4258af332312c4b999109619c65e44b09e32f025837197312c0f8cb9095fbc656c4afae32b4257a7191912bc78c8c095d7c644c4ae8e3224256cf18e912b5b8c74095a1c638c4acde31c42560edbb912afb6ddbc9577b6ed64ab8db76825596db0512abf6d8009553b5fdc4aa6dafec25506d7c912a776be209535b5f0c4a97daf7c2548ed75b92a3b6bacc9511b5b304a82daca6253fed652129cf6a1c894e1b50de4a6dda86b25356d4341299369e5894c3b4f284a58da4d6
        else
          0x2611fa25013077d04f49835e826a4c17f4132260a7a0941303bcf6b49817e7b4a4c08f3da0260179dc712fffcee3097f9e77044bf9f3b8025fb79dbb92fcfcedcc97dbe596c4beaf2cac25f3f965492f93cb28497bddf3dc4bdbef9ec25eaf7cf312f4bbe770978ddf07e4bc3ef83b25def7b6512eebbdb209769dd08c4bb1ee83c25d5f738d12ea3b9c409745dcd244b9fee69025c9f727312e43b93709715dbd644b87edeb025c0f6f5312dfbb7a9096d9d2fa44b69e97d025b374be312d8fa5f1096c1d2f764b5de97b725abf460912d53a3020969dd133c4b4be899c
  else
    if x < 24 then
      if x < 22 then
        0x267683813133a81c07099c80d53c4ce106a94266f035489336c1aa2499a9fd35c4cd1fe9a726677f4d193323f9398998bfc9be4cc2fe4db265e7ed39132e7f69a8996dfb4d04cb3fda5e26587ed2e132abf5244994ffa9124ca4fd4852650fea3e9326ff34d89931f9a584c92fcd2a2647fe6901320fe02989901f01484c7af5b9f263bfadcd931c7d6bd898ddeb5e64c65f599226317acc41317fd661898b9eb2f84c56f55b62629faad993137d3de89895e9ef04c47f4f6e26227a7b613107d3d8c987de9ebe4c38f4543261afa29f930bfd14e89859e8a604c26f44aa
      else
        if x < 23 then
          0x26df8c4bf136f0625d09b5428c444da71461826d08a2bb13678515d09b30285b44d95142d026c7865b51363032d809b0c1963c4d830cb1c26be8657e935e832bd49aee195e44d740cae826b70656c935ac32b449aca194464d620ca1f26ae0455b9356422acc9aa61152c4d5008a8c26a6845449352822a049a88113c44d41089d8269f044eb134ec227309a6a10c9c4d320864c2696042e7134a4217109a4c10b824d23085b9268e8425b93468212cc9a280e8a44d11074482685839f3134201cf709a040e76a4cff073ad267e039d5133e41ce8099e60e0644cf007028
        else
          0x27519354493a809aa049d2e4d4fa4e9426a7527459353893a209a9b49d0a4d4d04e76246712739923349399c913289cc8489904e5e244be272d9225e1395490c689ca4486304e49241312723120969390c904a49c7a3ad444e3a1d69f271a0eaed138c4757409c4a3699c4e221b4c4270f8da61138706d2e09c2c3696c4e131b4ac27080da55138346d2809c0e368f44e041b47027008da37137f86d1909bf6368c24df81b45926f90d9ed937bc6cf5c9bd2366244de61b30826f00c51f13774628d09bae314644dd418a2826e70c4ef1372c627509b90313a44dc5189c8
    else
      if x < 25 then
        0x27ccaa2bd13e4d4bd549f20a5e9a4f8a52e8627c3a974213e05429589efca14a84f6f509e127b6284ec93d39244889e96922304f4548dfd27a1246fa93cf1237549e6c8d1ec4f33468ec2796a2ea313ca9175109e488b92a4f2145c8d278d9e89693c60f44909e24757e44f0f3abf027861d5f313c24eaf909e06643e44f00321f0277e990f313be8c87909de2640ea4eee3206d27741869d13b94c34e09dbe592e44edc2c970276c964b313b58b25909d9a543f44eca2a1f82762150f713b04a87b09d76543944eb82a1c8275a950df93ac8a86ec9d5853f644ea929fa8
      else
        if x < 26 then
          0x28403f799141f5fbcbca0eefaa4a50747d51d28373b83b141addc1b0a0caed666506276b2f282e3ab7b14165d5bb0a0a6e2bec5050715ee2826b8af614129c578ca08ee2bbe504171519281f38a88940edc5438a070e2a0850326ef762817b77b6140a591b98a04cc8db85023646d92810323689406991a0ca02ec8cfe501464672280731e151402d8f080a00ac754e500263aa327fe3035493fd981a749fe0c0cc44fed6066027f22df9313f856fc709fbcb7e344fdb5bf1027e62b75a93f255bab49f86adcd44fc056e6827dd2b63393edd5b18c9f3ea8b164f9c54587
        else
          0x14231fdda4a112feec250837ef33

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

def db : Database := MinorProducts.database 62572 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1251).map item

theorem count : rows.length = 1251 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 1,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4908,[(62661,false),(60504,true)]) ∧
    item 1 = (4909,[(62662,false)]) ∧
    item 12 = (4926,[(63649,true),(62143,false),(62093,false)]) ∧
    item 23 = (4944,[(64673,false),(62143,true)]) ∧
    item 211 = (5234,[(96424,false),(1,true)]) ∧
    item 1250 = (6873,[(523555,false)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62572 by omega),
    MinorLinks.extend,MinorDictionary740.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62572 := by
    by_contra! h
    rw [MinorDictionary740.outside _ (Or.inr (show 62570 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts740

-- cert36 section ProductTrace740
-- Generated by generate.py from 740 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts740

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4907. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace740
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts740 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1500530148051143450c014004f013804d142c04c012c50a012804914245080120047141c046011450601100430108041141404000fc50400f803d140c50200f003b00e8039140450000e003713fc03600d44fe00d003313f44fc13ec03200c44fa00c002f00b802d13e402c00ac02a00a44f800a002713dc0260094024008c4f613d402200844f4008001f13cc01e00744f2007001b13c401a0064018005c4f0005801513bc014004c4ee13b401200444ec004000f00384eb00344ea00304e9002c00a002400813a04e7001c00613984e50014004000c002139000100004e3
        else
          0x2900a3028853d14f00a1028009f027853b14e809d027053914e009b02680990260537025c09614d80950250535024c092024409014d008f0238533023408c14c808b022853114c00890220087021852f021408414b8083020852d020408014b052b01fc07e01f407c14a852914a05271498525149052301ec07a01e4078148852101dc07601d407401cc52001c807101c051f01bc06e147806d01b051d01ac06a147051b146806901a0519146006701980650190517018c51614540620184060017c514017805d144c05c016c51201680591444058015c5100158055143c50e
      else
        if x < 3 then
          0x3f00fb15940fa03e456403e00f703d80f5158c0f403cc0f203c456203c00ef15840ee03b40ec15800eb03a80e9157c0e8039c0e603940e4038c55e03880e1157455c03800df03780dd156c0dc036c0da036455a03600d715640d60354558155c0d4034c55603480d103400cf15540ce15500cd03300cb154c0ca032455203200c7154455003180c5031054f030c54e03080c115340c002fc54c02f80bd152c54a152454802f00bb151c0ba02e4546151454402e00b702d80b502d00b3150c0b202c40b002bc54215040ae02b40ac02ac54002a80a902a00a714fc53e02980a5
        else
          0x1664598165c5961654148051c14605145940510143164c1420504592050013f164413e04f4590163c13c04ec13a04e458e04e0137163458c162c58a1624588161c5861614584160c582160458015fc13604d457e04d013315f413204c457c15ec13004bc57a04b812d15e457804b012b15dc12a04a4128049c576049812515d4574049012315cc1220484572048011f15c411e047411c046c570046811915bc118045c56e045811515b4114044c56c0448111044010f043810d15ac10c042c10a042456a0420107041810515a4104040c5680408101159c10003fc0fe03f4566
    else
      if x < 6 then
        if x < 5 then
          0x650193173419206445cc064018f172c18e06345ca063018b172418a06245c8171c5c617145c4062018706185c317081850610183060818106005c105fc17e05f45c005f017b05e85bf05e417805dc17616f817505d017305c817105c05bd05bc16e05b416c05ac16a16f016905a016716ec166059416416e8163058816116e4160057c5b8057815d16dc5b616d45b416cc15c056c5b216c45b0056815916bc158055c5ae055815516b4154054c5ac16ac1520544150053c5aa16a414e053414c052c5a80528149169c5a616945a4168c5a216845a0167c59e167459c166c59a
        else
          0x17f81e307881e107805fd077c1de07741dc17f01db07685fb07641d817e81d707585f917e01d507501d307485f707441d017d81cf07385f507341cc17d05f317c81cb07285f107241c817c01c707185ef17b81c507105ed070c1c217b01c107005eb06fc1be17a81bd06f05e906ec1ba17a05e717981b906e01b706d85e506d41b417901b306c81b106c05e306bc1ae06b41ac17885e106ac1aa06a45e006a01a7177c1a606945de17741a4068c1a206845dc176c1a0067c5da067819d176419c066c5d80668199175c198065c5d6065819517545d4174c5d217445d0173c5ce
      else
        if x < 7 then
          0x18d063318c863118c062f18b862d18b062b18a862918a0627189862518906231888621188061f187861d187061b186861908b422c08ac22a186022908a0617089c2260894224185822308886150884220185021f0878613087421c184821b086861108642181840217085860f0854214084c2121838211084060d083c20e083420c183020b082860b0824208081c60a08182051824204080c6080808201181c20007fc60607f81fd18141fc07ec60407e81f907e01f7180c1f607d41f407cc60207c81f1180460007c01ef07b81ed07b01eb07a85ff07a41e8079c1e607941e4
        else
          0x9e027719a427609d427409cc27209c4668199c27009bc666199466409b826d198c26c09ac66209a82691984268099c6600998265197c264098c65e09882611974260097c65c097825d097025b196c25a0964258095c65a19646580958255195c254094c65609482511954250093c654093824d194c24c092c65209282491944650193c248091c64e091824509102431934242090464c090023f192c23e08f464a1924648191c646191464408f023b190c23a08e464208e0237190423608d464008d023318fc63e18f463c18ec63a18e463818dc23208c463608c063508bc22e
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1a486911a4068f0b3c2ce1a382cd0b3068d1a3068b1a282cb0b282c90b202c70b186890b142c40b0c2c21a202c10b002bf0af86870af42bc0aec2ba1a182b90ae02b70ad86850ad42b41a106831a086811a0067f0acc2b219f82b10ac02af19f42ae0ab42ac0aac67c0aa82a90aa02a719ec2a60a9467a0a902a319e42a20a8467819dc67619d42a00a7c6740a7829d19cc29c0a6c29a0a646720a6029719c42960a546700a502930a4829119bc2900a3c66e0a3828d0a3028b0a2828919b42880a1c2860a142840a0c66c0a082810a0027f09f827d19ac27c09ec66a09e8279
        else
          0xc7c6c20c7831d1b0431c0c6c31a0c643180c5c6c00c583151afc6be1af46bc1aec6ba1ae46b81adc6b61ad43140c4c6b40c483110c406b30c3c30e1ac830d0c306b10c2c30a1ac03090c206af0c1c3060c143041ab83030c086ad0c043000bfc2fe1ab02fd0bf02fb0be82f91aac2f80bdc2f60bd46aa0bd02f30bc82f10bc06a90bbc2ee0bb42ec1aa02eb0ba82e90ba06a71a982e70b986a51a906a31a882e50b902e31a846a00b882e10b8069f0b7c2de1a782dd0b7069d1a7069b0b6c2da1a682d90b606990b5c2d61a602d50b506970b4c2d21a582d10b406951a50693
      else
        if x < 11 then
          0xde86e70de43781b986e50ddc3761b903750dd06e30dcc3721b883710dc036f0db86e11b8036d0db036b0da86df0da43681b783670d986dd0d943640d8c3621b703610d8035f0d786db0d7435c0d6c35a0d643581b683570d583551b643540d4c3520d443500d3c6d80d3834d0d3034b1b5c34a0d243480d1c6d60d183451b543440d0c6d40d083411b4c6d21b443400cfc6d00cf833d1b3c33c0cec6ce1b346cc1b2c33a0ce46ca0ce03370cd83350cd06c90ccc3320cc43301b2032f0cb832d1b1c32c0cac32a0ca46c61b143280c9c3260c946c40c903230c883211b0c320
        else
          0xf287171c587151c507130f243c80f1c3c60f143c41c483c30f087110f043c01c4070f1c3870d0efc3be1c3070b1c283bd0ef03bb0ee87090ee43b81c203b70ed87070ed43b40ecc3b21c183b10ec07050ebc3ae1c103ad0eb07031c087011c003ab0ea86ff0ea43a81bf86fd1bf03a70e983a50e906fb0e8c3a21be83a10e806f90e7c39e0e7439c1be039b0e686f70e646f60e603971bd46f41bcc3960e543940e4c6f20e483911bc46f00e4038f1bbc38e0e346ee0e3038b1bb438a0e243880e1c6ec0e183850e103830e083811bac3800dfc37e1ba86e90df437c1ba037b
    else
      if x < 14 then
        if x < 13 then
          0x1090423108873d1084420107c41e1cf041d107041b106873b1064418105c73a10584151050739104c4121044410103c738103840d103040b1cdc40a102473610204071cd47341ccc406101473210104031cc440210047301cbc4000ffc3fe0ff472e0ff03fb1cb43fa0fe43f80fdc3f60fd472c0fd03f31cac3f20fc472a0fc03ef1ca43ee0fb43ec0fac7280fa83e90fa07270f9c3e60f943e40f8c3e21c983e10f803df0f787250f743dc1c903db0f687231c887210f643d81c803d70f5871f0f543d41c783d30f4871d0f443d01c7071b1c683cf0f387190f343cc1c603cb
        else
          0x1da47681d9c47811dc7661d9476411d84751d8c47411cc76211c84711d8476011c046f11b875f11b446c1d7846b11a875d1d7075b11a4468119c4661d68465119046311887591184460117c45e117445c1d6045b116875711644581d58457115875511544541d5045311484511140753113c44e1d487511d4074f1d3844d113074d112c44a1d30449112074b111c4461d284451110749110c44211044401d2043f10f874710f443c1d1843b10e874510e443810dc4361d1043510d043310c874310c44301d0842f10b842d10b074110ac42a1d0042910a073f109c4261cf8425
      else
        if x < 15 then
          0x1e884bf1e844be1e804bd12f079f1e784bb12e84b912e079d1e7079b1e684b712d879912d44b41e604b312c87971e587951e507931e4879112c44b012bc79012b84ad1e3c4ac12ac78e12a84a91e3478c1e2c78a12a04a71e247881e1c7861e147841e0c7821e044a6129478012904a31dfc4a21df84a1128077d127c49e1df049d127077b126c49a1de8499126049712587791254494124c4921de077712444901dd848f1238775123448c122c48a1dd077312244881dc848712187711214484120c4821dc0481120076f11fc47e1db876d11f447c1db076b11ec47a11e476a
        else
          0x1ebc4e213847ae13804df13787ad13744dc1eb04db13687ab13644d81ea84d713587a913544d4134c4d213447a813404cf13384cd1e9c4cc132c7a613284c913204c71e944c613144c41e904c313087a313044c0

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        0x585815b605558151405350149405150141404f50139404d50131404b501276048d011f4046d011740450c110404310108404110100403f880fc203e880f8203d880f4203c880ec603a100e44038100dc4036100d44034880d02033100ca2031540c32030480bb602dd00b3402bd00ab4029d00a52027d809d20261409530245008d402250085401fd807b401dd0075201c1406e201a9006640189006020178805a40151804e6012900455010c8040300f4c03a300d90031500b5002940095002140075001b20064801450048800e4002900064000900002
      else
        0xb1082c220b0082be20af082ba20ae082b620ad082b220ac082ae20aa902a640a89029e40a69029640a49028e40a29028820a18828420a088280209f8827c209e88278209d88274209c88270209b8826a40999026240979025a409590252409390248609110240408f10238408d1022e608a9022640889021e4085a02106082982064080901fc607e101f5307bd81e96079501e14077501d67074901cc6071981c0606f101b8406d881b2406b181a93069501a140675019940658c1933063d018b4061d01852060c8181205f50179405dc8175205b601676
    else
      if x < 3 then
        0x108d041c71059840f7102944046100103fc40fe103f620fc183ec40fa103e440f8883e020f7103d840f5103d220f3903ca40f1903c240ef903ba40ee083b620ec183ac40e9983a060e71039930e55039140e35038940e15038140df5037940dd5037140db5036b20da4836720d94836320d84835f20d6d035740d4d034f40d2d034740d14834320d04833f20ced033740ccd032f40cad032650c7dc31870c51031040c31030840c11030220c0082fe20bf082f840bd882f420bc102ec40ba102e440b8102dc40b6102d440b4102ce20b3082ca20b2082c62
      else
        0x157505594155505514153505494150d853d614ec8539214d50531414b5052941495052141475051b2146485154143d850b4141d05034140484ff213f484fb213e484f5413c504ed413a504e54138504df2137484db2136484d72135484d32134484cd41328c4c64131084c22130084be212f084ba212e084b6212d084b2212c084ae212b084aa212a084a62129084a221280849e21270849a21260849621250849221240848a612190480611f10478411d10470411b1046841191045e61169045461141044b5111d0443410fd043b410dd0433410b584276
  else
    if x < 6 then
      if x < 5 then
        0x1b0506b981ad506b321ac486af21ab486ab21aa486a721a9486a321a84869d41a65069541a45068d41a250683619fd0679619cd866e519a1866261971865a21959065421948864f3192d0648319110640418f1063a218e08634418c1062c418a1062441881061e21870861a21860861621850861041831060a2182086044180105fb517d945f1517b145e84179885e42178885e02177885da4175905d15173145c84171105c0416f885bc216e885b6416c905ac616a105a44167d459b4164e058c716120580415ed4573815c4856d415ac85692159505614
      else
        0x20f08838420d10830420b1082842098882422081081c42061081622050881222040880972015080141ffc87fd21fec87f741fd487f321fb587e941f9507df61f6d07d741f4d07d121f3c87cd21f2507c541f0507bd41ee507b541ec507ab61e9d07a431e81079c41e61079441e41078c41e21078441e01077a61dca076d51da5076541d85075d41d6c875741d4d074f41d25874541d05073d41ce5073361cb5872671c89071b71c59471151c35070941c15070321c0486fd41be506f541bcc86f121bbc86ec31b9986e151b7506d761b5486cf61b2586c54
    else
      if x < 7 then
        0x271c89c3426fd09bc326e109b4426c109ac4269989a062671099842651098e62630898842611097e625e90976425c9096e425a9096732594896322584895d4256c895922555095142535094a325190942424f9093c224e88934624b9892682489091e42469091642441890c424288908224188902423f908fa423d908f2423b908e86239108e04237108d66234188cc4231988c2422f908ba422d188ae622a188a442281089a62255489142235088b22224888542205087d421ec8875621c5086a72199086242179085862151084d72121484442101083e2
      else
        0xa54429410a4c429210a44429010a3a628d54a31428b14a28428910a2042874ca1a328590a142283d4a0d2282c8a09228150a01427f509fb227e489f7227d489f3227c489ed427a509e54278509df2277489db2275d09d52274c89d12273c89cd2272c89c92

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x109458765484208e210410ed6a876f1840f9e207c9103e3881f043b6741db390ed550812fc409721daea1024288120c3b5d02024510121876a983b51620025100118766603f29a1f94b0fca287e50c3b3781f93d0fc9d8765ec3b4681e5c10fa8b87d4443ca2c1d97d0f99687ccac3b34c1d9a90f99687ccac3b2f41f3250f9918765b43e63c1e58f0f8a90796343e2841f1270f89087c47c3e2321d96c0f2c38795f83b1ee1eb6f0f5b48762c03b1621e9970f4c88763203b1921e9950f4c98762c03d31a1e98b0ec558763083ca5a1e51a
        else
          0xf3d9079e843ca3424dad126d589369449b461df6c125138928843be201dec11249e8924ec3b2b0248df1246c8765543bd781debb1246f8923643b2a41de4911e3788f1a43b1ec1de4911d4688ea2c4750a23a830eec00778244727e239390ec7307776c469de234e90ec65079c143ca34230bf1185c88c2dc461621dd880f3748794683babe22f2f1179487715045b6e22db10ee238775704476e223b10ee098774283b98e1dc020f3378795f83b7be2135f109ac876bb83b7be2131510989884c34426161db380ede2884a54425262128d
      else
        if x < 3 then
          0x16a3c8b51dc5a8e21d8aa0009c8b517c5a8b21d8aa0ec558b51745a8b6001380ec558b51545a8a60012c0ec558b4f745a7b6000d80ec558b4f545a7a6000cc0ec558b4eb45a756000a80ec558001e03b1560006c0ec558b4db45a6d6000480ec5580006055cfa2ae7b1573a8ab9cc3c6fc1e8af1549307a2143cafc1e1a113c9a89e4cc4f25a2792b0f0ac0783dc4e86a274330ed4c0783bc4e6ca273630ed480783b44e5fe272f90ed450782444cc7a2663b0ed1a0782044c95a264ab0ed12079f443cafc1e7cf12c0e89606c4b02a25813
        else
          0x16c2f8b61640032c2d76516bb180068c3b1601d8b116bb38b5d84003442d75d16bad80065c3b1602d75516ba980062c3b1601d8b116b9f8b5ce45ae6e2d731000590762c45ae0e2d701000410762c45adde2d6e90002f0762c45adce2d6e1000290001dc5acfa2d67b0ec580762bc000ee2d678000358b59d45ace61d8b00002f8b59b45acd61d8b0000298b59945acc61d8b00001d8b59545aca61d8b00ec588b595c5aca20003a000178762c03b1620002e0ec57800cb8000461d8b00ec588000880002e1d8b00ec58800058002a22d47f
    else
      if x < 6 then
        if x < 5 then
          0xdd0763245dfbe2efd9000d70763245dfae2efd1000d100125c3b18c001970ec640763240032c0012d1756b8bab443b184000e51754b8baa443b184000d90ec6107630c001b01d8b116ca78b65245b28e2d94116c9f8b64e40047c1d8b116c778b63a45b1ce2d8e1001070b623c5b112004c716c438b62043b15c1d8b116c478b62245b10e2d881000e30762c45b0fe2d87916c3b8b61c4003742d86d16c358006bc3b1601d8b116c378b61a40035c2d86516c3180068c3b1601d8b116c338b6184003442d85f16c2c80125c3b15c1d8b1
        else
          0x187cf8c3e6461f2830c85186418c31f4618f630c75186398763903b1c230857184288004b05e9fa2f4fb17a7a8bd3cc00af21d8cc0ec658bd3f45e9f62f4f517a798009e03b1962f49d17a4d8bd2545e926002481790a8bc84c007f21d8cc0ec668bc5dc5e2e2003440ec66800ce03b19a2f157178a8800c503b1922f0ff1787c8bc3dc5e1e20020e0ec638007dc5e1b0001eb1786a8bc34c3b1901d8c9178578bc2a40038c1d8c9178538bc28400374001f71780e8bc06c3b1901d8c7000fb8bc0603b18e001eb178080763245dfce2efe1
      else
        if x < 7 then
          0x19695876400001f232d15196898764003b20232cf719678800350001f232cb519659876400001c232c9d1964d8764003b1ee32b2d195958cac946564632b1d1958d8008c83b1ee32afd1957d8cabd4655e60021a0ec7b8cab146558632abd1955d8007d83b1ee32ab5195598007a83b1f232937194988013a80074e32825194118ca074650361d8f80003b8c9fdc64fe21d8f618b368c59ac3b1d81d8e718afe8c57ec62bea315f30013c07639c62b8a315c318ade8c56ec004a81d8e718ada8c56cc004901d8e51883f8c41e4620e81d8e5
        else
          0xecb08001c8000ce1d9600ecb0800198000561d9600ecb08000a80003e1d9600ecb0800078000261d9600ecb0800048722ae39151000c48765683b2b238e171c708800868003ee38df51c6f98765600043638d151c6898765603b2ae38d151c6898014687176a38bb30003587656000872388f51c4798765503b2a6388f51c4798004e03b2a6388651c4318e2174710b6000d80eca98e2154710a6000cc000a28e19fc70cf21d9520ecaa8e19fc70cf2004440009c8e19dc70ce21d9520eca98e175470ba6000cc000888cb4d465a6632d2d
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1058765803b2c20020a000ff8765803b2c2001fe000f98765803b2c2001f2000f38765803b2c2001e6000d58765803b2c2001aa000cf8765803b2c20019e000c98765803b2c200192000c38765803b2c2001860ecaf8012187273a3939b000998765803b2c23939f1c9cc8004c87272a39393000938765803b2c23938f1c9c48003a8726da3936b00075876580726ca393630006f876580726ba3935b000698765803b2c23935f1c9ac800348726aa3935300063876580001161d9600ecb0800228000fe1d9600ecb08001f8000e61d960
        else
          0xecb60e7194738c639c5d1ce2d8e7154738a61d96c0ecb68e711c7388239c4c0ecb68e70dc7386239c3c0ecb68e6e9c7374239bac0007e8e669c733421d9660005a8e5f1c72f821d966000548765983b2ce000a80004e8765983b2ce0009c0002a8e5e1c72f021d966000248765983b2ce000480ecb08e50bc72852002ca1ca0e8e506c005661d9601ca0a8e504c0054e1d9600ecb08e4ffc727f2002521c9f68e4fac004d61d9600ecb08e4fbc727d20026a1c9ee8e4f6c004a61d9600ecb08e4f7c727b2002521c9ea8e4f4c0048e1d960
      else
        if x < 11 then
          0x1d38c8004cc3b2f4000eb0ecbd0765ec001d4000df0ecbd000f7c3b2f81d97b0006f00034c3b2f41d97b000690e999c74cc20001f0ecbd0e995c74ca2000070ecbd0765d47453e3a299000e30765d47452e3a291000dd00008c741ca3a0e30ecba00029c7417a3a0bb0ecba00017c3b2e8000530ecba0765d4000a41d975000230765b473d8e39ec11cf660765b473d6e39eb11cf5e0765b473d7e39eb91cf590765b473c4e39e211cf160765b473c2e39e111cf0e0e72747393639c951ce498765b0738fa39c7b1ce3a8e71cc738da39c6b
        else
          0x1e1658766600022a3c2c51e161876660002121d9980eccc800420001523c25d1e12d8f0954784a61d9980eccc8f06bc78352000480ecbd8ea434752163a9051d481800b283b2f63a8fd1d47d8ea3d4751e6002be1d4638ea304004be1d97a0ecbe80097c751841d97b1d45e8ea2ec004a41d97b1d45a8ea2cc0048c3a8af1d4548009ac3b2f41d97b1d4568ea2ac004d43a89d1d44d80154c3b2f81d97b1d44e8ea26c004a41d97b1d44a8ea24c0048c3a73f1d39c8004cc3b2f43a7371d39880049c3b2f41d97b1d3928e9c8c0027c3a71f
    else
      if x < 14 then
        if x < 13 then
          0xecf8104e7c8273241397209c88767b83b3d6410dd2086d904354821a60012c0007e90429c821421d9ea00060903b3c81d921d9ea0005a903b1c81d821d9ea000548767a83b3523d51f1ea8c8f545c7aa22002ca1ea7e8f53ec005661d9a81ea7a8f53cc0054e1d9a80ecd48f539c7a9c20025e001298766a03b352002521e9ee8f4f6c003261d9a81e9828f4c0c0018e1d9a81e96e8f4b6c001a61d9a8000e3876668002ba3c5251e2918766603b3323c3af1e1d4800120002d23c32d1e195876660002ba3c3251e191876660002423c2cd
        else
          0x23014800af83b46a4601723008800a983b46a45ff722ff8917fbc8bfd2002be0ed1a917f5c8bfa2002a60ed1a917dfc8bef20054722fba1172548b926000c70ed1a0004448a27e451390ed150768ac8a26a45133000820768ac8a1ea450f3000640004448a1be450d90ed150004148a1ae450d10ed150003848a16e450b1228579142a43b4541da252279b913cc489e5e44f290011907689489e2e44f110010d105e1482f064177d20bbd905dd482ee61d9f00ecf7905e1482f064177520bb9905de082d4a416a320b4e905a6c82d2a41693
      else
        if x < 15 then
          0x68876a683b53a003d000062876a683b53a003c400050876a683b53a003a00004a876a683b53a0039400038876a68000ca1da9a0ed4e800d90000821da9a0ed4e800d000006a1da9a0ed4e800cd0000221da9a0ed4c934b9c9a5c24d2df2696c8009483b5324d297269488009183b5324d1272689093447c9a232001322688a93444c0024e1da982686a93434c0024e1da980014293375c99ba21da92266ab933544003721da92001139324d4992661da902638a931c4c001361da900007e9304dc982621da8a0ed1a9180dc8c0624602f
        else
          0xed55076ab4009c8001910ed55076ab400920003f126b3f9359e43b53c1daa126b3f9359e4001e01daa126b3b9359c4001c80015126abe9355ec3b5400014526aba9355cc3b540000e526a7a9353cc3b540000910ed50076a84001201da9f001c80002143b5401daa100042076a7c00708000310ed50076a84000601da9b26a2693512c005c01da9d00122934f889a7ae4d3d100122876a68002c21da9a000aa876a683b53a0045400098876a683b53a0043000092876a683b53a0042400080876a683b53a004000007a876a683b53a003f4

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x2810694082c3b5a8001d32810294080c3b5a8001c7280fe9407eca03ea501f30ed6a0006eca03da501eb280f294078c3b5a8001af0ed6a076b540035c00197280ee94076c3b5a80018b280ea94074c3b5a81dad52805f9402e40005c500b52805980008c3b5a84ff7527fb980008c3b5a80015127f7f93fbe43b59c0014527f7b93fbc43b59c000f10ed67076b3c001e01dacf27e4e93f26c001b01daab2702693812c9c08a4e04300170076ab49bffe4dff9002d8137ebc9bf52002510ed55137e9c9bf42002450ed550007c43b554001e5
        else
          0xedbc000444b167a58b3b0edb0076d5cb129a5894b2c4a296250cb127a5893b0011f15a4dcad2625692f2b49495a49cad2421db3a0ed91954534aa296551452a8a19544f4aa2760029c2a81f9540e4004c21db222932e94996ca4caa526530ed82076be4a449e5224929123948904a447e522390014e0001443b5f01daef28d7e946bec00560002510ed77076bbc004a01daef28cf69467ac003201daef28c6e94636c001a01dad52817f940be40041c1dad52817b940bc400404001df28166940b2c3b5a81dad52814f940a640032c001df
      else
        if x < 19 then
          0x31b2d98d954c6ca61dc080ee0198c934c6496002e0001108770080042a1dc020ee02801450003821dc020ee028013003b7fa62c2f31614800b283b7f262a473152098a930c50fa6287b3143a98a1cc3b7f06286d3143598a194c50c61dbf80edf9989734c4b96001200edf9989714c4b86001140008a98911cc48821dbf200060876fc80016a1dbf200030876fc80056261b1730d88876f783b7be61aad30d558009103b78e6004d30025980114c00860023e0ede297e1dcbf0e20012c0007297dff4beff61dbc42d1ae968d6cb46aa5a353
        else
          0x12399c79cce3c21dc46001358771183b88e0026a0ee2399c774ce3b6002520ee2399c754ce3a6002463387f99c3e4003561dc46337ff99bfe4001d61dc46337fb99bfc4001be1dc460ee1e9996dcccb62001a2000ef8770f03b87a001de000908770d83b86e00120000758770480018e1dc1231c4e98e26c0038e1dc0c31c4a98e24c003761dc0c0002f877030000761dc0c0ee0498dd1cc6e826374c0ee0498dd3cc6e926374431b6e98db6cc6daa636d30ee0418d9f4c6cf66367531b39877020c6cda6366b31b3298d98c3b8106365d
    else
      if x < 22 then
        if x < 21 then
          0x3c9269e492c00300001153c7af9e3d643ba9c1dd0b39da69ced2ce768a73b43001651cdefce6f72000df0ee850773ece549a72a4b395229ca90c0047c1dccd37bcf9bde64def2e6f79137bd21bdd34dee966f74537ba18773303b99a6f6df37b6c9bdb5cdeda26f6e43788f9bc464de22e6f111001528773183b9666de4d36f259b7914dbc860029c000608772b03b8aa67e4f33f24800b80005021dc540ee298016003b88e005cb3390f07711cce43a6721b0016507711c00b7e672160ee2399c854ce426002be0012999c7bcce3d21dc46
        else
          0x3e4879f2424f92081dd813e1c79f0e24f870e7c381000e3077604000147c05d3e02d9f0154f80a6002730eebe1efeb4f7f567bfa53dfd18007ec3baf87bf9d3dfcd80078c3baf87bf553dfa980066c3baf87bdf53def99ef7b4f7bd67bde53def18003cc3baf81dd653d34b9e9a44002440010b0eeb207759400214000f30eeb2077594001e41dd650006d077594001841dd6500025077594000640001b0eeb2077594000341dd5d3d0a79e8524005947a0bd3d05d80097c3bab81dd573ce269e712c005381dd553cba79e5d240047c1dd4f
      else
        if x < 23 then
          0x412b180066c3bbb0821df410eca0875d043a2821cf410e48777483bba6821ad410d5a086810408e820414101fa080e50406e820310eee92059b502cd68166540b3187774102cba8165b40b2aa0594c3bba0001c73f6d79fb6a43bb4c001f73f68f9fb4643bb4c1dda73f66e9fb36c0035c0018b0eed307769c00314001393f4ee9fa76c3bb48000f13f3ce9f9e6c3bb48000e53f3ca9f9e4c3bb48000cd0eed2077694001981dda3001e61f59bcfacd21dd920eec79f5494faa467d51d3ea8d9f5440fa6fe7d3793e9bb9f4dc43bb1c1dd89
        else
          0x469d6a34ead1a74a8d3a30006d8779f03bc928a167450b0a2857d142b28a157450a88007183bc928a0f74507880125d141d88a045450218007dc3bc901de4745022a2810c009ec003a744f93a27c843bc8c000254252ba129443bbfc1ddff0000620bed505f660007b0eef420a49d05242001c50eeed20a09505046004050eeee209bf504df6826f541379800aec3bbb0826dd4136d800a8c3bbb01ddd94136fa09b6400544826d541369800a8c3bbb0826954134980096c3bbb08257d412bda095d504ae60019b0eeec2095b504ad682565
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x540002743be38000614bb46a5da2c3be38000554bb42a5da0c3be38002494927ba493c43bd841dec54927ba493c400a901dec34927aa493cc0049092407492008006543bd84001eb48ffaa47fcc3bd801dec148fdba47ec523f5e91fa9000e300089d23e4a91f230ef60077b040092e91e6448ee2a4770c000ee1dec000096a46bdd235e21deba0ef5ea46bdd235e20042c0ef5da46bd5235e60012c0ef5da46995234c6000d8000a8a4623d231121deba0ef5ea4623d231120045046a16a350ac002a61de7c46a0aa3504c002761de7c
        else
          0x90a7a7353d3961df8c0008aa7a7153d3861df8c0007e877e303bec60010a0efb18003683bec6000c24dd46a6ea2d3750a9ba834dd3ea6e9ec3bec01df594d95ba6cac40048c9b1154d88980049c3beb0000eb0efac077d64001bc000c70efac00029d3567e9ab390efa700017c3be9c000530efa72667f5333f6999f54ccf98008ac3be80999e54ccf180084c3be80999854ccc180072c3be80001214bba6a5dd2d2ee8a977430ef8e0003f52ee4a977230ef8e0003052ed9a976cb0ef8e0002d52ed8a976c30ef8e0002a43be381df1d
      else
        if x < 27 then
          0x51a7da8d3d5469e6a34ed51a75877f103bf7ea2e2d51715800b4945c4ea2e2100169877ef945b8ea2dc100145877ef9456fea2b79515bba8adc4002161dfbe0efdea8a47d45232a2914513daa89ecd44f5aa27ab513d2a89e8c3bf78a1dcf50ee4a8771d43b821dfb64fdfaa7efcc0054e1df9c0efcea7efbd3f7d20026a00123877e703bf36005464fd6aa7eb4c0030e1df9c4fceea7e76c001a61df9c00113a7c0bd3e0521df8e0010da7bd9d3dec21df8e0efc7a7bc353de16001de000dd877e383bf1e001ba4f6f7a7b7a40008e1df8e
        else
          0x57c188782180023aaf7ef57bf4878218001daaf7cf57be4abdf1d5ef821e0860f040abd5dd5eae2af56f57ab48007183c102af1bf578dcabc6dd5e3620003a0f017aa6f1553786a9bc80f017aa625553126a98980f013aa467552336a9195548c9aa468151b6ea8db1546d7aa36a43c04c000c154467aa23243c044000b554463aa23043c0440009d0f01107808c00090a55c552ae18002ac3bfe01dfcf51e8aa8f44c0054c1dfcf51e52a8f28c0027c000070efe7077f354776ea3bb151dd7a8eea4004a8a392551c918004143bf98a34fd
    else
      if x < 30 then
        if x < 29 then
          0x78aec3fd761f21e122000488784880010a1e1220f092800c900054eb84175c2088783d83c1f2b84175c2088016983c1eeb83a55c1d1800949703ceb81e1000998783d96648eb3241000b58782d83c16eb321559909800489663feb31f9598fbacc7c4002161e0b6598f3acc784001e61e0b60f05bacc5b5662d60009258392ac1c8c005661e0900f048ac1c3d60e12b070758380800b283c122b069758348ac1a3d60d120025200093ac10d5608661e0900f048ac0f7d607b2b03d7581e88003196064ab032300039878240001f2af837
        else
          0x6177bb0bbc400404001a30f0d00786840034400197616eeb0b76c3c3400018b616eab0b74c3c340c2cbd6165d8000bc3c3401e1a100191b0adc83c342c2b77615b88000897c8dabe46b000d78785603c2b2be3e75f1f08001483c2b2000160f0ac80002979bbebcdd95e6ebaf3744005761e13e5e6e7af372579b8ebcdc10015d8784f979b4ebcda15e6cfaf366579b2ebcd91001518784f83c27ebcd3d5e69d8009697996ebccb1000fd8784f8002a2bb17f5d8bc8784880028abb1775d8b88784880022abb13f5d89caec4dd762621e122
      else
        if x < 31 then
          0x69b0fb4d864005621e2960f13db47535a3a96d1d4568ea18008f83c456cc14d660a5b30515982860029c66027b30124004da1e22a0f116b3013d980920056c000a8b2cdf5966f61e2240f0f9b2193590c96c864564321800a70000ba1e1f2635feb1afec005761e1dc635fab1afcc005761e1dc635eeb1af6d8d7aac6bd3001518787703c3bac6a776353880066988e0ec4701001528786e988dfec46f9001588786e83c37ac46ff6237c8016c188deec46f1001528786e83c37a002a5623790009143c374005450f0de0786ec004881e1a1
        else
          0x72422b9210c0027c000df0f1cd00034c3c7341e39b0006900031c3c7341e393001a900011c3c7281e37f7172eb8b96dc5ca01e37570fc7b87e2400514e1f0570f818008ac3c6e8e06e57037180097c3c6b80020b0f1ae0007fc3c6b80019f0f1ae078d75c0d2ee06910009300022c3c6b80007f0f1ae0001cc3c6b8000670f1ae00007c3c6b8000070f1ae078d740000c000c10f1a9078c15b6c2edb61100152078c15b67fedb3f900098078c1400862db3e20f176b66d3db36920023e0f173b64e15b27060013800078b64c3db26121e2e6

private def payloadPage2 (x : Nat) : Nat :=
  if x < 33 then
    0x90bf8dbdfc6d21e4fa0f264be813df4092002ca7ce66be732c001d61e4c80f25cbe3d3df1e920023e0f24bbd8fd5ec7e6f63ed7b1f5bd8fe1ec6cef63617b1afbd8d643c92c1e4817a527bd292400538ed9ef76cf4bb679ddb3c21e4160f20bbb66b5db356ed9a00f20abb4b1dda58200272768e2bb470c003961e4140f1fc80172dd5e341e3f9002dfbabc48004a6eaeed75775878fe03c7f20025e73fb7b9fda5cfecee7f610f1e7078efc001e41e3bf0006d078efc00184e49cf724e48009ac3c7341e39b724ceb9266c004a41e39b
  else
    0x16abfe91dff4821e50a7fa66bfd32c004d61e508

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

def leftover : Clauses := (List.range 717).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1251 then (item (selector i)).2
  else remaining ((selector i - 1251) % 717)

def suffix : Clauses := (List.range 1968).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 717 ∧ suffix.length = 1968 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1251) % 717,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 717)),rfl⟩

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
    [[(62093,false),(62102,true)],
     [(62661,false),(60504,true)],
     [(62662,false)],
     [(60513,false),(60501,true),(62661,true),(62662,true)],
     [(62664,false),(60502,true)],
     [(62665,false)],
     [(62666,false),(60501,true)],
     [(62667,false)],
     [(60504,false),(62665,true),(62666,true),(60516,true)],
     [(60516,false),(62664,true),(62667,true),(60504,true)],
     [(62900,false)],
     [(62903,false),(60518,true)],
     [(60504,false),(62900,true),(62903,true),(60539,true)],
     [(62143,false),(62147,true)],
     [(63628,false)],
     [(63631,false),(60501,true)],
     [(63632,false)],
     [(63635,false),(60591,true)],
     [(60598,false),(63628,true),(63631,true),(63632,true),(63635,true)],
     [(63649,true),(62143,false),(62093,false)],
     [(63649,false),(62150,true)],
     [(63657,true),(62094,false),(62143,false)],
     [(63657,false),(62151,true)],
     [(63887,true),(60513,false),(62143,false)],
     [(63889,false),(60605,true)],
     [(63890,false)],
     [(63887,false),(60598,true),(63889,true),(63890,true)],
     [(63893,false)],
     [(63894,false),(60598,true)],
     [(60605,false),(63893,true),(63894,true),(60628,true)],
     [(60627,false),(63893,true),(63894,true),(60606,true)],
     [(64136,false)],
     [(64139,false)],
     [(62091,false),(64136,true),(64139,true),(62176,true)],
     [(64669,false),(60638,true)],
     [(64670,false)],
     [(60698,false),(60605,true),(64669,true),(64670,true)],
     [(64673,false),(62143,true)],
     [(64674,false)],
     [(64677,false)],
     [(64678,false),(60605,true)],
     [(60638,false),(64673,true),(64674,true),(64677,true),(64678,true)],
     [(65553,false),(60664,true)],
     [(65554,false)],
     [(60620,false),(65553,true),(65554,true),(60741,true)],
     [(65825,false),(60750,true)],
     [(65826,false)],
     [(60755,false),(65825,true),(65826,true)],
     [(66113,false),(60755,true)],
     [(66114,false)],
     [(60788,false),(66113,true),(66114,true)],
     [(66140,false)],
     [(66143,false),(60758,true)],
     [(60789,false),(66140,true),(66143,true)],
     [(60757,false),(60828,true)],
     [(66528,false),(60758,true)],
     [(66531,false)],
     [(66532,false)],
     [(66535,false),(60802,true)],
     [(60829,false),(66528,true),(66531,true),(66532,true),(66535,true)],
     [(67616,false)],
     [(67619,false),(62093,true)],
     [(60899,false),(60778,true),(67616,true),(67619,true)],
     [(67909,false),(60788,true)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace740

-- cert36 section SumBatch740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-740 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
open Maths.Counterexample
open MinorDictionary740 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts740 (db)
open ProductTrace740 (selector remaining)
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
  4907 ≤ q.core ∧ q.core ≤ 6874 ∧ q.index < 717 ∧
    selector (q.core - 4907) = 1251 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4907 ≤ n ∧ n ≤ 6874 ∧ selector (n - 4907) = 1251 + k ∧
    ProductTrace740.row (n - 4907) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace740.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 717))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts740.truth base B r) ProductTrace740.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts740.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts740.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumOrder740
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch740

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 3 ++ List.range' 4 1)) ++ (List.range' 5 1 ++ (List.range' 6 1 ++ List.range' 7 1))) ++ ((List.range' 8 1 ++ (List.range' 9 3 ++ List.range' 12 1)) ++ (List.range' 13 2 ++ (List.range' 15 1 ++ List.range' 16 1)))) ++ (((List.range' 17 1 ++ (List.range' 18 1 ++ List.range' 19 2)) ++ (List.range' 21 1 ++ (List.range' 22 1 ++ List.range' 23 1))) ++ ((List.range' 24 1 ++ (List.range' 25 1 ++ List.range' 26 1)) ++ (List.range' 27 1 ++ (List.range' 28 1 ++ List.range' 29 1)))))

def packet1 : List Nat :=
  ((((List.range' 30 1 ++ (List.range' 31 1 ++ List.range' 32 1)) ++ (List.range' 33 1 ++ (List.range' 34 1 ++ List.range' 35 1))) ++ ((List.range' 36 1 ++ (List.range' 37 2 ++ List.range' 39 1)) ++ (List.range' 40 1 ++ (List.range' 41 1 ++ List.range' 42 1)))) ++ (((List.range' 43 1 ++ (List.range' 44 1 ++ List.range' 45 1)) ++ (List.range' 46 1 ++ (List.range' 47 1 ++ List.range' 48 1))) ++ ((List.range' 49 1 ++ (List.range' 50 1 ++ List.range' 51 1)) ++ (List.range' 52 1 ++ (List.range' 53 1 ++ List.range' 54 11)))))

def packet2 : List Nat :=
  ((((List.range' 65 33 ++ (List.range' 98 4 ++ List.range' 102 14)) ++ (List.range' 116 7 ++ (List.range' 123 1 ++ List.range' 124 3))) ++ ((List.range' 127 3 ++ (List.range' 130 1 ++ List.range' 131 7)) ++ (List.range' 138 5 ++ (List.range' 143 8 ++ List.range' 151 5)))) ++ (((List.range' 156 1 ++ (List.range' 157 49 ++ List.range' 206 9)) ++ (List.range' 215 11 ++ (List.range' 226 8 ++ List.range' 234 24))) ++ ((List.range' 258 10 ++ (List.range' 268 1 ++ List.range' 269 9)) ++ (List.range' 278 5 ++ (List.range' 283 4 ++ List.range' 287 2)))))

def packet3 : List Nat :=
  ((((List.range' 289 6 ++ (List.range' 295 6 ++ List.range' 301 1)) ++ (List.range' 302 2 ++ (List.range' 304 2 ++ List.range' 306 5))) ++ ((List.range' 311 30 ++ (List.range' 341 14 ++ List.range' 355 9)) ++ (List.range' 364 5 ++ (List.range' 369 15 ++ List.range' 384 5)))) ++ (((List.range' 389 2 ++ (List.range' 391 1 ++ List.range' 392 2)) ++ (List.range' 394 1 ++ (List.range' 395 1 ++ List.range' 396 1))) ++ ((List.range' 397 1 ++ (List.range' 398 2 ++ List.range' 400 1)) ++ (List.range' 401 2 ++ (List.range' 403 6 ++ List.range' 409 3)))))

def packet4 : List Nat :=
  ((((List.range' 412 1 ++ (List.range' 413 6 ++ List.range' 419 6)) ++ (List.range' 425 4 ++ (List.range' 429 2 ++ List.range' 431 2))) ++ ((List.range' 433 3 ++ (List.range' 436 13 ++ List.range' 449 3)) ++ (List.range' 452 1 ++ (List.range' 453 1 ++ List.range' 454 1)))) ++ (((List.range' 455 3 ++ (List.range' 458 1 ++ List.range' 459 2)) ++ (List.range' 461 2 ++ (List.range' 463 1 ++ List.range' 464 1))) ++ ((List.range' 465 2 ++ (List.range' 467 11 ++ List.range' 478 5)) ++ (List.range' 483 2 ++ (List.range' 485 1 ++ List.range' 486 2)))))

def packet5 : List Nat :=
  ((((List.range' 488 1 ++ (List.range' 489 6 ++ List.range' 495 5)) ++ (List.range' 500 2 ++ (List.range' 502 3 ++ List.range' 505 7))) ++ ((List.range' 512 2 ++ (List.range' 514 1 ++ List.range' 515 2)) ++ (List.range' 517 5 ++ (List.range' 522 3 ++ List.range' 525 6)))) ++ (((List.range' 531 5 ++ (List.range' 536 4 ++ List.range' 540 9)) ++ (List.range' 549 3 ++ (List.range' 552 3 ++ List.range' 555 5))) ++ ((List.range' 560 1 ++ (List.range' 561 3 ++ List.range' 564 3)) ++ (List.range' 567 6 ++ (List.range' 573 6 ++ List.range' 579 1)))))

def packet6 : List Nat :=
  ((((List.range' 580 2 ++ (List.range' 582 4 ++ List.range' 586 1)) ++ (List.range' 587 2 ++ (List.range' 589 3 ++ List.range' 592 1))) ++ ((List.range' 593 4 ++ (List.range' 597 2 ++ List.range' 599 2)) ++ (List.range' 601 2 ++ (List.range' 603 3 ++ List.range' 606 6)))) ++ (((List.range' 612 5 ++ (List.range' 617 4 ++ List.range' 621 7)) ++ (List.range' 628 5 ++ (List.range' 633 4 ++ List.range' 637 8))) ++ ((List.range' 645 8 ++ (List.range' 653 4 ++ List.range' 657 2)) ++ (List.range' 659 1 ++ (List.range' 660 3 ++ List.range' 663 1)))))

def packet7 : List Nat :=
  ((((List.range' 664 1 ++ List.range' 665 2) ++ (List.range' 667 1 ++ (List.range' 668 3 ++ List.range' 671 1))) ++ ((List.range' 672 12 ++ (List.range' 684 2 ++ List.range' 686 1)) ++ (List.range' 687 2 ++ (List.range' 689 7 ++ List.range' 696 3)))) ++ (((List.range' 699 1 ++ List.range' 700 4) ++ (List.range' 704 2 ++ (List.range' 706 2 ++ List.range' 708 1))) ++ ((List.range' 709 2 ++ (List.range' 711 1 ++ List.range' 712 2)) ++ (List.range' 714 1 ++ (List.range' 715 1 ++ List.range' 716 1)))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 717 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumColumns740
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch740

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62311,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,5,3,4]⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62312,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨62201,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨62106,![0,1,2,5,3,4]⟩,⟨62094,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumPilot740
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns740

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,4,5]⟩,⟨60512,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,5,4]⟩,⟨62099,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62101,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 5,[⟨0,4907,5,true,true,62093⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 4,[⟨1,4910,6,false,false,60513⟩]⟩,
   ⟨.column 5,[⟨2,4915,5,false,false,60504⟩,⟨3,4916,6,true,true,60516⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 3) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨60539,![0,1,2,3,5,4]⟩,⟨60543,![0,1,2,3,5,4]⟩,⟨60545,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨60540,![0,1,2,3,5,4]⟩,⟨60544,![0,1,2,3,5,4]⟩,⟨60546,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 3,[⟨4,4919,3,true,true,60504⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 4 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,4,5]⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,5,4]⟩,⟨62146,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 5,[⟨5,4920,5,true,true,62143⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 5 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def groups63 : List Group :=
  [⟨.face 17,[⟨215,5478,5,true,true,118230⟩]⟩,
   ⟨.face 24,[⟨216,5482,5,true,true,118302⟩]⟩,
   ⟨.face 25,[⟨217,5486,5,true,true,118310⟩]⟩,
   ⟨.face 26,[⟨218,5493,6,false,false,60598⟩]⟩,
   ⟨.face 27,[⟨219,5500,6,false,false,60598⟩]⟩,
   ⟨.face 29,[⟨220,5505,6,false,false,60598⟩]⟩,
   ⟨.face 48,[⟨221,5509,5,true,true,118542⟩]⟩,
   ⟨.face 49,[⟨222,5513,5,true,true,118550⟩]⟩,
   ⟨.face 56,[⟨223,5520,2,true,false,118617⟩,⟨224,5521,5,true,true,118622⟩]⟩,
   ⟨.face 57,[⟨225,5525,5,true,true,118630⟩]⟩]

theorem match63 : passed cols frame3 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 215 11) :=
  (batch columns_checked frame3_checked match63).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩,⟨62090,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 1,[⟨54,5065,5,false,false,12⟩]⟩,
   ⟨.face 5,[⟨55,5068,5,false,false,36⟩]⟩,
   ⟨.face 8,[⟨56,5069,5,false,false,54⟩]⟩,
   ⟨.face 9,[⟨57,5070,5,false,false,60⟩]⟩,
   ⟨.face 13,[⟨58,5073,5,false,false,84⟩]⟩,
   ⟨.face 16,[⟨59,5076,5,false,false,102⟩]⟩,
   ⟨.face 17,[⟨60,5079,5,false,false,108⟩]⟩,
   ⟨.face 24,[⟨61,5083,5,false,false,150⟩]⟩,
   ⟨.face 25,[⟨62,5089,5,false,false,156⟩,⟨63,5090,6,true,true,60501⟩]⟩,
   ⟨.face 27,[⟨64,5095,6,true,true,60501⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 54 11) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover3, ``cover63, ``cover47] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumStress740
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns740

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame61 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 1,[⟨157,5375,2,true,true,9⟩,⟨158,5376,6,false,false,60592⟩]⟩,
   ⟨.face 2,[⟨159,5377,2,true,true,15⟩,⟨160,5378,6,false,false,60592⟩]⟩,
   ⟨.face 3,[⟨161,5379,2,true,true,21⟩,⟨162,5380,6,false,false,60592⟩]⟩,
   ⟨.face 8,[⟨163,5381,2,true,true,51⟩,⟨164,5382,6,false,false,60592⟩]⟩,
   ⟨.face 9,[⟨165,5383,2,true,true,57⟩,⟨166,5384,6,false,false,60592⟩]⟩,
   ⟨.face 10,[⟨167,5385,2,true,true,63⟩,⟨168,5386,6,false,false,60592⟩]⟩,
   ⟨.face 11,[⟨169,5387,2,true,true,69⟩,⟨170,5388,6,false,false,60592⟩]⟩,
   ⟨.face 16,[⟨171,5391,6,false,false,60592⟩]⟩,
   ⟨.face 17,[⟨172,5396,2,true,true,105⟩,⟨173,5397,6,false,false,60592⟩]⟩,
   ⟨.face 18,[⟨174,5400,6,false,false,60592⟩]⟩,
   ⟨.face 19,[⟨175,5403,6,false,false,60592⟩]⟩,
   ⟨.face 23,[⟨176,5406,2,true,true,117⟩]⟩,
   ⟨.face 24,[⟨177,5409,6,false,false,60592⟩]⟩,
   ⟨.face 25,[⟨178,5414,2,true,true,153⟩,⟨179,5415,6,false,false,60592⟩]⟩,
   ⟨.face 32,[⟨180,5416,2,false,true,579⟩,⟨181,5417,2,true,true,195⟩,⟨182,5418,6,false,false,60592⟩]⟩,
   ⟨.face 33,[⟨183,5419,2,true,true,201⟩,⟨184,5420,6,false,false,60592⟩]⟩,
   ⟨.face 34,[⟨185,5421,2,true,true,207⟩,⟨186,5422,6,false,false,60592⟩]⟩,
   ⟨.face 35,[⟨187,5423,2,true,true,213⟩,⟨188,5424,6,false,false,60592⟩]⟩,
   ⟨.face 40,[⟨189,5425,2,true,true,243⟩,⟨190,5426,6,false,false,60592⟩]⟩,
   ⟨.face 41,[⟨191,5427,2,true,true,249⟩,⟨192,5428,6,false,false,60592⟩]⟩,
   ⟨.face 42,[⟨193,5429,2,true,true,255⟩,⟨194,5430,6,false,false,60592⟩]⟩,
   ⟨.face 43,[⟨195,5431,2,true,true,261⟩,⟨196,5432,6,false,false,60592⟩]⟩,
   ⟨.face 48,[⟨197,5435,6,false,false,60592⟩]⟩,
   ⟨.face 49,[⟨198,5440,2,true,true,297⟩,⟨199,5441,6,false,false,60592⟩]⟩,
   ⟨.face 51,[⟨200,5446,2,true,true,309⟩,⟨201,5447,6,false,false,60592⟩]⟩,
   ⟨.face 53,[⟨202,5450,2,true,true,297⟩]⟩,
   ⟨.face 56,[⟨203,5453,6,false,false,60592⟩]⟩,
   ⟨.face 57,[⟨204,5456,6,false,false,60592⟩]⟩,
   ⟨.face 59,[⟨205,5459,2,true,true,357⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 157 49) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61817,![1,2,3,4,5,0]⟩,⟨62552,![1,2,3,4,5,0]⟩,⟨62567,![1,2,3,4,5,0]⟩,⟨62570,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,3,4,5]⟩]
        else ![⟨62310,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61818,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 60,[⟨716,6874,6,true,true,62085⟩]⟩]

theorem match189 : passed cols frame179 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 716 1) :=
  (batch columns_checked frame179_checked match189).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover61, ``cover189] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumPacked740_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns740

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60591,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60593,![0,1,2,3,5,4]⟩,⟨60595,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60597,![0,1,2,3,5,4]⟩,⟨60599,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60594,![0,1,2,3,5,4]⟩,⟨60596,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60598,![0,1,2,3,5,4]⟩,⟨60600,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 4,[⟨6,4925,6,true,true,60598⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 6 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62150,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60606,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62143,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,3,4,5]⟩,⟨60605,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 3,[⟨7,4927,4,true,false,63649⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def groups65 : List Group :=
  [⟨.face 0,[⟨234,5544,6,true,true,60605⟩]⟩,
   ⟨.face 2,[⟨235,5547,6,true,true,60605⟩]⟩,
   ⟨.face 17,[⟨236,5548,2,false,false,105⟩,⟨237,5549,6,true,true,60605⟩]⟩,
   ⟨.face 18,[⟨238,5550,2,false,false,111⟩,⟨239,5551,6,false,false,60606⟩,⟨240,5552,6,true,true,60605⟩]⟩,
   ⟨.face 19,[⟨241,5553,2,false,false,117⟩,⟨242,5554,6,true,true,60605⟩]⟩,
   ⟨.face 25,[⟨243,5557,6,true,true,60605⟩]⟩,
   ⟨.face 26,[⟨244,5560,2,false,false,159⟩]⟩,
   ⟨.face 28,[⟨245,5563,6,true,true,60605⟩]⟩,
   ⟨.face 29,[⟨246,5566,6,true,true,60605⟩]⟩,
   ⟨.face 48,[⟨247,5569,2,false,false,291⟩]⟩,
   ⟨.face 49,[⟨248,5572,2,false,false,297⟩,⟨249,5573,6,false,false,60606⟩]⟩,
   ⟨.face 51,[⟨250,5578,2,false,false,309⟩,⟨251,5579,6,true,true,60605⟩]⟩,
   ⟨.face 52,[⟨252,5582,2,false,false,291⟩]⟩,
   ⟨.face 53,[⟨253,5585,2,false,false,297⟩]⟩,
   ⟨.face 54,[⟨254,5589,5,true,false,119905⟩,⟨255,5590,6,true,true,60605⟩]⟩,
   ⟨.face 58,[⟨256,5595,2,false,false,351⟩]⟩,
   ⟨.face 59,[⟨257,5600,2,false,false,357⟩]⟩]

theorem match65 : passed cols frame5 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 234 24) :=
  (batch columns_checked frame5_checked match65).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60608,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60607,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 4,[⟨8,4929,2,true,false,63657⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,3,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60598,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60614,![0,1,2,4,5,3]⟩,⟨60620,![0,1,2,4,5,3]⟩,⟨60624,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60627,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60597,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60613,![0,1,2,4,5,3]⟩,⟨60619,![0,1,2,4,5,3]⟩,⟨60623,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60628,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 4,[⟨9,4933,2,false,true,63887⟩]⟩,
   ⟨.column 5,[⟨10,4936,5,false,false,60605⟩,⟨11,4937,6,false,false,60627⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 9 3) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60662,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62114,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 4,[⟨12,4940,5,true,false,62091⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 12 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def groups69 : List Group :=
  [⟨.face 13,[⟨278,5655,6,true,true,60661⟩]⟩,
   ⟨.face 14,[⟨279,5658,6,true,true,60661⟩]⟩,
   ⟨.face 15,[⟨280,5661,6,true,true,60661⟩]⟩,
   ⟨.face 52,[⟨281,5664,6,true,true,60661⟩]⟩,
   ⟨.face 56,[⟨282,5669,5,false,false,150⟩]⟩]

theorem match69 : passed cols frame8 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 278 5) :=
  (batch columns_checked frame8_checked match69).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60543,![0,1,3,4,5,2]⟩,⟨60605,![0,1,3,4,5,2]⟩,⟨60637,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60678,![0,1,2,4,5,3]⟩,⟨60686,![0,1,2,4,5,3]⟩,⟨60694,![0,1,2,4,5,3]⟩,⟨60698,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60701,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60544,![0,1,3,4,5,2]⟩,⟨60606,![0,1,3,4,5,2]⟩,⟨60638,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60677,![0,1,2,4,5,3]⟩,⟨60685,![0,1,2,4,5,3]⟩,⟨60693,![0,1,2,4,5,3]⟩,⟨60697,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60702,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 3,[⟨13,4943,6,false,false,60698⟩]⟩,
   ⟨.column 4,[⟨14,4948,4,false,false,60638⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 13 2) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,3,4,5,2]⟩,⟨60619,![0,1,3,4,5,2]⟩,⟨60663,![0,1,3,4,5,2]⟩,⟨60693,![0,1,3,4,5,2]⟩,⟨60713,![0,1,3,4,5,2]⟩,⟨60729,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60742,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60745,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60582,![0,1,3,4,5,2]⟩,⟨60620,![0,1,3,4,5,2]⟩,⟨60664,![0,1,3,4,5,2]⟩,⟨60694,![0,1,3,4,5,2]⟩,⟨60714,![0,1,3,4,5,2]⟩,⟨60730,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60741,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60746,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 3,[⟨15,4951,3,false,false,60620⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 15 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60749,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60751,![0,1,2,3,5,4]⟩,⟨60753,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60755,![0,1,2,3,5,4]⟩,⟨60757,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60750,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60752,![0,1,2,3,5,4]⟩,⟨60754,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60756,![0,1,2,3,5,4]⟩,⟨60758,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 4,[⟨16,4954,6,false,false,60755⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 16 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60514,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60756,![0,1,2,4,5,3]⟩,⟨60766,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60776,![0,1,2,4,5,3]⟩,⟨60784,![0,1,2,4,5,3]⟩,⟨60788,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60791,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60513,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60755,![0,1,2,4,5,3]⟩,⟨60765,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60775,![0,1,2,4,5,3]⟩,⟨60783,![0,1,2,4,5,3]⟩,⟨60787,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60792,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 3,[⟨17,4957,6,false,false,60788⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 17 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60758,![0,1,2,4,5,3]⟩,⟨60768,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60778,![0,1,2,4,5,3]⟩,⟨60786,![0,1,2,4,5,3]⟩,⟨60790,![0,1,2,4,5,3]⟩,⟨60792,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60757,![0,1,2,4,5,3]⟩,⟨60767,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60777,![0,1,2,4,5,3]⟩,⟨60785,![0,1,2,4,5,3]⟩,⟨60789,![0,1,2,4,5,3]⟩,⟨60791,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 3,[⟨18,4960,6,true,true,60789⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 18 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60532,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60757,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60802,![0,1,2,4,5,3]⟩,⟨60810,![0,1,2,4,5,3]⟩,⟨60818,![0,1,2,4,5,3]⟩,⟨60824,![0,1,2,4,5,3]⟩,⟨60828,![0,1,2,4,5,3]⟩,⟨60830,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60531,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60758,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60801,![0,1,2,4,5,3]⟩,⟨60809,![0,1,2,4,5,3]⟩,⟨60817,![0,1,2,4,5,3]⟩,⟨60823,![0,1,2,4,5,3]⟩,⟨60827,![0,1,2,4,5,3]⟩,⟨60829,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 3,[⟨19,4961,3,true,true,60757⟩]⟩,
   ⟨.column 4,[⟨20,4966,6,true,true,60829⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 19 2) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60574,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60777,![0,1,3,4,5,2]⟩,⟨60817,![0,1,3,4,5,2]⟩,⟨60849,![0,1,3,4,5,2]⟩,⟨60871,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60896,![0,1,2,4,5,3]⟩,⟨60900,![0,1,2,4,5,3]⟩,⟨60902,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60573,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60778,![0,1,3,4,5,2]⟩,⟨60818,![0,1,3,4,5,2]⟩,⟨60850,![0,1,3,4,5,2]⟩,⟨60872,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60895,![0,1,2,4,5,3]⟩,⟨60899,![0,1,2,4,5,3]⟩,⟨60901,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 3,[⟨21,4969,6,true,true,60899⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 21 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,9,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60586,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60787,![0,1,3,4,5,2]⟩,⟨60825,![0,1,3,4,5,2]⟩,⟨60857,![0,1,3,4,5,2]⟩,⟨60881,![0,1,3,4,5,2]⟩,⟨60897,![0,1,3,4,5,2]⟩,⟨60905,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60911,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60585,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60788,![0,1,3,4,5,2]⟩,⟨60826,![0,1,3,4,5,2]⟩,⟨60858,![0,1,3,4,5,2]⟩,⟨60882,![0,1,3,4,5,2]⟩,⟨60898,![0,1,3,4,5,2]⟩,⟨60906,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60912,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 1,[⟨22,4974,1,false,false,60585⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 22 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,2,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60588,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60789,![0,1,3,4,5,2]⟩,⟨60827,![0,1,3,4,5,2]⟩,⟨60859,![0,1,3,4,5,2]⟩,⟨60883,![0,1,3,4,5,2]⟩,⟨60899,![0,1,3,4,5,2]⟩,⟨60907,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60912,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60587,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60790,![0,1,3,4,5,2]⟩,⟨60828,![0,1,3,4,5,2]⟩,⟨60860,![0,1,3,4,5,2]⟩,⟨60884,![0,1,3,4,5,2]⟩,⟨60900,![0,1,3,4,5,2]⟩,⟨60908,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60911,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 4,[⟨23,4979,4,false,false,60828⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 23 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,2,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60590,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60791,![0,1,3,4,5,2]⟩,⟨60829,![0,1,3,4,5,2]⟩,⟨60861,![0,1,3,4,5,2]⟩,⟨60885,![0,1,3,4,5,2]⟩,⟨60901,![0,1,3,4,5,2]⟩,⟨60909,![0,1,3,4,5,2]⟩,⟨60911,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60589,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60792,![0,1,3,4,5,2]⟩,⟨60830,![0,1,3,4,5,2]⟩,⟨60862,![0,1,3,4,5,2]⟩,⟨60886,![0,1,3,4,5,2]⟩,⟨60902,![0,1,3,4,5,2]⟩,⟨60910,![0,1,3,4,5,2]⟩,⟨60912,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 3,[⟨24,4982,3,true,true,60791⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 24 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 4,[⟨25,4983,2,false,true,62143⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def groups96 : List Group :=
  [⟨.face 59,[⟨412,6011,2,true,true,357⟩]⟩]

theorem match96 : passed cols frame19 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 412 1) :=
  (batch columns_checked frame19_checked match96).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,4,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60666,![0,2,3,4,5,1]⟩,⟨60824,![0,2,3,4,5,1]⟩,⟨60930,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60993,![0,1,3,4,5,2]⟩,⟨61009,![0,1,3,4,5,2]⟩,⟨61017,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61028,![0,1,2,4,5,3]⟩,⟨61030,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60665,![0,2,3,4,5,1]⟩,⟨60823,![0,2,3,4,5,1]⟩,⟨60929,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60994,![0,1,3,4,5,2]⟩,⟨61010,![0,1,3,4,5,2]⟩,⟨61018,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61027,![0,1,2,4,5,3]⟩,⟨61029,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 3,[⟨26,4984,3,false,false,60929⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,5,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60686,![0,2,3,4,5,1]⟩,⟨60848,![0,2,3,4,5,1]⟩,⟨60938,![0,2,3,4,5,1]⟩,⟨60986,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61037,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61058,![0,1,2,4,5,3]⟩,⟨61062,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61065,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60685,![0,2,3,4,5,1]⟩,⟨60847,![0,2,3,4,5,1]⟩,⟨60937,![0,2,3,4,5,1]⟩,⟨60985,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61038,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61057,![0,1,2,4,5,3]⟩,⟨61061,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61066,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 3,[⟨27,4987,6,true,true,61061⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 27 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,7,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60740,![0,2,3,4,5,1]⟩,⟨60902,![0,2,3,4,5,1]⟩,⟨60964,![0,2,3,4,5,1]⟩,⟨61024,![0,2,3,4,5,1]⟩,⟨61066,![0,2,3,4,5,1]⟩,⟨61086,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61099,![0,1,3,4,5,2]⟩,⟨61101,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60739,![0,2,3,4,5,1]⟩,⟨60901,![0,2,3,4,5,1]⟩,⟨60963,![0,2,3,4,5,1]⟩,⟨61023,![0,2,3,4,5,1]⟩,⟨61065,![0,2,3,4,5,1]⟩,⟨61085,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61100,![0,1,3,4,5,2]⟩,⟨61102,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 3,[⟨28,4990,6,true,true,61102⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 28 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,8,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60746,![0,2,3,4,5,1]⟩,⟨60910,![0,2,3,4,5,1]⟩,⟨60970,![0,2,3,4,5,1]⟩,⟨61030,![0,2,3,4,5,1]⟩,⟨61072,![0,2,3,4,5,1]⟩,⟨61092,![0,2,3,4,5,1]⟩,⟨61100,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61103,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60745,![0,2,3,4,5,1]⟩,⟨60909,![0,2,3,4,5,1]⟩,⟨60969,![0,2,3,4,5,1]⟩,⟨61029,![0,2,3,4,5,1]⟩,⟨61071,![0,2,3,4,5,1]⟩,⟨61091,![0,2,3,4,5,1]⟩,⟨61099,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61104,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 3,[⟨29,4993,3,true,true,60970⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 29 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62323,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨62325,![0,1,2,3,4,5]⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 3,[⟨30,4994,4,false,true,62093⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 30 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def groups117 : List Group :=
  [⟨.face 0,[⟨483,6199,4,true,true,5⟩]⟩,
   ⟨.face 53,[⟨484,6204,4,true,true,227⟩]⟩]

theorem match117 : passed cols frame24 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 483 2) :=
  (batch columns_checked frame24_checked match117).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,2,3,5,12],
   fun i b => (if b then ![⟨60503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61119,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61121,![0,1,2,3,5,4]⟩,⟨61123,![0,1,2,3,5,4]⟩,⟨61125,![0,1,2,3,5,4]⟩,⟨61127,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61122,![0,1,2,3,5,4]⟩,⟨61124,![0,1,2,3,5,4]⟩,⟨61126,![0,1,2,3,5,4]⟩,⟨61128,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 3,[⟨31,4999,6,true,true,61124⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 31 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61140,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62334,![0,1,2,3,5,4]⟩,⟨62336,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61139,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 3,[⟨32,5000,4,true,false,62093⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 32 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def groups122 : List Group :=
  [⟨.face 32,[⟨495,6235,4,false,false,197⟩,⟨496,6236,6,true,true,61139⟩]⟩,
   ⟨.face 35,[⟨497,6239,4,false,false,215⟩]⟩,
   ⟨.face 41,[⟨498,6242,6,true,true,61139⟩]⟩,
   ⟨.face 53,[⟨499,6245,6,true,true,61139⟩]⟩]

theorem match122 : passed cols frame26 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 495 5) :=
  (batch columns_checked frame26_checked match122).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,4,5,12],
   fun i b => (if b then ![⟨60517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,2,3,5,4]⟩,⟨61167,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61171,![0,1,2,3,5,4]⟩,⟨61173,![0,1,2,3,5,4]⟩,⟨61175,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60518,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,3,5,4]⟩,⟨61168,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61172,![0,1,2,3,5,4]⟩,⟨61174,![0,1,2,3,5,4]⟩,⟨61176,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨33,5003,0,true,true,60517⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 33 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,2,4,11,12],
   fun i b => (if b then ![⟨60531,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61117,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61176,![0,1,2,4,5,3]⟩,⟨61188,![0,1,2,4,5,3]⟩,⟨61198,![0,1,2,4,5,3]⟩,⟨61206,![0,1,2,4,5,3]⟩,⟨61212,![0,1,2,4,5,3]⟩,⟨61214,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60532,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61118,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61175,![0,1,2,4,5,3]⟩,⟨61187,![0,1,2,4,5,3]⟩,⟨61197,![0,1,2,4,5,3]⟩,⟨61205,![0,1,2,4,5,3]⟩,⟨61211,![0,1,2,4,5,3]⟩,⟨61213,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨34,5006,0,true,true,60531⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 34 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,2,5,6,12],
   fun i b => (if b then ![⟨60533,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,3,4,5,2]⟩,⟨61165,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61215,![0,1,2,3,5,4]⟩,⟨61217,![0,1,2,3,5,4]⟩,⟨61219,![0,1,2,3,5,4]⟩,⟨61223,![0,1,2,3,5,4]⟩,⟨61225,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60534,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,3,4,5,2]⟩,⟨61166,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61216,![0,1,2,3,5,4]⟩,⟨61218,![0,1,2,3,5,4]⟩,⟨61220,![0,1,2,3,5,4]⟩,⟨61224,![0,1,2,3,5,4]⟩,⟨61226,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 3,[⟨35,5011,3,false,false,61120⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 35 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,2,5,9,12],
   fun i b => (if b then ![⟨60539,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61123,![0,1,3,4,5,2]⟩,⟨61171,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61220,![0,1,2,4,5,3]⟩,⟨61230,![0,1,2,4,5,3]⟩,⟨61238,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61245,![0,1,2,3,5,4]⟩,⟨61247,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60540,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,3,4,5,2]⟩,⟨61172,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61219,![0,1,2,4,5,3]⟩,⟨61229,![0,1,2,4,5,3]⟩,⟨61237,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61246,![0,1,2,3,5,4]⟩,⟨61248,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨36,5014,0,true,true,60539⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 36 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,2,9,10,12],
   fun i b => (if b then ![⟨60585,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,3,4,5,2]⟩,⟨61209,![0,1,3,4,5,2]⟩,⟨61245,![0,1,3,4,5,2]⟩,⟨61277,![0,1,3,4,5,2]⟩,⟨61297,![0,1,3,4,5,2]⟩,⟨61305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61311,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60586,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61160,![0,1,3,4,5,2]⟩,⟨61210,![0,1,3,4,5,2]⟩,⟨61246,![0,1,3,4,5,2]⟩,⟨61278,![0,1,3,4,5,2]⟩,⟨61298,![0,1,3,4,5,2]⟩,⟨61306,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61312,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 0,[⟨37,5017,0,true,true,60585⟩,⟨38,5018,6,true,true,61278⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 37 2) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,2,9,11,12],
   fun i b => (if b then ![⟨60587,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61161,![0,1,3,4,5,2]⟩,⟨61211,![0,1,3,4,5,2]⟩,⟨61247,![0,1,3,4,5,2]⟩,⟨61279,![0,1,3,4,5,2]⟩,⟨61299,![0,1,3,4,5,2]⟩,⟨61307,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60588,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61162,![0,1,3,4,5,2]⟩,⟨61212,![0,1,3,4,5,2]⟩,⟨61248,![0,1,3,4,5,2]⟩,⟨61280,![0,1,3,4,5,2]⟩,⟨61300,![0,1,3,4,5,2]⟩,⟨61308,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61311,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 0,[⟨39,5021,0,false,false,60588⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 39 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,3,4,5,12],
   fun i b => (if b then ![⟨60591,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61106,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61313,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61315,![0,1,2,3,5,4]⟩,⟨61317,![0,1,2,3,5,4]⟩,⟨61319,![0,1,2,3,5,4]⟩,⟨61321,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60592,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61105,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61314,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61316,![0,1,2,3,5,4]⟩,⟨61318,![0,1,2,3,5,4]⟩,⟨61320,![0,1,2,3,5,4]⟩,⟨61322,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 4,[⟨40,5024,6,true,true,61320⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 40 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![1,3,5,10,12],
   fun i b => (if b then ![⟨60605,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61126,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61319,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61356,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61362,![0,1,2,4,5,3]⟩,⟨61366,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61369,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60606,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61125,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61320,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61355,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61361,![0,1,2,4,5,3]⟩,⟨61365,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61370,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 3,[⟨41,5029,6,false,false,61366⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 41 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62336,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61384,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62412,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61383,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 3,[⟨42,5030,4,true,false,62093⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 42 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def groups141 : List Group :=
  [⟨.face 21,[⟨567,6450,6,true,true,61383⟩]⟩,
   ⟨.face 36,[⟨568,6451,4,false,false,221⟩,⟨569,6452,6,true,true,61383⟩]⟩,
   ⟨.face 39,[⟨570,6455,4,false,false,239⟩]⟩,
   ⟨.face 44,[⟨571,6458,6,true,true,61383⟩]⟩,
   ⟨.face 61,[⟨572,6461,6,true,true,61383⟩]⟩]

theorem match141 : passed cols frame35 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 567 6) :=
  (batch columns_checked frame35_checked match141).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,4,6,8,10],
   fun i b => (if b then ![⟨62170,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61460,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62357,![0,2,3,4,5,1]⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62425,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62439,![0,1,2,3,4,5]⟩,⟨61459,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 5,[⟨43,5035,5,false,false,62425⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 43 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def groups151 : List Group :=
  [⟨.face 21,[⟨597,6543,6,true,true,61459⟩]⟩,
   ⟨.face 57,[⟨598,6549,5,false,false,346320⟩]⟩]

theorem match151 : passed cols frame36 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 597 2) :=
  (batch columns_checked frame36_checked match151).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61466,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61465,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 4,[⟨44,5036,2,true,false,62143⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 44 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![1,5,8,9,12],
   fun i b => (if b then ![⟨60689,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61238,![0,2,3,4,5,1]⟩,⟨61360,![0,2,3,4,5,1]⟩,⟨61432,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61503,![0,1,3,4,5,2]⟩,⟨61517,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61531,![0,1,2,3,5,4]⟩,⟨61533,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60690,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61237,![0,2,3,4,5,1]⟩,⟨61359,![0,2,3,4,5,1]⟩,⟨61431,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61504,![0,1,3,4,5,2]⟩,⟨61518,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61532,![0,1,2,3,5,4]⟩,⟨61534,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 0,[⟨45,5039,0,false,false,60690⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 45 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover65, ``cover6, ``cover7, ``cover8, ``cover69, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover96, ``cover20, ``cover21, ``cover22, ``cover23, ``cover24, ``cover117, ``cover25, ``cover26, ``cover122, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover141, ``cover36, ``cover151, ``cover37, ``cover38] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame39 : Frame :=
  ⟨![1,5,9,10,12],
   fun i b => (if b then ![⟨60697,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61246,![0,2,3,4,5,1]⟩,⟨61366,![0,2,3,4,5,1]⟩,⟨61440,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61511,![0,1,3,4,5,2]⟩,⟨61523,![0,1,3,4,5,2]⟩,⟨61531,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61537,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60698,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61245,![0,2,3,4,5,1]⟩,⟨61365,![0,2,3,4,5,1]⟩,⟨61439,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61512,![0,1,3,4,5,2]⟩,⟨61524,![0,1,3,4,5,2]⟩,⟨61532,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61538,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 0,[⟨46,5042,0,false,false,60698⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 46 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![1,8,9,10,12],
   fun i b => (if b then ![⟨60741,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61306,![0,2,3,4,5,1]⟩,⟨61404,![0,2,3,4,5,1]⟩,⟨61488,![0,2,3,4,5,1]⟩,⟨61532,![0,2,3,4,5,1]⟩,⟨61558,![0,2,3,4,5,1]⟩,⟨61568,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61575,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60742,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61305,![0,2,3,4,5,1]⟩,⟨61403,![0,2,3,4,5,1]⟩,⟨61487,![0,2,3,4,5,1]⟩,⟨61531,![0,2,3,4,5,1]⟩,⟨61557,![0,2,3,4,5,1]⟩,⟨61567,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61576,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 0,[⟨47,5045,0,true,true,60741⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 47 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![1,8,9,11,12],
   fun i b => (if b then ![⟨60743,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61308,![0,2,3,4,5,1]⟩,⟨61406,![0,2,3,4,5,1]⟩,⟨61490,![0,2,3,4,5,1]⟩,⟨61534,![0,2,3,4,5,1]⟩,⟨61560,![0,2,3,4,5,1]⟩,⟨61570,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61576,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60744,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61307,![0,2,3,4,5,1]⟩,⟨61405,![0,2,3,4,5,1]⟩,⟨61489,![0,2,3,4,5,1]⟩,⟨61533,![0,2,3,4,5,1]⟩,⟨61559,![0,2,3,4,5,1]⟩,⟨61569,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61575,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 0,[⟨48,5048,0,false,false,60744⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 48 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![1,9,10,11,12],
   fun i b => (if b then ![⟨60747,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61312,![0,2,3,4,5,1]⟩,⟨61410,![0,2,3,4,5,1]⟩,⟨61494,![0,2,3,4,5,1]⟩,⟨61538,![0,2,3,4,5,1]⟩,⟨61564,![0,2,3,4,5,1]⟩,⟨61574,![0,2,3,4,5,1]⟩,⟨61576,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60748,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61311,![0,2,3,4,5,1]⟩,⟨61409,![0,2,3,4,5,1]⟩,⟨61493,![0,2,3,4,5,1]⟩,⟨61537,![0,2,3,4,5,1]⟩,⟨61563,![0,2,3,4,5,1]⟩,⟨61573,![0,2,3,4,5,1]⟩,⟨61575,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 0,[⟨49,5051,0,false,false,60748⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 49 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,3,6,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61129,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61585,![0,1,3,4,5,2]⟩,⟨61611,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61641,![0,1,2,3,5,4]⟩,⟨61643,![0,1,2,3,5,4]⟩,⟨61645,![0,1,2,3,5,4]⟩,⟨61647,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61130,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61586,![0,1,3,4,5,2]⟩,⟨61612,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61642,![0,1,2,3,5,4]⟩,⟨61644,![0,1,2,3,5,4]⟩,⟨61646,![0,1,2,3,5,4]⟩,⟨61648,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 5,[⟨50,5056,5,false,false,61612⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 50 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62530,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 4,[⟨51,5057,2,false,true,62143⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 51 1) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def groups173 : List Group :=
  [⟨.face 0,[⟨672,6770,2,true,true,3⟩,⟨673,6771,6,false,false,61870⟩]⟩,
   ⟨.face 2,[⟨674,6772,6,false,false,61870⟩]⟩,
   ⟨.face 8,[⟨675,6773,6,false,false,61870⟩]⟩,
   ⟨.face 9,[⟨676,6774,6,false,false,61870⟩]⟩,
   ⟨.face 10,[⟨677,6775,6,false,false,61870⟩]⟩,
   ⟨.face 11,[⟨678,6776,6,false,false,61870⟩]⟩,
   ⟨.face 24,[⟨679,6779,2,true,true,147⟩]⟩,
   ⟨.face 34,[⟨680,6780,6,false,false,61870⟩]⟩,
   ⟨.face 42,[⟨681,6781,6,false,false,61870⟩]⟩,
   ⟨.face 43,[⟨682,6782,6,false,false,61870⟩]⟩,
   ⟨.face 50,[⟨683,6785,6,false,false,61870⟩]⟩]

theorem match173 : passed cols frame44 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 672 12) :=
  (batch columns_checked frame44_checked match173).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62530,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61948,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62414,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62540,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62551,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61947,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 3,[⟨52,5059,4,false,true,87187⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 52 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def groups180 : List Group :=
  [⟨.face 50,[⟨700,6819,2,true,true,303⟩]⟩,
   ⟨.face 53,[⟨701,6822,6,false,false,61948⟩]⟩,
   ⟨.face 58,[⟨702,6824,3,true,false,481161⟩]⟩,
   ⟨.face 59,[⟨703,6826,3,true,false,481165⟩]⟩]

theorem match180 : passed cols frame45 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 700 4) :=
  (batch columns_checked frame45_checked match180).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![3,7,10,11,12],
   fun i b => (if b then ![⟨60963,![1,2,3,4,5,0]⟩,⟨61401,![1,2,3,4,5,0]⟩,⟨61677,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61888,![0,2,3,4,5,1]⟩,⟨61928,![0,2,3,4,5,1]⟩,⟨61948,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61961,![0,1,3,4,5,2]⟩,⟨61963,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60964,![1,2,3,4,5,0]⟩,⟨61402,![1,2,3,4,5,0]⟩,⟨61678,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61887,![0,2,3,4,5,1]⟩,⟨61927,![0,2,3,4,5,1]⟩,⟨61947,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61962,![0,1,3,4,5,2]⟩,⟨61964,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 4,[⟨53,5064,4,false,false,61887⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 53 1) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨62094,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 1,[⟨65,5096,4,true,true,11⟩,⟨66,5097,6,false,false,60504⟩]⟩,
   ⟨.face 2,[⟨67,5098,4,true,true,17⟩,⟨68,5099,6,false,false,60504⟩]⟩,
   ⟨.face 3,[⟨69,5100,4,false,true,407⟩,⟨70,5101,4,true,true,23⟩,⟨71,5102,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨72,5107,4,true,true,29⟩,⟨73,5108,6,false,false,60504⟩]⟩,
   ⟨.face 6,[⟨74,5111,6,false,false,60504⟩]⟩,
   ⟨.face 7,[⟨75,5114,6,false,false,60504⟩]⟩,
   ⟨.face 8,[⟨76,5117,6,false,false,60504⟩]⟩,
   ⟨.face 9,[⟨77,5122,3,false,false,92988⟩,⟨78,5123,6,false,false,60504⟩]⟩,
   ⟨.face 22,[⟨79,5126,4,true,true,41⟩]⟩,
   ⟨.face 23,[⟨80,5129,4,true,true,47⟩]⟩,
   ⟨.face 26,[⟨81,5132,4,true,true,65⟩]⟩,
   ⟨.face 30,[⟨82,5137,4,true,true,89⟩]⟩,
   ⟨.face 32,[⟨83,5140,6,false,false,60504⟩]⟩,
   ⟨.face 33,[⟨84,5143,6,false,false,60504⟩]⟩,
   ⟨.face 34,[⟨85,5148,4,true,true,209⟩,⟨86,5149,6,false,false,60504⟩]⟩,
   ⟨.face 49,[⟨87,5152,4,true,true,203⟩,⟨88,5153,6,true,true,60503⟩]⟩,
   ⟨.face 50,[⟨89,5158,4,true,true,209⟩,⟨90,5159,6,false,false,60504⟩]⟩,
   ⟨.face 51,[⟨91,5165,4,true,true,215⟩,⟨92,5166,6,false,false,60504⟩]⟩,
   ⟨.face 52,[⟨93,5171,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨94,5176,4,true,true,227⟩,⟨95,5177,6,true,true,60503⟩]⟩,
   ⟨.face 59,[⟨96,5182,4,true,true,263⟩]⟩,
   ⟨.face 63,[⟨97,5189,4,true,true,287⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 65 33) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨62101,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 17,[⟨98,5190,5,false,false,108⟩,⟨99,5191,6,true,true,60513⟩]⟩,
   ⟨.face 18,[⟨100,5194,6,true,true,60513⟩]⟩,
   ⟨.face 24,[⟨101,5197,6,true,true,60513⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 98 4) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,5,4]⟩,⟨62100,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 33,[⟨102,5198,4,true,true,203⟩,⟨103,5199,6,false,false,60516⟩,⟨104,5200,6,true,true,60515⟩]⟩,
   ⟨.face 34,[⟨105,5203,4,true,true,209⟩]⟩,
   ⟨.face 35,[⟨106,5206,4,true,true,215⟩]⟩,
   ⟨.face 36,[⟨107,5209,4,true,true,221⟩]⟩,
   ⟨.face 40,[⟨108,5211,3,false,false,96264⟩]⟩,
   ⟨.face 41,[⟨109,5215,3,false,false,96268⟩,⟨110,5216,6,false,false,60516⟩]⟩,
   ⟨.face 52,[⟨111,5219,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨112,5222,4,true,true,227⟩]⟩,
   ⟨.face 56,[⟨113,5226,6,false,false,60516⟩]⟩,
   ⟨.face 57,[⟨114,5228,3,false,false,96364⟩]⟩,
   ⟨.face 59,[⟨115,5233,4,true,true,263⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 102 14) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62105,![0,1,2,3,4,5]⟩,⟨62106,![0,1,2,3,4,5]⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 1,[⟨116,5236,3,true,false,394⟩]⟩,
   ⟨.face 4,[⟨117,5237,3,true,false,412⟩]⟩,
   ⟨.face 5,[⟨118,5240,3,true,false,418⟩]⟩,
   ⟨.face 20,[⟨119,5243,6,false,false,60518⟩]⟩,
   ⟨.face 56,[⟨120,5248,3,false,false,292⟩]⟩,
   ⟨.face 60,[⟨121,5253,3,false,false,316⟩,⟨122,5254,6,false,false,60518⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 116 7) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,5,4]⟩,⟨62114,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62117,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 24,[⟨123,5257,5,true,true,150⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 123 1) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,2,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨62109,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62118,![0,1,2,3,4,5]⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,5,4]⟩,⟨62115,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 20,[⟨124,5264,6,false,false,60530⟩]⟩,
   ⟨.face 48,[⟨125,5268,3,true,true,100298⟩]⟩,
   ⟨.face 56,[⟨126,5272,3,true,true,100410⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 124 3) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62110,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨62116,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62118,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 56,[⟨127,5275,3,false,false,292⟩]⟩,
   ⟨.face 57,[⟨128,5280,3,false,false,298⟩]⟩,
   ⟨.face 60,[⟨129,5285,3,false,false,316⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 127 3) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,2,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60534,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62119,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62121,![0,1,2,3,4,5]⟩,⟨62122,![0,1,2,3,4,5]⟩,⟨60533,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 3,[⟨130,5288,6,false,false,60534⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 130 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60540,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62127,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62130,![0,1,2,3,4,5]⟩,⟨60539,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 25,[⟨131,5291,6,true,true,60539⟩]⟩,
   ⟨.face 29,[⟨132,5296,6,false,false,60540⟩]⟩,
   ⟨.face 40,[⟨133,5299,4,true,false,629⟩]⟩,
   ⟨.face 56,[⟨134,5302,4,false,false,245⟩]⟩,
   ⟨.face 57,[⟨135,5307,4,false,false,251⟩]⟩,
   ⟨.face 60,[⟨136,5312,4,false,false,269⟩]⟩,
   ⟨.face 62,[⟨137,5319,4,false,false,281⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 131 7) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60542,![0,1,2,3,4,5]⟩,⟨60544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨62128,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60541,![0,1,2,3,4,5]⟩,⟨60543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 18,[⟨138,5322,6,false,false,60544⟩]⟩,
   ⟨.face 20,[⟨139,5325,6,false,false,60544⟩]⟩,
   ⟨.face 25,[⟨140,5328,3,true,true,106⟩]⟩,
   ⟨.face 28,[⟨141,5331,6,false,false,60544⟩]⟩,
   ⟨.face 30,[⟨142,5336,6,false,false,60544⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 138 5) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62101,![0,1,2,4,5,3]⟩,⟨62117,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 16,[⟨143,5339,5,false,false,102⟩]⟩,
   ⟨.face 25,[⟨144,5342,6,true,true,60585⟩]⟩,
   ⟨.face 26,[⟨145,5345,5,true,false,546⟩,⟨146,5346,6,true,true,60585⟩]⟩,
   ⟨.face 48,[⟨147,5349,5,false,false,102⟩]⟩,
   ⟨.face 49,[⟨148,5354,5,false,false,108⟩]⟩,
   ⟨.face 57,[⟨149,5357,5,false,false,156⟩,⟨150,5358,6,false,false,60586⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 143 8) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62138,![0,1,2,4,5,3]⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨62142,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 24,[⟨151,5361,6,false,false,60588⟩]⟩,
   ⟨.face 44,[⟨152,5364,4,false,true,653⟩,⟨153,5365,6,false,false,60588⟩]⟩,
   ⟨.face 57,[⟨154,5368,6,false,false,60588⟩]⟩,
   ⟨.face 60,[⟨155,5371,4,true,true,269⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 151 5) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,4,5,3]⟩,⟨60542,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60570,![0,1,2,4,5,3]⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60590,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60541,![0,1,2,4,5,3]⟩,⟨62139,![0,1,2,4,5,3]⟩,⟨60569,![0,1,2,4,5,3]⟩,⟨60579,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 32,[⟨156,5374,6,true,true,60589⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 156 1) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62144,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60596,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 5,[⟨206,5460,5,false,false,36⟩,⟨207,5461,6,true,true,60595⟩]⟩,
   ⟨.face 6,[⟨208,5464,6,true,true,60595⟩]⟩,
   ⟨.face 12,[⟨209,5465,5,false,false,78⟩,⟨210,5466,6,true,true,60595⟩]⟩,
   ⟨.face 13,[⟨211,5467,5,false,false,84⟩,⟨212,5468,6,true,true,60595⟩]⟩,
   ⟨.face 14,[⟨213,5471,6,true,true,60595⟩]⟩,
   ⟨.face 52,[⟨214,5474,6,true,true,60595⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 206 9) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62149,![0,1,2,3,4,5]⟩,⟨60602,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60601,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 5,[⟨226,5526,4,true,true,35⟩]⟩,
   ⟨.face 6,[⟨227,5527,4,true,true,41⟩,⟨228,5528,6,false,false,60602⟩]⟩,
   ⟨.face 7,[⟨229,5529,6,false,false,60602⟩]⟩,
   ⟨.face 13,[⟨230,5532,6,false,false,60602⟩]⟩,
   ⟨.face 18,[⟨231,5535,6,false,false,60602⟩]⟩,
   ⟨.face 52,[⟨232,5538,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨233,5541,4,true,true,227⟩]⟩]

theorem match64 : passed cols frame63 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 226 8) :=
  (batch columns_checked frame63_checked match64).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover39, ``cover40, ``cover41, ``cover42, ``cover43, ``cover44, ``cover173, ``cover45, ``cover180, ``cover46, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover62, ``cover64] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame64 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60507,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62146,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62157,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 5,[⟨258,5603,5,true,true,36⟩]⟩,
   ⟨.face 13,[⟨259,5608,6,false,false,60620⟩]⟩,
   ⟨.face 21,[⟨260,5609,5,true,true,132⟩,⟨261,5610,6,false,false,60620⟩]⟩,
   ⟨.face 22,[⟨262,5613,6,false,false,60620⟩]⟩,
   ⟨.face 23,[⟨263,5616,6,false,false,60620⟩]⟩,
   ⟨.face 28,[⟨264,5619,6,false,false,60620⟩]⟩,
   ⟨.face 29,[⟨265,5622,6,false,false,60620⟩]⟩,
   ⟨.face 37,[⟨266,5625,5,true,true,36⟩]⟩,
   ⟨.face 60,[⟨267,5628,6,false,false,60620⟩]⟩]

theorem match66 : passed cols frame64 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 258 10) :=
  (batch columns_checked frame64_checked match66).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60622,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60621,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 37,[⟨268,5629,6,true,true,60621⟩]⟩]

theorem match67 : passed cols frame65 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 268 1) :=
  (batch columns_checked frame65_checked match67).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62147,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60628,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62159,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60627,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 17,[⟨269,5632,6,false,false,60628⟩]⟩,
   ⟨.face 20,[⟨270,5635,6,false,false,60628⟩]⟩,
   ⟨.face 33,[⟨271,5638,6,false,false,60628⟩]⟩,
   ⟨.face 49,[⟨272,5639,2,true,true,297⟩,⟨273,5640,6,false,false,60628⟩]⟩,
   ⟨.face 54,[⟨274,5643,2,true,true,303⟩]⟩,
   ⟨.face 56,[⟨275,5646,6,false,false,60628⟩]⟩,
   ⟨.face 57,[⟨276,5649,6,false,false,60628⟩]⟩,
   ⟨.face 59,[⟨277,5654,2,true,true,357⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 269 9) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,4,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60664,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,3,4,5,2]⟩,⟨62146,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62164,![0,1,2,4,5,3]⟩,⟨62170,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62177,![0,1,2,3,4,5]⟩,⟨60663,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 20,[⟨283,5674,6,true,true,60663⟩]⟩,
   ⟨.face 48,[⟨284,5681,6,false,false,60664⟩]⟩,
   ⟨.face 56,[⟨285,5689,3,false,false,134076⟩,⟨286,5690,6,false,false,60664⟩]⟩]

theorem match70 : passed cols frame67 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 283 4) :=
  (batch columns_checked frame67_checked match70).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62179,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62189,![0,1,2,3,4,5]⟩,⟨60690,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60689,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 60,[⟨287,5693,4,true,true,269⟩]⟩,
   ⟨.face 62,[⟨288,5698,4,true,true,281⟩]⟩]

theorem match71 : passed cols frame68 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 287 2) :=
  (batch columns_checked frame68_checked match71).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62185,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60692,![0,1,2,3,4,5]⟩,⟨60694,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60691,![0,1,2,3,4,5]⟩,⟨60693,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 18,[⟨289,5703,6,true,true,60693⟩]⟩,
   ⟨.face 21,[⟨290,5706,6,true,true,60693⟩]⟩,
   ⟨.face 22,[⟨291,5709,6,true,true,60693⟩]⟩,
   ⟨.face 24,[⟨292,5712,3,false,false,100⟩]⟩,
   ⟨.face 29,[⟨293,5715,3,false,false,130⟩]⟩,
   ⟨.face 30,[⟨294,5718,6,true,true,60693⟩]⟩]

theorem match72 : passed cols frame69 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 289 6) :=
  (batch columns_checked frame69_checked match72).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62150,![0,1,3,4,5,2]⟩,⟨62166,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62182,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,3,4,5]⟩,⟨60698,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60697,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 16,[⟨295,5721,6,false,false,60698⟩]⟩,
   ⟨.face 52,[⟨296,5725,3,true,true,143290⟩]⟩,
   ⟨.face 56,[⟨297,5728,2,true,true,339⟩]⟩,
   ⟨.face 58,[⟨298,5733,2,true,true,351⟩]⟩,
   ⟨.face 60,[⟨299,5736,2,true,true,339⟩]⟩,
   ⟨.face 62,[⟨300,5741,2,true,true,351⟩]⟩]

theorem match73 : passed cols frame70 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 295 6) :=
  (batch columns_checked frame70_checked match73).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60575,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60742,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,3,4,5,2]⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62196,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60741,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 20,[⟨301,5744,6,true,true,60741⟩]⟩]

theorem match74 : passed cols frame71 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 301 1) :=
  (batch columns_checked frame71_checked match74).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62197,![0,1,3,4,5,2]⟩,⟨60723,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60744,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60724,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60743,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 28,[⟨302,5747,6,false,false,60744⟩]⟩,
   ⟨.face 61,[⟨303,5750,6,false,false,60744⟩]⟩]

theorem match75 : passed cols frame72 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 302 2) :=
  (batch columns_checked frame72_checked match75).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62177,![0,1,3,4,5,2]⟩,⟨60691,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60727,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60746,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨60692,![0,1,3,4,5,2]⟩,⟨62198,![0,1,3,4,5,2]⟩,⟨60728,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 44,[⟨304,5753,6,true,true,60745⟩]⟩,
   ⟨.face 53,[⟨305,5756,6,true,true,60745⟩]⟩]

theorem match76 : passed cols frame73 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 304 2) :=
  (batch columns_checked frame73_checked match76).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62159,![0,1,3,4,5,2]⟩,⟨62178,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62199,![0,1,3,4,5,2]⟩,⟨60733,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60748,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60734,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60747,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 24,[⟨306,5759,6,false,false,60748⟩]⟩,
   ⟨.face 28,[⟨307,5762,6,false,false,60748⟩]⟩,
   ⟨.face 29,[⟨308,5767,2,true,true,153⟩]⟩,
   ⟨.face 48,[⟨309,5770,2,true,true,291⟩]⟩,
   ⟨.face 53,[⟨310,5775,2,true,true,297⟩]⟩]

theorem match77 : passed cols frame74 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 306 5) :=
  (batch columns_checked frame74_checked match77).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60750,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨60749,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 1,[⟨311,5776,6,true,true,60749⟩]⟩,
   ⟨.face 4,[⟨312,5777,1,true,false,410⟩,⟨313,5778,6,true,true,60749⟩]⟩,
   ⟨.face 5,[⟨314,5779,1,true,false,416⟩,⟨315,5780,6,true,true,60749⟩]⟩,
   ⟨.face 8,[⟨316,5781,1,true,false,434⟩,⟨317,5782,6,true,true,60749⟩]⟩,
   ⟨.face 9,[⟨318,5783,6,true,true,60749⟩]⟩,
   ⟨.face 12,[⟨319,5784,1,true,false,458⟩,⟨320,5785,6,true,true,60749⟩]⟩,
   ⟨.face 13,[⟨321,5786,1,true,false,464⟩,⟨322,5787,6,true,true,60749⟩]⟩,
   ⟨.face 16,[⟨323,5788,1,true,false,482⟩,⟨324,5789,6,true,true,60749⟩]⟩,
   ⟨.face 17,[⟨325,5790,1,true,false,488⟩,⟨326,5791,6,true,true,60749⟩]⟩,
   ⟨.face 20,[⟨327,5792,1,true,false,506⟩,⟨328,5793,6,true,true,60749⟩]⟩,
   ⟨.face 21,[⟨329,5794,1,true,false,512⟩,⟨330,5795,6,true,true,60749⟩]⟩,
   ⟨.face 24,[⟨331,5796,1,true,false,530⟩,⟨332,5797,6,true,true,60749⟩]⟩,
   ⟨.face 25,[⟨333,5798,1,true,false,536⟩,⟨334,5799,6,true,true,60749⟩]⟩,
   ⟨.face 28,[⟨335,5800,1,true,false,554⟩,⟨336,5801,6,true,true,60749⟩]⟩,
   ⟨.face 29,[⟨337,5802,6,true,true,60749⟩]⟩,
   ⟨.face 48,[⟨338,5805,6,true,true,60749⟩]⟩,
   ⟨.face 50,[⟨339,5807,5,true,false,158193⟩]⟩,
   ⟨.face 63,[⟨340,5810,1,false,false,368⟩]⟩]

theorem match78 : passed cols frame75 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 311 30) :=
  (batch columns_checked frame75_checked match78).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62089,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60752,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62203,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60751,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 3,[⟨341,5811,5,true,true,24⟩,⟨342,5812,6,false,false,60752⟩]⟩,
   ⟨.face 10,[⟨343,5813,5,false,true,450⟩,⟨344,5814,5,true,true,66⟩,⟨345,5815,6,false,false,60752⟩]⟩,
   ⟨.face 11,[⟨346,5816,5,false,true,456⟩,⟨347,5817,5,true,true,72⟩,⟨348,5818,6,false,false,60752⟩]⟩,
   ⟨.face 18,[⟨349,5821,6,false,false,60752⟩]⟩,
   ⟨.face 26,[⟨350,5824,6,false,false,60752⟩]⟩,
   ⟨.face 27,[⟨351,5827,6,false,false,60752⟩]⟩,
   ⟨.face 50,[⟨352,5830,5,true,true,114⟩]⟩,
   ⟨.face 51,[⟨353,5833,5,true,true,120⟩,⟨354,5834,6,true,true,60751⟩]⟩]

theorem match79 : passed cols frame76 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 341 14) :=
  (batch columns_checked frame76_checked match79).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60758,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62204,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62205,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60757,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 33,[⟨355,5835,1,true,false,584⟩,⟨356,5836,6,true,true,60757⟩]⟩,
   ⟨.face 40,[⟨357,5837,1,true,false,626⟩,⟨358,5838,6,true,true,60757⟩]⟩,
   ⟨.face 41,[⟨359,5839,6,true,true,60757⟩]⟩,
   ⟨.face 50,[⟨360,5842,6,true,true,60757⟩]⟩,
   ⟨.face 51,[⟨361,5845,6,true,true,60757⟩]⟩,
   ⟨.face 57,[⟨362,5848,1,true,false,728⟩]⟩,
   ⟨.face 63,[⟨363,5853,1,false,false,368⟩]⟩]

theorem match80 : passed cols frame77 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 355 9) :=
  (batch columns_checked frame77_checked match80).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60769,![0,1,2,3,5,4]⟩,⟨62214,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60776,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62097,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60775,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 17,[⟨364,5856,5,false,false,108⟩]⟩,
   ⟨.face 19,[⟨365,5857,5,false,false,120⟩,⟨366,5858,6,true,true,60775⟩]⟩,
   ⟨.face 58,[⟨367,5861,6,true,true,60775⟩]⟩,
   ⟨.face 59,[⟨368,5864,6,true,true,60775⟩]⟩]

theorem match81 : passed cols frame78 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 364 5) :=
  (batch columns_checked frame78_checked match81).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60778,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62098,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 2,[⟨369,5867,6,false,false,60778⟩]⟩,
   ⟨.face 18,[⟨370,5870,6,false,false,60778⟩]⟩,
   ⟨.face 19,[⟨371,5873,4,true,true,23⟩]⟩,
   ⟨.face 32,[⟨372,5876,6,false,false,60778⟩]⟩,
   ⟨.face 33,[⟨373,5879,6,false,false,60778⟩]⟩,
   ⟨.face 35,[⟨374,5880,4,true,true,215⟩,⟨375,5881,6,false,false,60778⟩]⟩,
   ⟨.face 36,[⟨376,5886,6,false,false,60778⟩]⟩,
   ⟨.face 37,[⟨377,5891,6,false,false,60778⟩]⟩,
   ⟨.face 38,[⟨378,5894,6,false,false,60778⟩]⟩,
   ⟨.face 39,[⟨379,5897,6,false,false,60778⟩]⟩,
   ⟨.face 49,[⟨380,5900,4,true,true,203⟩]⟩,
   ⟨.face 55,[⟨381,5903,6,false,false,60778⟩]⟩,
   ⟨.face 58,[⟨382,5906,4,true,true,257⟩]⟩,
   ⟨.face 59,[⟨383,5909,4,true,true,263⟩]⟩]

theorem match82 : passed cols frame79 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 369 15) :=
  (batch columns_checked frame79_checked match82).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,4,5,3]⟩,⟨62211,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60782,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60781,![0,1,2,4,5,3]⟩,⟨62217,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 17,[⟨384,5912,1,false,false,104⟩]⟩,
   ⟨.face 35,[⟨385,5915,1,false,false,200⟩]⟩,
   ⟨.face 49,[⟨386,5916,1,false,false,296⟩,⟨387,5917,6,true,true,60791⟩]⟩,
   ⟨.face 57,[⟨388,5920,1,false,false,344⟩]⟩]

theorem match83 : passed cols frame80 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 384 5) :=
  (batch columns_checked frame80_checked match83).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62104,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62220,![0,1,2,3,4,5]⟩,⟨62221,![0,1,2,3,4,5]⟩,⟨60796,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60795,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 6,[⟨389,5921,6,false,false,60796⟩]⟩,
   ⟨.face 63,[⟨390,5928,3,true,true,334⟩]⟩]

theorem match84 : passed cols frame81 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 389 2) :=
  (batch columns_checked frame81_checked match84).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,2,3,5,4]⟩,⟨62223,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62106,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 0,[⟨391,5933,6,false,false,60802⟩]⟩]

theorem match85 : passed cols frame82 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 391 1) :=
  (batch columns_checked frame82_checked match85).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60522,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60521,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62231,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62233,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60817,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 50,[⟨392,5936,6,true,true,60817⟩]⟩,
   ⟨.face 63,[⟨393,5943,3,false,false,334⟩]⟩]

theorem match86 : passed cols frame83 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 392 2) :=
  (batch columns_checked frame83_checked match86).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62118,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,4,5,3]⟩,⟨62235,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60830,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62223,![0,1,2,4,5,3]⟩,⟨62228,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60829,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 52,[⟨394,5950,6,true,true,60829⟩]⟩]

theorem match87 : passed cols frame84 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 394 1) :=
  (batch columns_checked frame84_checked match87).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60844,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62124,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62207,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62238,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62244,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62247,![0,1,2,3,4,5]⟩,⟨60843,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 63,[⟨395,5957,4,false,false,287⟩]⟩]

theorem match88 : passed cols frame85 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 395 1) :=
  (batch columns_checked frame85_checked match88).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62125,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62239,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60846,![0,1,2,3,4,5]⟩,⟨60848,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62245,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60845,![0,1,2,3,4,5]⟩,⟨60847,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 30,[⟨396,5960,6,false,false,60848⟩]⟩]

theorem match89 : passed cols frame86 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 396 1) :=
  (batch columns_checked frame86_checked match89).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62210,![0,1,3,4,5,2]⟩,⟨62222,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60860,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62130,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 8,[⟨397,5965,6,false,false,60860⟩]⟩]

theorem match90 : passed cols frame87 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 397 1) :=
  (batch columns_checked frame87_checked match90).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover66, ``cover67, ``cover68, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover90] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumPacked740_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns740

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame88 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62141,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨62232,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60888,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60898,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60887,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60897,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 18,[⟨398,5968,6,false,false,60898⟩]⟩,
   ⟨.face 24,[⟨399,5971,5,true,true,150⟩]⟩]

theorem match91 : passed cols frame88 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 398 2) :=
  (batch columns_checked frame88_checked match91).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60566,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60565,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62215,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62258,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 63,[⟨400,5976,4,false,false,287⟩]⟩]

theorem match92 : passed cols frame89 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 400 1) :=
  (batch columns_checked frame89_checked match92).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,3,4,5,2]⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨62257,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60903,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60912,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60904,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60911,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 50,[⟨401,5979,1,false,false,290⟩]⟩,
   ⟨.face 57,[⟨402,5982,6,true,true,60911⟩]⟩]

theorem match93 : passed cols frame90 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 401 2) :=
  (batch columns_checked frame90_checked match93).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60922,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62144,![0,2,3,4,5,1]⟩,⟨62202,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60921,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 7,[⟨403,5983,6,true,true,60921⟩]⟩,
   ⟨.face 14,[⟨404,5984,6,true,true,60921⟩]⟩,
   ⟨.face 15,[⟨405,5985,6,true,true,60921⟩]⟩,
   ⟨.face 22,[⟨406,5988,6,true,true,60921⟩]⟩,
   ⟨.face 54,[⟨407,5991,5,false,false,138⟩]⟩,
   ⟨.face 55,[⟨408,5994,5,false,false,144⟩]⟩]

theorem match94 : passed cols frame91 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 403 6) :=
  (batch columns_checked frame91_checked match94).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,3,4,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62145,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,4,5]⟩,⟨60924,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62203,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60923,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 26,[⟨409,5999,6,false,false,60924⟩]⟩,
   ⟨.face 27,[⟨410,6004,6,false,false,60924⟩]⟩,
   ⟨.face 50,[⟨411,6008,5,true,true,202022⟩]⟩]

theorem match95 : passed cols frame92 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 409 3) :=
  (batch columns_checked frame92_checked match95).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 37,[⟨413,6012,1,true,false,608⟩,⟨414,6013,6,true,true,60929⟩]⟩,
   ⟨.face 44,[⟨415,6014,1,true,false,650⟩,⟨416,6015,6,true,true,60929⟩]⟩,
   ⟨.face 45,[⟨417,6016,6,true,true,60929⟩]⟩,
   ⟨.face 63,[⟨418,6019,1,false,false,368⟩]⟩]

theorem match97 : passed cols frame93 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 413 6) :=
  (batch columns_checked frame93_checked match97).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,3,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62147,![0,2,3,4,5,1]⟩,⟨62205,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,4,5,3]⟩,⟨62264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60932,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 48,[⟨419,6024,6,false,false,60932⟩]⟩,
   ⟨.face 49,[⟨420,6029,6,false,false,60932⟩]⟩,
   ⟨.face 50,[⟨421,6034,6,false,false,60932⟩]⟩,
   ⟨.face 56,[⟨422,6039,6,false,false,60932⟩]⟩,
   ⟨.face 63,[⟨423,6046,1,true,true,203682⟩,⟨424,6047,2,true,true,203686⟩]⟩]

theorem match98 : passed cols frame94 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 419 6) :=
  (batch columns_checked frame94_checked match98).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62266,![0,1,2,3,4,5]⟩,⟨60934,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62206,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 4,[⟨425,6048,6,false,false,60934⟩]⟩,
   ⟨.face 7,[⟨426,6049,6,false,false,60934⟩]⟩,
   ⟨.face 36,[⟨427,6052,6,false,false,60934⟩]⟩,
   ⟨.face 37,[⟨428,6055,6,false,false,60934⟩]⟩]

theorem match99 : passed cols frame95 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 425 4) :=
  (batch columns_checked frame95_checked match99).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62267,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60938,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,4,5]⟩,⟨60937,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 16,[⟨429,6056,6,true,true,60937⟩]⟩,
   ⟨.face 19,[⟨430,6057,6,true,true,60937⟩]⟩]

theorem match100 : passed cols frame96 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 429 2) :=
  (batch columns_checked frame96_checked match100).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60770,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60956,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62153,![0,2,3,4,5,1]⟩,⟨60769,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60955,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 23,[⟨431,6058,5,false,false,144⟩,⟨432,6059,6,true,true,60955⟩]⟩]

theorem match101 : passed cols frame97 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 431 2) :=
  (batch columns_checked frame97_checked match101).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60958,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨62213,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 39,[⟨433,6060,4,true,true,239⟩,⟨434,6061,6,false,false,60958⟩]⟩,
   ⟨.face 50,[⟨435,6064,4,true,true,209⟩]⟩]

theorem match102 : passed cols frame98 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 433 3) :=
  (batch columns_checked frame98_checked match102).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62156,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60964,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62263,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60963,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 18,[⟨436,6067,6,true,true,60963⟩]⟩,
   ⟨.face 19,[⟨437,6070,6,true,true,60963⟩]⟩,
   ⟨.face 35,[⟨438,6073,6,true,true,60963⟩]⟩,
   ⟨.face 48,[⟨439,6076,2,false,false,291⟩]⟩,
   ⟨.face 49,[⟨440,6079,2,false,false,297⟩]⟩,
   ⟨.face 51,[⟨441,6080,2,false,false,309⟩,⟨442,6081,6,true,true,60963⟩]⟩,
   ⟨.face 52,[⟨443,6084,6,true,true,60963⟩]⟩,
   ⟨.face 53,[⟨444,6087,6,true,true,60963⟩]⟩,
   ⟨.face 58,[⟨445,6091,2,false,false,351⟩,⟨446,6092,3,false,true,211211⟩]⟩,
   ⟨.face 59,[⟨447,6096,2,false,false,357⟩,⟨448,6097,3,false,true,211215⟩]⟩]

theorem match103 : passed cols frame99 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 436 13) :=
  (batch columns_checked frame99_checked match103).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨60782,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62275,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60970,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60781,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62264,![0,1,3,4,5,2]⟩,⟨62270,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60969,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 53,[⟨449,6098,1,false,true,704⟩,⟨450,6099,6,false,false,60970⟩]⟩,
   ⟨.face 63,[⟨451,6102,1,true,true,368⟩]⟩]

theorem match104 : passed cols frame100 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 449 3) :=
  (batch columns_checked frame100_checked match104).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62173,![0,2,3,4,5,1]⟩,⟨62229,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62291,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 15,[⟨452,6103,6,false,false,61014⟩]⟩]

theorem match105 : passed cols frame101 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 452 1) :=
  (batch columns_checked frame101_checked match105).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60650,![0,2,3,4,5,1]⟩,⟨62231,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61018,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60649,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62292,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61017,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 63,[⟨453,6108,3,false,false,334⟩]⟩]

theorem match106 : passed cols frame102 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 453 1) :=
  (batch columns_checked frame102_checked match106).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62234,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61028,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61027,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 58,[⟨454,6113,6,true,true,61027⟩]⟩]

theorem match107 : passed cols frame103 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 454 1) :=
  (batch columns_checked frame103_checked match107).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,4,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62235,![0,2,3,4,5,1]⟩,⟨62264,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62285,![0,1,3,4,5,2]⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61030,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62177,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61029,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 48,[⟨455,6119,3,true,true,228210⟩]⟩,
   ⟨.face 52,[⟨456,6124,6,false,false,61030⟩]⟩,
   ⟨.face 56,[⟨457,6130,3,true,true,228306⟩]⟩]

theorem match108 : passed cols frame104 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 455 3) :=
  (batch columns_checked frame104_checked match108).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62244,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61054,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62184,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62265,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62303,![0,1,2,3,4,5]⟩,⟨61053,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 63,[⟨458,6135,4,false,false,287⟩]⟩]

theorem match109 : passed cols frame105 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 458 1) :=
  (batch columns_checked frame105_checked match109).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61062,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62267,![0,2,3,4,5,1]⟩,⟨62282,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,4,5]⟩,⟨61061,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 18,[⟨459,6138,6,true,true,61061⟩]⟩,
   ⟨.face 63,[⟨460,6143,2,false,false,357⟩]⟩]

theorem match110 : passed cols frame106 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 459 2) :=
  (batch columns_checked frame106_checked match110).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60888,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61096,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62200,![0,2,3,4,5,1]⟩,⟨60887,![0,2,3,4,5,1]⟩,⟨62272,![0,2,3,4,5,1]⟩,⟨62291,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 22,[⟨461,6146,6,true,true,61095⟩]⟩,
   ⟨.face 63,[⟨462,6149,5,false,false,192⟩]⟩]

theorem match111 : passed cols frame107 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 461 2) :=
  (batch columns_checked frame107_checked match111).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60724,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62273,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60723,![0,2,3,4,5,1]⟩,⟨62258,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 63,[⟨463,6152,4,true,true,287⟩]⟩]

theorem match112 : passed cols frame108 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 463 1) :=
  (batch columns_checked frame108_checked match112).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60728,![0,2,3,4,5,1]⟩,⟨60892,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62292,![0,2,3,4,5,1]⟩,⟨61056,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61100,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60727,![0,2,3,4,5,1]⟩,⟨60891,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨61055,![0,2,3,4,5,1]⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 63,[⟨464,6155,3,false,false,334⟩]⟩]

theorem match113 : passed cols frame109 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 464 1) :=
  (batch columns_checked frame109_checked match113).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60734,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62274,![0,2,3,4,5,1]⟩,⟨62293,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62309,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61102,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60733,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61101,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 50,[⟨465,6159,6,false,false,61102⟩]⟩,
   ⟨.face 63,[⟨466,6162,2,true,true,357⟩]⟩]

theorem match114 : passed cols frame110 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 465 2) :=
  (batch columns_checked frame110_checked match114).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62312,![0,1,2,3,4,5]⟩,⟨61105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 2,[⟨467,6163,0,true,true,13⟩,⟨468,6164,6,false,false,61106⟩]⟩,
   ⟨.face 4,[⟨469,6165,0,true,true,25⟩]⟩,
   ⟨.face 6,[⟨470,6166,0,true,true,37⟩]⟩,
   ⟨.face 16,[⟨471,6167,0,true,true,97⟩]⟩,
   ⟨.face 18,[⟨472,6168,0,true,true,109⟩]⟩,
   ⟨.face 20,[⟨473,6169,0,true,true,121⟩,⟨474,6170,6,false,false,61106⟩]⟩,
   ⟨.face 22,[⟨475,6171,0,true,true,133⟩,⟨476,6172,6,false,false,61106⟩]⟩,
   ⟨.face 24,[⟨477,6175,0,true,true,145⟩]⟩]

theorem match115 : passed cols frame111 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 467 11) :=
  (batch columns_checked frame111_checked match115).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61118,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,2,3,5,4]⟩,⟨62319,![0,1,2,3,5,4]⟩,⟨62321,![0,1,2,3,5,4]⟩,⟨62322,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61117,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 20,[⟨478,6182,6,false,false,61118⟩]⟩,
   ⟨.face 34,[⟨479,6185,6,false,false,61118⟩]⟩,
   ⟨.face 41,[⟨480,6188,6,false,false,61118⟩]⟩,
   ⟨.face 42,[⟨481,6193,6,false,false,61118⟩]⟩,
   ⟨.face 53,[⟨482,6198,6,false,false,61118⟩]⟩]

theorem match116 : passed cols frame112 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 478 5) :=
  (batch columns_checked frame112_checked match116).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,3,5,9],
   fun i b => (if b then ![⟨62093,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62328,![0,1,2,3,4,5]⟩,⟨62329,![0,1,2,3,4,5]⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 9,[⟨485,6208,0,true,true,255106⟩]⟩]

theorem match118 : passed cols frame113 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 485 1) :=
  (batch columns_checked frame113_checked match118).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,2,3,4,5]⟩]
        else ![⟨62094,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62325,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62327,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62330,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61127,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 34,[⟨486,6213,6,true,true,61127⟩]⟩,
   ⟨.face 52,[⟨487,6219,0,false,false,256648⟩]⟩]

theorem match119 : passed cols frame114 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 486 2) :=
  (batch columns_checked frame114_checked match119).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,3,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62333,![0,1,2,3,4,5]⟩,⟨62334,![0,1,2,3,4,5]⟩,⟨61130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 3,[⟨488,6222,6,true,true,61129⟩]⟩]

theorem match120 : passed cols frame115 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 488 1) :=
  (batch columns_checked frame115_checked match120).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61138,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,1,2,3,5,4]⟩,⟨61132,![0,1,2,3,5,4]⟩,⟨62337,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61137,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 16,[⟨489,6223,5,false,true,486⟩,⟨490,6224,5,true,true,102⟩,⟨491,6225,6,false,false,61138⟩]⟩,
   ⟨.face 18,[⟨492,6228,6,false,false,61138⟩]⟩,
   ⟨.face 19,[⟨493,6231,6,false,false,61138⟩]⟩,
   ⟨.face 57,[⟨494,6234,6,false,false,61138⟩]⟩]

theorem match121 : passed cols frame116 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 489 6) :=
  (batch columns_checked frame116_checked match121).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,3,9,10],
   fun i b => (if b then ![⟨62101,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,2,4,5,3]⟩,⟨62341,![0,1,2,4,5,3]⟩,⟨61150,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61160,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,2,4,5,3]⟩,⟨62328,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,2,3,4,5]⟩,⟨61159,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 16,[⟨500,6250,6,false,false,61160⟩]⟩,
   ⟨.face 17,[⟨501,6255,6,false,false,61160⟩]⟩]

theorem match123 : passed cols frame117 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 500 2) :=
  (batch columns_checked frame117_checked match123).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,2,3,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62342,![0,1,2,4,5,3]⟩,⟨62344,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62345,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61162,![0,1,2,3,4,5]⟩]
        else ![⟨62102,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,4,5,3]⟩,⟨62338,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61161,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 42,[⟨502,6262,6,true,true,61161⟩]⟩,
   ⟨.face 57,[⟨503,6266,0,false,false,266448⟩]⟩,
   ⟨.face 59,[⟨504,6273,6,true,true,61161⟩]⟩]

theorem match124 : passed cols frame118 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 502 3) :=
  (batch columns_checked frame118_checked match124).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover118, ``cover119, ``cover120, ``cover121, ``cover123, ``cover124] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame119 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62322,![0,1,2,4,5,3]⟩,⟨62330,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨61154,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62343,![0,1,2,4,5,3]⟩,⟨61153,![0,1,2,4,5,3]⟩,⟨62345,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 34,[⟨505,6278,6,false,false,61164⟩]⟩,
   ⟨.face 35,[⟨506,6283,6,false,false,61164⟩]⟩,
   ⟨.face 50,[⟨507,6286,6,false,false,61164⟩]⟩,
   ⟨.face 56,[⟨508,6289,6,false,false,61164⟩]⟩,
   ⟨.face 57,[⟨509,6294,0,true,true,337⟩,⟨510,6295,6,false,false,61164⟩]⟩,
   ⟨.face 59,[⟨511,6300,6,false,false,61164⟩]⟩]

theorem match125 : passed cols frame119 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 505 7) :=
  (batch columns_checked frame119_checked match125).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨62103,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62346,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62347,![0,1,2,3,4,5]⟩,⟨62348,![0,1,2,3,4,5]⟩,⟨61165,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 21,[⟨512,6303,6,false,false,61166⟩]⟩,
   ⟨.face 37,[⟨513,6306,6,true,true,61165⟩]⟩]

theorem match126 : passed cols frame120 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 512 2) :=
  (batch columns_checked frame120_checked match126).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,1,2,3,4,5]⟩,⟨61170,![0,1,2,3,4,5]⟩,⟨61172,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61169,![0,1,2,3,4,5]⟩,⟨61171,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 10,[⟨514,6309,6,false,false,61172⟩]⟩]

theorem match127 : passed cols frame121 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 514 1) :=
  (batch columns_checked frame121_checked match127).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,3,5,4]⟩,⟨62356,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62359,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61184,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61183,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 0,[⟨515,6310,5,false,false,6⟩]⟩,
   ⟨.face 2,[⟨516,6313,6,true,true,61183⟩]⟩]

theorem match128 : passed cols frame122 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 515 2) :=
  (batch columns_checked frame122_checked match128).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,2,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨61220,![0,1,2,3,4,5]⟩]
        else ![⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62368,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61219,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 29,[⟨517,6316,6,true,true,61219⟩]⟩,
   ⟨.face 41,[⟨518,6319,4,false,true,635⟩,⟨519,6320,6,false,false,61220⟩]⟩,
   ⟨.face 49,[⟨520,6324,3,true,true,282742⟩]⟩,
   ⟨.face 53,[⟨521,6331,4,true,true,227⟩]⟩]

theorem match129 : passed cols frame123 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 517 5) :=
  (batch columns_checked frame123_checked match129).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61244,![0,1,2,3,4,5]⟩,⟨61246,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨62380,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61243,![0,1,2,3,4,5]⟩,⟨61245,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 18,[⟨522,6336,6,false,false,61246⟩]⟩,
   ⟨.face 26,[⟨523,6339,6,false,false,61246⟩]⟩,
   ⟨.face 29,[⟨524,6342,6,false,false,61246⟩]⟩]

theorem match130 : passed cols frame124 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 522 3) :=
  (batch columns_checked frame124_checked match130).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨62137,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,2,4,5,3]⟩,⟨61268,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61278,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,3,4,5,2]⟩,⟨62359,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61267,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61277,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 27,[⟨525,6345,5,true,false,552⟩,⟨526,6346,6,true,true,61277⟩]⟩,
   ⟨.face 49,[⟨527,6349,5,false,false,108⟩]⟩,
   ⟨.face 56,[⟨528,6354,5,false,false,150⟩,⟨529,6355,5,true,false,534⟩,⟨530,6356,6,true,true,61277⟩]⟩]

theorem match131 : passed cols frame125 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 525 6) :=
  (batch columns_checked frame125_checked match131).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61258,![0,1,2,4,5,3]⟩,⟨62384,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61280,![0,1,2,3,4,5]⟩]
        else ![⟨62138,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61257,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61279,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 25,[⟨531,6359,6,false,false,61280⟩]⟩,
   ⟨.face 33,[⟨532,6361,3,true,true,298802⟩]⟩,
   ⟨.face 45,[⟨533,6364,6,false,false,61280⟩]⟩,
   ⟨.face 53,[⟨534,6369,4,true,true,227⟩]⟩,
   ⟨.face 56,[⟨535,6372,6,false,false,61280⟩]⟩]

theorem match132 : passed cols frame126 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 531 5) :=
  (batch columns_checked frame126_checked match132).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨62139,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62360,![0,1,3,4,5,2]⟩,⟨61221,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61262,![0,1,2,4,5,3]⟩,⟨61272,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61282,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61222,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61261,![0,1,2,4,5,3]⟩,⟨61271,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61281,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 41,[⟨536,6375,6,true,true,61281⟩]⟩,
   ⟨.face 56,[⟨537,6380,3,false,false,292⟩,⟨538,6381,3,true,false,676⟩,⟨539,6382,6,true,true,61281⟩]⟩]

theorem match133 : passed cols frame127 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 536 4) :=
  (batch columns_checked frame127_checked match133).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62314,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61326,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62392,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61325,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 6,[⟨540,6385,6,false,false,61326⟩]⟩,
   ⟨.face 7,[⟨541,6388,6,false,false,61326⟩]⟩,
   ⟨.face 12,[⟨542,6389,6,false,false,61326⟩]⟩,
   ⟨.face 13,[⟨543,6390,5,true,true,84⟩,⟨544,6391,6,false,false,61326⟩]⟩,
   ⟨.face 14,[⟨545,6394,6,false,false,61326⟩]⟩,
   ⟨.face 15,[⟨546,6397,6,false,false,61326⟩]⟩,
   ⟨.face 20,[⟨547,6400,6,false,false,61326⟩]⟩,
   ⟨.face 23,[⟨548,6405,6,false,false,61326⟩]⟩]

theorem match134 : passed cols frame128 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 540 9) :=
  (batch columns_checked frame128_checked match134).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62319,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61344,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62399,![0,1,2,3,5,4]⟩,⟨62400,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61343,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 38,[⟨549,6408,6,false,false,61344⟩]⟩,
   ⟨.face 44,[⟨550,6411,6,false,false,61344⟩]⟩,
   ⟨.face 46,[⟨551,6416,6,false,false,61344⟩]⟩]

theorem match135 : passed cols frame129 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 549 3) :=
  (batch columns_checked frame129_checked match135).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62323,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61352,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62403,![0,1,2,3,4,5]⟩,⟨61351,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 6,[⟨552,6417,6,true,true,61351⟩]⟩,
   ⟨.face 7,[⟨553,6418,6,true,true,61351⟩]⟩,
   ⟨.face 29,[⟨554,6421,6,true,true,61351⟩]⟩]

theorem match136 : passed cols frame130 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 552 3) :=
  (batch columns_checked frame130_checked match136).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62385,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,2,3,4,5]⟩,⟨61356,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62404,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61355,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 16,[⟨555,6422,6,false,false,61356⟩]⟩,
   ⟨.face 18,[⟨556,6423,2,true,true,111⟩]⟩,
   ⟨.face 19,[⟨557,6424,6,false,false,61356⟩]⟩,
   ⟨.face 24,[⟨558,6427,6,false,false,61356⟩]⟩,
   ⟨.face 52,[⟨559,6430,2,true,true,291⟩]⟩]

theorem match137 : passed cols frame131 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 555 5) :=
  (batch columns_checked frame131_checked match137).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,3,5,8,9],
   fun i b => (if b then ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62326,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61360,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,2,3,4,5]⟩,⟨62407,![0,1,2,3,4,5]⟩,⟨61359,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 47,[⟨560,6437,6,false,false,61360⟩]⟩]

theorem match138 : passed cols frame132 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 560 1) :=
  (batch columns_checked frame132_checked match138).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62408,![0,1,2,3,4,5]⟩,⟨61362,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61361,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 16,[⟨561,6438,0,false,false,97⟩]⟩,
   ⟨.face 18,[⟨562,6439,0,false,false,109⟩]⟩,
   ⟨.face 22,[⟨563,6440,0,false,false,133⟩]⟩]

theorem match139 : passed cols frame133 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 561 3) :=
  (batch columns_checked frame133_checked match139).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61132,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62392,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61382,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61131,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62411,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62415,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61381,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 20,[⟨564,6441,6,false,false,61382⟩]⟩,
   ⟨.face 22,[⟨565,6444,6,false,false,61382⟩]⟩,
   ⟨.face 23,[⟨566,6447,6,false,false,61382⟩]⟩]

theorem match140 : passed cols frame134 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 564 3) :=
  (batch columns_checked frame134_checked match140).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62393,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62414,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61390,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61389,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 17,[⟨573,6464,6,false,false,61390⟩]⟩,
   ⟨.face 32,[⟨574,6467,6,false,false,61390⟩]⟩,
   ⟨.face 48,[⟨575,6468,2,false,true,675⟩,⟨576,6469,6,false,false,61390⟩]⟩,
   ⟨.face 55,[⟨577,6472,2,true,true,309⟩]⟩,
   ⟨.face 56,[⟨578,6475,6,false,false,61390⟩]⟩]

theorem match142 : passed cols frame135 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 573 6) :=
  (batch columns_checked frame135_checked match142).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,3,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61150,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62398,![0,1,3,4,5,2]⟩,⟨62406,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,4,5]⟩,⟨61404,![0,1,2,3,4,5]⟩]
        else ![⟨62157,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62415,![0,1,3,4,5,2]⟩,⟨62418,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61403,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 20,[⟨579,6480,6,true,true,61403⟩]⟩]

theorem match143 : passed cols frame136 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 579 1) :=
  (batch columns_checked frame136_checked match143).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,3,8,9,11],
   fun i b => (if b then ![⟨62158,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62344,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,3,4,5,2]⟩,⟨62416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61406,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61405,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 46,[⟨580,6487,6,false,false,61406⟩]⟩,
   ⟨.face 61,[⟨581,6491,0,true,true,332938⟩]⟩]

theorem match144 : passed cols frame137 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 580 2) :=
  (batch columns_checked frame137_checked match144).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62422,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61408,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61153,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62400,![0,1,3,4,5,2]⟩,⟨62408,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61407,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 22,[⟨582,6496,6,true,true,61407⟩]⟩,
   ⟨.face 54,[⟨583,6499,6,true,true,61407⟩]⟩,
   ⟨.face 60,[⟨584,6502,6,true,true,61407⟩]⟩,
   ⟨.face 61,[⟨585,6505,0,false,false,361⟩]⟩]

theorem match145 : passed cols frame138 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 582 4) :=
  (batch columns_checked frame138_checked match145).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,3,9,10,11],
   fun i b => (if b then ![⟨62159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62409,![0,1,3,4,5,2]⟩,⟨62417,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61410,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62345,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62401,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,3,4,5,2]⟩,⟨62422,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61409,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 59,[⟨586,6512,6,false,false,61410⟩]⟩]

theorem match146 : passed cols frame139 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 586 1) :=
  (batch columns_checked frame139_checked match146).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62425,![0,1,2,3,4,5]⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨61414,![0,1,2,3,4,5]⟩]
        else ![⟨62160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62423,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61413,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 21,[⟨587,6515,6,false,false,61414⟩]⟩,
   ⟨.face 57,[⟨588,6520,3,true,true,298⟩]⟩]

theorem match147 : passed cols frame140 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 587 2) :=
  (batch columns_checked frame140_checked match147).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61416,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61415,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 0,[⟨589,6521,6,true,true,61415⟩]⟩,
   ⟨.face 26,[⟨590,6524,2,false,false,159⟩]⟩,
   ⟨.face 56,[⟨591,6527,2,false,false,339⟩]⟩]

theorem match148 : passed cols frame141 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 589 3) :=
  (batch columns_checked frame141_checked match148).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,4,5,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62433,![0,1,2,3,4,5]⟩,⟨61430,![0,1,2,3,4,5]⟩,⟨61432,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62429,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61429,![0,1,2,3,4,5]⟩,⟨61431,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 14,[⟨592,6530,6,false,false,61432⟩]⟩]

theorem match149 : passed cols frame142 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 592 1) :=
  (batch columns_checked frame142_checked match149).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62435,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61458,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61457,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 5,[⟨593,6531,5,false,false,36⟩]⟩,
   ⟨.face 12,[⟨594,6532,6,true,true,61457⟩]⟩,
   ⟨.face 14,[⟨595,6535,6,true,true,61457⟩]⟩,
   ⟨.face 15,[⟨596,6538,6,true,true,61457⟩]⟩]

theorem match150 : passed cols frame143 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 593 4) :=
  (batch columns_checked frame143_checked match150).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,4,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62359,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,4,5,3]⟩,⟨62438,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61464,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,3,4,5]⟩,⟨61463,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 16,[⟨599,6553,5,false,false,347212⟩]⟩,
   ⟨.face 57,[⟨600,6557,5,false,false,347620⟩]⟩]

theorem match152 : passed cols frame144 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 599 2) :=
  (batch columns_checked frame144_checked match152).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62448,![0,1,2,3,4,5]⟩,⟨61504,![0,1,2,3,4,5]⟩]
        else ![⟨62179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62371,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62443,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 4,[⟨601,6562,4,true,true,29⟩]⟩,
   ⟨.face 53,[⟨602,6567,4,true,true,227⟩]⟩]

theorem match153 : passed cols frame145 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 601 2) :=
  (batch columns_checked frame145_checked match153).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨62180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61506,![0,1,2,3,4,5]⟩,⟨61508,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61505,![0,1,2,3,4,5]⟩,⟨61507,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 19,[⟨603,6572,6,true,true,61507⟩]⟩,
   ⟨.face 23,[⟨604,6575,6,true,true,61507⟩]⟩,
   ⟨.face 28,[⟨605,6578,6,true,true,61507⟩]⟩]

theorem match154 : passed cols frame146 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 603 3) :=
  (batch columns_checked frame146_checked match154).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62404,![0,2,3,4,5,1]⟩,⟨62427,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,1,2,3,4,5]⟩,⟨61512,![0,1,2,3,4,5]⟩]
        else ![⟨62182,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 9,[⟨606,6581,6,false,false,61512⟩]⟩,
   ⟨.face 20,[⟨607,6586,2,true,true,99⟩]⟩,
   ⟨.face 28,[⟨608,6589,6,false,false,61512⟩]⟩,
   ⟨.face 53,[⟨609,6594,2,true,true,297⟩]⟩,
   ⟨.face 59,[⟨610,6599,2,true,true,357⟩]⟩,
   ⟨.face 61,[⟨611,6602,6,false,false,61512⟩]⟩]

theorem match155 : passed cols frame147 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 606 6) :=
  (batch columns_checked frame147_checked match155).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62433,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61530,![0,1,2,3,4,5]⟩,⟨61532,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62380,![0,2,3,4,5,1]⟩,⟨62406,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61529,![0,1,2,3,4,5]⟩,⟨61531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 13,[⟨612,6605,0,false,false,73⟩]⟩,
   ⟨.face 20,[⟨613,6608,6,true,true,61531⟩]⟩,
   ⟨.face 22,[⟨614,6613,6,true,true,61531⟩]⟩,
   ⟨.face 24,[⟨615,6616,0,false,false,145⟩]⟩,
   ⟨.face 30,[⟨616,6619,6,true,true,61531⟩]⟩]

theorem match156 : passed cols frame148 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 612 5) :=
  (batch columns_checked frame148_checked match156).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame149 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨62199,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61549,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61564,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62417,![0,2,3,4,5,1]⟩,⟨62440,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61550,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61563,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 25,[⟨617,6622,6,true,true,61563⟩]⟩,
   ⟨.face 49,[⟨618,6625,2,false,false,297⟩]⟩,
   ⟨.face 56,[⟨619,6628,2,true,false,723⟩,⟨620,6629,6,true,true,61563⟩]⟩]

theorem match157 : passed cols frame149 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 617 4) :=
  (batch columns_checked frame149_checked match157).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62459,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62460,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62313,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 2,[⟨621,6630,5,true,false,402⟩]⟩,
   ⟨.face 10,[⟨622,6631,6,true,true,61585⟩]⟩,
   ⟨.face 11,[⟨623,6632,6,true,true,61585⟩]⟩,
   ⟨.face 19,[⟨624,6635,6,true,true,61585⟩]⟩,
   ⟨.face 22,[⟨625,6640,6,true,true,61585⟩]⟩,
   ⟨.face 26,[⟨626,6643,6,true,true,61585⟩]⟩,
   ⟨.face 27,[⟨627,6646,6,true,true,61585⟩]⟩]

theorem match158 : passed cols frame150 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 621 7) :=
  (batch columns_checked frame150_checked match158).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,1,2,3,5,4]⟩,⟨62466,![0,1,2,3,5,4]⟩,⟨62467,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61600,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62317,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62457,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 42,[⟨628,6649,6,true,true,61599⟩]⟩,
   ⟨.face 51,[⟨629,6652,0,false,false,301⟩]⟩,
   ⟨.face 56,[⟨630,6659,6,true,true,61599⟩]⟩,
   ⟨.face 58,[⟨631,6664,6,true,true,61599⟩]⟩,
   ⟨.face 59,[⟨632,6669,6,true,true,61599⟩]⟩]

theorem match159 : passed cols frame151 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 628 5) :=
  (batch columns_checked frame151_checked match159).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨62472,![0,1,2,3,4,5]⟩,⟨61612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62471,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 0,[⟨633,6670,4,true,true,5⟩]⟩,
   ⟨.face 1,[⟨634,6671,4,true,true,11⟩]⟩,
   ⟨.face 22,[⟨635,6674,4,true,true,41⟩]⟩,
   ⟨.face 35,[⟨636,6677,6,false,false,61612⟩]⟩]

theorem match160 : passed cols frame152 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 633 4) :=
  (batch columns_checked frame152_checked match160).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62484,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61648,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62334,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62486,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 2,[⟨637,6681,4,true,true,17⟩,⟨638,6682,5,true,false,398777⟩]⟩,
   ⟨.face 19,[⟨639,6685,6,false,false,61648⟩]⟩,
   ⟨.face 32,[⟨640,6688,6,false,false,61648⟩]⟩,
   ⟨.face 33,[⟨641,6691,6,false,false,61648⟩]⟩,
   ⟨.face 34,[⟨642,6692,4,true,true,209⟩,⟨643,6693,6,false,false,61648⟩]⟩,
   ⟨.face 58,[⟨644,6696,4,true,true,257⟩]⟩]

theorem match161 : passed cols frame153 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 637 8) :=
  (batch columns_checked frame153_checked match161).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62462,![0,1,3,4,5,2]⟩,⟨62475,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61652,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61662,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61651,![0,1,2,4,5,3]⟩,⟨62488,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 48,[⟨645,6697,1,false,false,290⟩,⟨646,6698,6,false,false,61662⟩,⟨647,6699,6,true,true,61661⟩]⟩,
   ⟨.face 56,[⟨648,6703,3,true,false,402297⟩,⟨649,6704,6,true,true,61661⟩]⟩,
   ⟨.face 57,[⟨650,6707,1,true,false,728⟩,⟨651,6708,6,true,true,61661⟩]⟩,
   ⟨.face 58,[⟨652,6711,6,true,true,61661⟩]⟩]

theorem match162 : passed cols frame154 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 645 8) :=
  (batch columns_checked frame154_checked match162).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62343,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62467,![0,1,3,4,5,2]⟩,⟨62480,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61668,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61678,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61667,![0,1,2,4,5,3]⟩,⟨62490,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61677,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 34,[⟨653,6714,0,true,true,205⟩]⟩,
   ⟨.face 56,[⟨654,6719,6,false,false,61678⟩]⟩,
   ⟨.face 58,[⟨655,6722,6,false,false,61678⟩]⟩,
   ⟨.face 59,[⟨656,6725,6,false,false,61678⟩]⟩]

theorem match163 : passed cols frame155 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 653 4) :=
  (batch columns_checked frame155_checked match163).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![2,4,5,6,7],
   fun i b => (if b then ![⟨62218,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62346,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62491,![0,1,2,3,4,5]⟩,⟨62492,![0,1,2,3,4,5]⟩,⟨61689,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 7,[⟨657,6726,6,true,true,61689⟩]⟩,
   ⟨.face 63,[⟨658,6731,3,false,false,334⟩]⟩]

theorem match164 : passed cols frame156 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 657 2) :=
  (batch columns_checked frame156_checked match164).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62354,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62501,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 27,[⟨659,6734,6,false,false,61714⟩]⟩]

theorem match165 : passed cols frame157 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 659 1) :=
  (batch columns_checked frame157_checked match165).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨62226,![1,2,3,4,5,0]⟩,⟨61177,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61178,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62502,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 51,[⟨660,6737,3,true,false,694⟩,⟨661,6738,6,true,true,61717⟩]⟩,
   ⟨.face 63,[⟨662,6743,3,false,false,334⟩]⟩]

theorem match166 : passed cols frame158 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 660 3) :=
  (batch columns_checked frame158_checked match166).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,5,6,7,9],
   fun i b => (if b then ![⟨62238,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61758,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62368,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62471,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62509,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62512,![0,1,2,3,4,5]⟩,⟨61757,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 63,[⟨663,6748,4,false,false,287⟩]⟩]

theorem match167 : passed cols frame159 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 663 1) :=
  (batch columns_checked frame159_checked match167).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,2,3,4,5]⟩,⟨61771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 57,[⟨664,6751,6,true,true,61771⟩]⟩]

theorem match168 : passed cols frame160 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 664 1) :=
  (batch columns_checked frame160_checked match168).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨62253,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61802,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62383,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62485,![0,2,3,4,5,1]⟩,⟨62501,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61801,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 19,[⟨665,6754,6,true,true,61811⟩]⟩,
   ⟨.face 25,[⟨666,6757,5,false,false,156⟩]⟩]

theorem match169 : passed cols frame161 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 665 2) :=
  (batch columns_checked frame161_checked match169).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61257,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62486,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61814,![0,1,2,3,4,5]⟩]
        else ![⟨62254,![1,2,3,4,5,0]⟩,⟨61258,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62512,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61813,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 63,[⟨667,6760,4,true,true,287⟩]⟩]

theorem match170 : passed cols frame162 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 667 1) :=
  (batch columns_checked frame162_checked match170).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨62257,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61817,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,2,3,4,5,1]⟩,⟨62505,![0,2,3,4,5,1]⟩,⟨62515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61818,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 25,[⟨668,6762,5,true,false,449009⟩]⟩,
   ⟨.face 27,[⟨669,6765,1,true,true,152⟩]⟩,
   ⟨.face 56,[⟨670,6768,1,true,true,338⟩]⟩]

theorem match171 : passed cols frame163 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 668 3) :=
  (batch columns_checked frame163_checked match171).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62529,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61866,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62390,![1,2,3,4,5,0]⟩,⟨62459,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61865,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 15,[⟨671,6769,6,true,true,61865⟩]⟩]

theorem match172 : passed cols frame164 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 671 1) :=
  (batch columns_checked frame164_checked match172).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62395,![1,2,3,4,5,0]⟩,⟨62464,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62524,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61882,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,1,2,3,5,4]⟩,⟨62534,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61881,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 46,[⟨684,6788,6,false,false,61882⟩]⟩,
   ⟨.face 55,[⟨685,6791,0,true,true,325⟩]⟩]

theorem match174 : passed cols frame165 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 684 2) :=
  (batch columns_checked frame165_checked match174).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![3,4,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62467,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62534,![0,1,2,4,5,3]⟩,⟨62535,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61888,![0,1,2,3,4,5]⟩]
        else ![⟨62263,![1,2,3,4,5,0]⟩,⟨62397,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62526,![0,1,3,4,5,2]⟩,⟨62530,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61887,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 54,[⟨686,6795,0,false,false,464680⟩]⟩]

theorem match175 : passed cols frame166 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 686 1) :=
  (batch columns_checked frame166_checked match175).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![3,5,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62538,![0,1,2,3,4,5]⟩,⟨61898,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62470,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62537,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61897,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 5,[⟨687,6796,6,false,false,61898⟩]⟩,
   ⟨.face 6,[⟨688,6797,4,false,true,425⟩]⟩]

theorem match176 : passed cols frame167 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 687 2) :=
  (batch columns_checked frame167_checked match176).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61902,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62520,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62540,![0,1,2,3,4,5]⟩,⟨61901,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 16,[⟨689,6798,6,true,true,61901⟩]⟩,
   ⟨.face 17,[⟨690,6799,2,false,false,105⟩,⟨691,6800,6,true,true,61901⟩]⟩,
   ⟨.face 18,[⟨692,6801,6,true,true,61901⟩]⟩,
   ⟨.face 30,[⟨693,6804,2,false,false,159⟩]⟩,
   ⟨.face 49,[⟨694,6807,2,false,false,297⟩]⟩,
   ⟨.face 55,[⟨695,6810,6,true,true,61901⟩]⟩]

theorem match177 : passed cols frame168 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 689 7) :=
  (batch columns_checked frame168_checked match177).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![3,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62546,![0,1,2,3,4,5]⟩,⟨61920,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 17,[⟨696,6811,0,false,false,97⟩]⟩,
   ⟨.face 18,[⟨697,6812,0,false,false,109⟩]⟩,
   ⟨.face 20,[⟨698,6813,0,false,false,121⟩]⟩]

theorem match178 : passed cols frame169 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 696 3) :=
  (batch columns_checked frame169_checked match178).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![3,5,7,10,11],
   fun i b => (if b then ![⟨62268,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62480,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62526,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62540,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62546,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61928,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62547,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61927,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 53,[⟨699,6818,6,true,true,61927⟩]⟩]

theorem match179 : passed cols frame170 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 699 1) :=
  (batch columns_checked frame170_checked match179).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![3,7,8,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62420,![1,2,3,4,5,0]⟩,⟨61667,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62534,![0,2,3,4,5,1]⟩,⟨62546,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61962,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61668,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61961,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 38,[⟨704,6829,6,false,false,61962⟩]⟩,
   ⟨.face 52,[⟨705,6832,0,true,true,313⟩]⟩]

theorem match181 : passed cols frame171 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 704 2) :=
  (batch columns_checked frame171_checked match181).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![3,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62490,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62535,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61964,![0,1,2,3,4,5]⟩]
        else ![⟨62274,![1,2,3,4,5,0]⟩,⟨62421,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62547,![0,2,3,4,5,1]⟩,⟨62551,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61963,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 55,[⟨706,6836,0,false,false,486608⟩]⟩,
   ⟨.face 58,[⟨707,6841,6,true,true,61963⟩]⟩]

theorem match182 : passed cols frame172 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 706 2) :=
  (batch columns_checked frame172_checked match182).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61445,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62565,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62016,![0,1,2,3,4,5]⟩]
        else ![⟨62288,![1,2,3,4,5,0]⟩,⟨61446,![1,2,3,4,5,0]⟩,⟨62500,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 63,[⟨708,6844,3,true,true,334⟩]⟩]

theorem match183 : passed cols frame173 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 708 1) :=
  (batch columns_checked frame173_checked match183).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![4,6,8,10,11],
   fun i b => (if b then ![⟨62290,![1,2,3,4,5,0]⟩,⟨62439,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62565,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62028,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62504,![1,2,3,4,5,0]⟩,⟨62531,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62559,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62567,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62027,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 53,[⟨709,6849,6,true,true,62027⟩]⟩,
   ⟨.face 59,[⟨710,6855,3,false,false,504316⟩]⟩]

theorem match184 : passed cols frame174 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 709 2) :=
  (batch columns_checked frame174_checked match184).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![5,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62443,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62537,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62568,![0,1,2,3,4,5]⟩,⟨62044,![0,1,2,3,4,5]⟩]
        else ![⟨62295,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62509,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62043,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 63,[⟨711,6858,4,true,true,287⟩]⟩]

theorem match185 : passed cols frame175 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 711 1) :=
  (batch columns_checked frame175_checked match185).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62446,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62539,![1,2,3,4,5,0]⟩,⟨62556,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62569,![0,1,2,3,4,5]⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨62298,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 19,[⟨712,6861,6,false,false,62052⟩]⟩,
   ⟨.face 63,[⟨713,6864,2,true,true,357⟩]⟩]

theorem match186 : passed cols frame176 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 712 2) :=
  (batch columns_checked frame176_checked match186).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨62306,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61801,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62454,![1,2,3,4,5,0]⟩,⟨61802,![1,2,3,4,5,0]⟩,⟨62549,![1,2,3,4,5,0]⟩,⟨62564,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62077,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 23,[⟨714,6867,6,true,true,62077⟩]⟩]

theorem match187 : passed cols frame177 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 714 1) :=
  (batch columns_checked frame177_checked match187).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61549,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62551,![1,2,3,4,5,0]⟩,⟨62566,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62084,![0,1,2,3,4,5]⟩]
        else ![⟨62309,![1,2,3,4,5,0]⟩,⟨61550,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62569,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 51,[⟨715,6871,6,false,false,62084⟩]⟩]

theorem match188 : passed cols frame178 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 715 1) :=
  (batch columns_checked frame178_checked match188).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section SumComplete740
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumStress740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked740_00
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked740_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch740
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

theorem complete : Covers (List.range 717) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch740

-- cert36 section MultiArith740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete740

/-! Interpret the four determinant blocks of the point 740 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary740 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup740.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup740.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace740.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts740.bindings base B r
  have low' : Trace414.Low (MinorProducts740.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts740.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts740.truth base B r,MinorProducts740.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts740.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace740.sound prod
    (SumBatch740.all SumBatch740.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section MultiEnd740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace740
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith740

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace740
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x6ec470a08,0x688010008) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace740

-- cert36 section Point740Section
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio740Keys
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd740

/-! Qualitative permanence for all 5 signed applications of point 740.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point740Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio740Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace740.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem five :
    keys.length = 5 ∧ keys.Nodup ∧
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
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp
    (WallInput.of_subpattern (k := host) (a := host.1) (n := host.2)
      (fun _ _ => Or.inr rfl) cycles MultiTrace740.required _ h)

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``five, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point740Section

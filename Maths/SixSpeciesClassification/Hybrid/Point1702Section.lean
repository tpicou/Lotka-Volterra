import Maths.SixSpeciesClassification.Hybrid.DualRefute1702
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

-- cert35 section MultiRefute1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1702 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section MultiPrefix1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4125
def cramer : Clauses := (raw.drop 4125).take 197
def walls : Clauses := (raw.drop 4322).take 114
def columns : Clauses := (raw.drop 4436).take 148
def incidence : Clauses := (raw.drop 4584).take 1629
def gains : Clauses := (raw.drop 6213).take 781
def ordered : Clauses := (raw.drop 6994).take 420
def connected : Clauses := (raw.drop 7414).take 1414
def saturation : Clauses := (raw.drop 8828).take 105
def portfolios : Clauses := raw.drop 8933
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 8934 ∧
    weak.length = 4125 ∧
    cramer.length = 197 ∧
    walls.length = 114 ∧
    columns.length = 148 ∧
    incidence.length = 1629 ∧
    gains.length = 781 ∧
    ordered.length = 420 ∧
    connected.length = 1414 ∧
    saturation.length = 105 ∧
    portfolios.length = 1 := by
  have total : raw.length = 8934 := by decide +kernel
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
  refine join 4125 h0 ?_
  refine join 197 h1 ?_
  rw [List.drop_drop]
  refine join 114 h2 ?_
  rw [List.drop_drop]
  refine join 148 h3 ?_
  rw [List.drop_drop]
  refine join 1629 h4 ?_
  rw [List.drop_drop]
  refine join 781 h5 ?_
  rw [List.drop_drop]
  refine join 420 h6 ?_
  rw [List.drop_drop]
  refine join 1414 h7 ?_
  rw [List.drop_drop]
  refine join 105 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section MultiGraph1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1702.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section MultiPortfolio1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1702 excludes subsets of the given
8-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1702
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioOptResident.group .p1702))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioOptResident.key .p1702) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioOptResident.not_saturated .p1702 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioOptResident.key .p1702) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioOptResident.key .p1702) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1702

-- cert35 section MultiTrace1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1702

/-! One group of 8 faces at point 1702. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62581,535422,583305,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 2882,5402,6662,7922,9182,20522,23082,23102,2962,5482,6742,8002,9262,20602,25642,26902,23322,28362,23362,28402,3322,5842,
    7102,8362,9622,41122,43642,3362,5882,7142,8402,9662,41162,43682,23642,28682,51362,53882,3502,6022,7282,8542,9802,21142,
    26182,27442,41302,43822,61462,41322,43842,61482,3562,6082,7342,8602,9862,21202,26242,27502,41362,43882,61522,3642,6162,7422,
    21282,26322,27582,41442,61602,363,1623,2883,4143,5403,6663,7923,9183,10443,11703,12963,14223,15483,16743,18003,19263,20523,
    21783,24303,25563,26823,345604,345605,345606,266224,266225,266226,186844,186845,186846,107464,107465,107466,28084,28085,28088,29343,30603,31863,
    33123,34383,35643,36903,38163,39423,40683,41943,43203,44463,45723,46983,48243,49503,50763,52023,53283,54543,55803,57063,58323,59583,
    60843,62103,63363,64623,65883,67143,68403,69663,70923,72183,73443,74703,75963,77223,78483,369,443,1703,2963,4223,5483,6743,
    8003,9263,10523,11783,13043,14303,15563,16823,18083,19343,20603,21863,23123,24383,25643,26903,29423,30683,31943,33203,34463,35723,
    36983,38243,39503,40763,42023,43283,44543,45803,47063,48323,49583,50843,52103,53363,54623,55883,57143,58403,59663,60923,62183,63443,
    64703,383484,383485,383486,304104,304105,304106,224724,224725,224726,145344,145345,145346,65964,65965,65967,67223,68483,69743,71003,72263,73523,
    74783,76043,77303,78563,449,803,2063,3323,4583,5843,7103,8363,9623,10883,12143,13403,14663,15923,17183,18443,19703,20963,
    22223,23483,24743,26003,27263,28523,29783,31043,32303,33563,34823,36083,37343,38603,39863,41123,42383,43643,44903,46163,47423,48683,
    49943,52463,371244,371245,371246,291864,291865,291866,212484,212485,212486,133104,133105,133106,53724,53726,53727,54983,56243,57503,58763,60023,
    61283,62543,63803,65063,66323,67583,68843,70103,71363,72623,73883,75143,76403,77663,78923,809,843,2103,3363,4623,5883,7143,
    8403,9663,10923,12183,13443,14703,15963,17223,18483,19743,21003,22263,23523,341044,341045,341046,261664,261665,261666,182284,182285,182286,
    102904,24783,26043,27303,28563,29823,31083,32343,33603,34863,36123,37383,38643,39903,41163,42423,43683,44943,46203,47463,48723,49983,
    51243,52503,55023,56283,57543,58803,60063,61323,62583,63843,381364,381365,381366,301984,301985,301986,222604,222605,222606,143224,65103,66363,
    67623,68883,70143,71403,72663,73923,75183,76443,77703,78963,849,983,2243,3503,4763,6023,7283,8543,9803,11063,12323,13583,
    14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,28703,29963,31223,32483,33743,35003,36263,37523,38783,40043,41303,
    42563,43823,45083,46343,47603,48863,50123,51383,368904,368905,368906,289524,289525,289526,210144,210145,210146,130764,130765,130766,51384,51386,
    51387,51388,52643,53903,55163,56423,57683,58943,60203,61463,63983,65243,66503,67763,69023,70283,71543,389064,389065,389066,309684,309685,
    309686,230304,230305,230306,150924,150925,150926,71544,71546,71547,72803,74063,75323,76583,77843,79103,989,1003,2263,3523,4783,6043,
    7303,8563,9823,11083,12343,13603,14863,16123,17383,18643,19903,21163,22423,23683,24943,26203,27463,28723,29983,31243,32503,33763,
    35023,36283,37543,38803,40063,41323,42583,43843,45103,46363,47623,48883,50143,51403,52663,53923,55183,56443,57703,58963,60223,61483,
    62743,65263,384044,384045,384046,304664,304665,304666,225284,225285,225286,145904,145905,145906,66524,66525,66528,67783,69043,70303,71563,72823,
    74083,75343,76603,77863,79123,1009,1043,2303,3563,4823,6083,7343,8603,9863,11123,12383,13643,14903,16163,17423,18683,19943,
    21203,22463,23723,24983,26243,27503,28763,30023,31283,32543,33803,35063,36323,37583,38843,40103,41363,42623,43883,45143,46403,47663,
    48923,50183,51443,52703,53963,55223,56483,57743,59003,60263,61523,380304,380305,380306,300924,300925,300926,221544,221545,221546,142164,142165,
    142166,62784,62785,62786,62787,62788,64043,65303,67823,69083,70343,71603,72863,74123,75383,76643,77903,79163,1049,1123,2383,3643,
    4903,6163,7423,8683,9943,11203,12463,13723,14983,16243,17503,18763,20023,21283,22543,23803,341324,341325,341326,261944,261945,261946,
    182564,182565,182566,103184,25063,26323,27583,28843,30103,31363,32623,33883,35143,36403,37663,38923,40183,41443,42703,43963,45223,46483,
    47743,49003,50263,51523,52783,54043,55303,56563,57823,59083,60343,61603,62863,64123,381644,381645,381646,302264,302265,302266,222884,222885,
    222886,143504,143505,143506,64124,65383,66643,67903,69163,70423,72943,74203,75463,76723,77983,79243,1129,53,1313,3833,5093,6353,
    7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,29033,30293,31553,32813,34073,
    35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,56753,58013,59273,60533,61793,
    63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,93,1353,2613,3873,6393,7653,8913,10173,
    11433,12693,13953,15213,16473,17733,18993,20253,21513,22773,24033,25293,26553,27813,29073,30333,31593,32853,34113,35373,36633,37893,
    39153,40413,41673,42933,44193,45453,46713,47973,49233,50493,51753,53013,54273,55533,56793,58053,59313,60573,61833,63093,64353,65613,
    66873,68133,69393,70653,71913,73173,74433,75693,76953,78213,99,113,1373,2633,3893,5153,7673,8933,10193,11453,12713,13973,
    15233,16493,17753,19013,20273,21533,22793,24053,25313,26573,27833,29093,30353,31613,32873,34133,35393,36653,37913,39173,40433,41693,
    42953,44213,45473,46733,47993,49253,50513,51773,53033,54293,55553,56813,58073,59333,60593,61853,63113,64373,65633,66893,68153,69413,
    70673,71933,73193,74453,75713,76973,78233,119,133,1393,2653,3913,5173,6433,8953,10213,11473,12733,13993,15253,16513,17773,
    19033,20293,21553,22813,24073,25333,26593,27853,29113,30373,31633,32893,34153,35413,36673,37933,39193,40453,41713,42973,44233,45493,
    46753,48013,49273,50533,51793,53053,54313,55573,56833,58093,59353,60613,61873,63133,64393,65653,66913,68173,69433,70693,71953,73213,
    74473,75733,76993,78253,139,153,1413,2673,3933,5193,6453,7713,10233,11493,12753,14013,15273,16533,17793,19053,20313,21573,
    22833,24093,25353,26613,27873,29133,30393,31653,32913,34173,35433,36693,37953,39213,40473,41733,42993,44253,45513,46773,48033,49293,
    50553,51813,53073,54333,55593,56853,58113,59373,60633,61893,63153,64413,65673,66933,68193,69453,70713,71973,73233,74493,75753,77013,
    78273,159,333,1593,2853,4113,5373,6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,
    26793,28053,29313,30573,31833,33093,34353,35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,
    54513,55773,57033,58293,59553,60813,62073,63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,413,
    1673,2933,4193,5453,6713,7973,9233,10493,11753,13013,14273,15533,16793,18053,19313,20573,21833,23093,24353,26873,28133,29393,
    30653,31913,33173,34433,35693,36953,38213,39473,40733,41993,43253,44513,45773,47033,48293,49553,50813,52073,53333,54593,55853,57113,
    58373,59633,60893,62153,63413,64673,65933,67193,68453,69713,70973,72233,73493,74753,76013,77273,78533,419,433,1693,2953,4213,
    5473,6733,7993,9253,10513,11773,13033,14293,15553,16813,18073,19333,20593,21853,23113,24373,25633,28153,29413,30673,31933,33193,
    34453,35713,36973,38233,39493,40753,42013,43273,44533,45793,47053,48313,49573,50833,52093,53353,54613,55873,57133,58393,59653,60913,
    62173,63433,64693,65953,67213,68473,69733,70993,72253,73513,74773,76033,77293,78553,439,653,1913,3173,4433,5693,6953,8213,
    9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,33413,34673,35933,
    37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,62393,63653,64913,
    66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,78773,659,693,1953,3213,4473,5733,6993,8253,9513,10773,12033,
    13293,14553,15813,17073,18333,19593,20853,22113,23373,24633,25893,27153,28413,29673,30933,32193,33453,34713,35973,37233,38493,39753,
    41013,42273,44793,46053,47313,48573,49833,51093,52353,53613,54873,56133,57393,58653,59913,61173,62433,63693,64953,66213,67473,68733,
    69993,71253,72513,73773,75033,76293,77553,78813,699,973,2233,3493,4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,
    17353,18613,19873,21133,22393,23653,24913,26173,27433,28693,29953,31213,32473,33733,34993,36253,37513,38773,40033,41293,42553,43813,
    45073,46333,47593,48853,50113,51373,52633,53893,55153,56413,57673,58933,60193,62713,63973,65233,66493,67753,69013,70273,71533,72793,
    74053,75313,76573,77833,79093,979 ]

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

theorem portfolio_checked : MultiPortfolio1702.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x7a7ca1404,0x126800004) t arithmetic) :
    WallInput.Required (0x7a7ca1404,0x126800004) :=
  MultiPortfolio1702.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section MultiCramer1702
-- Generated by generate.py from the portfolio core at 1702 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1702
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x7a7ca1404,0x126800004)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x8c78be42d20591b38a480cd19143f9479d409064d746be1e8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92abc2490509923c3148957891cca04825e7915d0f47b656929a9848f3df922b0748844e91bb764814bd90dc5447359b92920348eb4a922272487bb991b2e1480c28914350479c978ff49d464de492896e48e2b59219dd48732491aa4c4803938bffef425936913abb47940290cb2a4724718fec0846454f8f7c7745d5be
          else
            0x929bea48f531922c594885a091bcc848160f914d3747a67e906e1546c75c92c62a491f7192bd954916dc924e0448a74b8ca3a742fcee92b500490e4792456f489eb691d5de482f258c2b814284c892ac6b4905b2923cda4896218c927d42ebc491cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb8c1a5742739e91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd473644906d6c46c6b39292ac48ebf392231b487c62
        else
          if p < 3 then
            0x92b6fb49104292476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e2915f0a47b85192a52848fe6f923597488ede91c606481f4d90e6e447402b92c6d349201a92be3e491785924ead48a7f48ca45042fd9792b5a9490ef0924618489f5f91d687482fce92a47f48fdc69234ee488e3591c55d481ea49155cc47af13
          else
            0x923ce748962e91cd5648269d8c22f9427c40915dc547b70c929b4e48f495922bbd4885048c816042daa791bc2c4815738c11cf426b168667723cc0b990dd0a4736519292b948ec00922328487c6f91b397480cde8c093a426281914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef8ca64b42ff9292b7a44910eb92481348a15a91d8824831c992c82549216c92bf904918d7924fff48a946
      else
        if p < 6 then
          if p < 5 then
            0x92c7894920d092bef449183b924f6348a8aa8ca50642fe4d92adca490711923e3948978091cea84827ef92c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b5929bf748f53e922c664885ad91bcd548161c90ddb34736fa92c637491f7e92bda24916e9924e1148a7588ca3b442fcfb92b50d490e5492457c489ec38c9b1f42f46691d5eb482f328c2b8e4284d58681313cda7892ac784905bf
          else
            0x92b5c3490f0a924632489f7991d6a1482fe88c2c4442858b92ad2e490675923d9d4896e48c934042ec8791ce0c482753915e7b47b7c292a49948fde0923508488e4f91c577481ebe8c1b1a4274619155e647af2d90e655473f9c929c0448f54b922c734885ba91bce2481629914d5147a69890ddc0473707906e2f46c77692ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d6
        else
          if p < 7 then
            0x8c2d964286dd8683393cdc8092ae804907c7923eef48983691cf5e4828a58c2501427e48915fcd47b91492c7964920dd92bf01491848924f7048a8b78ca51342fe5a92b66c490fb39246db48a0228c9c7e42f5c591d74a4830918c2ced4286348682903cdbd792add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe899235b1488ef88c8b5442e49b91c620481f678c1bc342750a8671663ccaad90e6fe47404592c6ed49203492be5849179f924ec748a80e8ca46a42fdb1
          else
            0x92b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892a54f48fe969235be488f0591c62d481f7490e70b47405292ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be49110592482d48a17491d89c4831e38c2e3f42878692c83f49218692bfaa4918f192501948a9608ca5bc42ff0392b71549105c92478448a0cb8c9d2742f66e91d7f348313a
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x91d8b64831fd92c8594921a092bfc449190b92503348a97a8ca5d642ff1d92ae9a4907e1923f0948985091cf784828bf92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa168ca67242ffb992b7cb49111292483a48a18191d8a94831f092c84c49219392bfb74918fe92502648a96d92b72249106992479148a0d891d80048314792ae8d4907d4923efc48984391cf6b4828b2915fda47b92192c7a34920ea92bf0e491855924f7d48a8c4
          else
            0x9292ba48ec01922329487c7091b398480cdf914407479d4e9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc8ca72843006f92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e
        else
          if p < 11 then
            0x9234fc488e4391c56b481eb29155da47af21929bf848f53f922c674885ae91bcd648161d914d4547a68c906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec491d5ec482f338c2b8f4284d692ac794905c0923ce848962f91cd5748269e915dc647b70d92a3e448fd2b923453488d9a91c4c2481e098c1a654273ac91553147ae7890e5a0473ee7929b4f48f496922bbe48850591bc2d481574914c9c47a5e390dd0b473652906d7a46c6c1
          else
            0x91d8904831d792c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92ae744907bb923ee348982a91cf52482899915fc147b90892c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a01691d73e48308592adcb490712923e3a48978191cea94827f0915f1847b85f92a53648fe7d9235a5488eec91c614481f5b90e6f247403992c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc92a48d48fdd4
      else
        if p < 14 then
          if p < 13 then
            0x92a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f92b5c4490f0b924633489f7a8c9bd642f51d91d6a2482fe98681e83cdb2f92a49a48fde1923509488e508c8aac42e3f391c578481ebf9155e747af2e929c0548f54c922c744885bb914d5247a69985f8983c51df906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa692c8dc49222392c04749198e9250b648a9fd92b7b24910f992482148a168
          else
            0x92c05449199b9250c348aa0a92b7bf49110692482e48a1758c9dd142f71891d89d4831e48683e33cdd2a92c84049218792bfab4918f292501a48a9618ca5bd42ff0492b71649105d92478548a0cc91d7f448313b8c2d974286de92ae814907c8923ef04898378c949342edda91cf5f4828a6915fce47b91592c7974920de92bf02491849924f7148a8b892b66d490fb49246dc48a0238c9c7f42f5c691d74b4830928682913cdbd892add849071f923e4748978e915f2547b86c860a6b3c63b2
        else
          if p < 15 then
            0x91cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c84d49219492bfb84918ff92502748a96e8ca5ca42ff1192b72349106a92479248a0d991d80148314892c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a0308c9c8c42f5d391d75848309f86829e3cdbe592a55048fe979235bf488f0691c62e481f7591569d47afe492ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e9492230
          else
            0x92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b59250dd48aa2492b7d949112092484848a18f8c9deb42f73291d8b74831fe8683fd3cdd4492c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a489851
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x8671683ccaaf90e70047404792c6ef49203692be5a4917a1924ec948a8108ca46c42fdb392b5c5490f0c924634489f7b91d6a3482fea8c2c4642858d92ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde292350a488e5191c579481ec08c1b1c4274639155e847af2f90e657473f9e929c0648f54d922c754885bc91bce448162b914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a
          else
            0x92501b48a9628ca5be42ff0592b71749105e92478648a0cd8c9d2942f67091d7f548313c8c2d984286df86833b3cdc8292ae824907c9923ef148983891cf604828a78c2503427e4a915fcf47b91692c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a0248c9c8042f5c791d74c4830938c2cef4286368682923cdbd992add9490720923e4848978f91ceb74827fe915f2647b86d92a54448fe8b9235b3488efa8c8b5642e49d91c622481f698c1bc542750c
        else
          if p < 19 then
            0x923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b915f3347b87a92a55148fe989235c0488f0791c62f481f7690e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a17691d89e4831e58c2e4142878892c84149218892bfac4918f3
          else
            0x92518748aace8ca72a43007192c90449224b92c06f4919b69250de48aa2592b7da49112192484948a19091d8b84831ff92c85b4921a292bfc649190d92503548a97c8ca5d842ff1f92ae9c4907e3923f0b48985291cf7a4828c192ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18391d8ab4831f292c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6
      else
        if p < 22 then
          if p < 21 then
            0x9246eb48a0328c9c8e42f5d591d75a4830a18682a03cdbe792ade749072e923e5648979d915f3447b87b860a7a3c63c192a55248fe999235c1488f0891c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae892ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c92ca5649239d92c9ad4922f492c118491a5f
          else
            0x91cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa1992b7ce49111592483d48a1848c9de042f72791d8ac4831f38683f23cdd3992c84f49219692bfba49190192502948a9708ca5cc42ff1392b72549106c92479448a0db91d80348314a8c2da64286ed92ae904907d7923eff4898468c94a242ede991cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc3
        else
          if p < 23 then
            0x92c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d8c2e694287b092ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa2692b7db49112292484a48a1918c9ded42f73491d8b94832008683ff3cdd4692c85c4921a392bfc749190e92503648a97d8ca5d942ff2092b7324910799247a148a0e88c9d4442f68b91d8104831578c2db34286fa8683563cdc9d92ae9d4907e4923f0c489853
          else
            0x92518948aad08ca72c43007392c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a1928c9dee42f73591d8ba4832018684003cdd4792c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c912492259
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa348ca69042ffd792b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a61
          else
            0x8c092d865ed03c4886369e294113c13b696435bf0779bb638a4ae984a08c6df7188c9a6942841f86807b42eb1b427b8a3cd12d8bb2b236b73f42d9f18c11198b31f73636848c7815865e2741f23a8044398a4a408655928b905e3c3f48803ba48b20cd8576707fcc13307afd409af235463829f17e3a810434d6a778d30392ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb
        else
          if p < 27 then
            0x8c2e258683c842fee98c9d0d4286c386831f42edbf427e2e3cd3d18bb55636b9e38ca4f98c9c6442861a8c93cf8c243e8679e18bb4ad36b93a8c8b3a4274f086714c4195ce7fe7cd42f5023cdb1442e3d84274473cc9ea8bab6f36affc8c81fc8c126b86680e8ba2da8ac3b835c8453cda6b427c333cd1d68bb35b8608fe805ea18c89e83cc94142040d86006936af5341947c3bea1f363fc27a3c1e42da9a8c11c286676541fb7836a6be8b32a08588437a3389411c568518b235c79c2a72e2
          else
            0x3beb8b7fe7e78c9bd53cdb2e8c23af8679523c630836b8ab8c8aab3cca044204d086012c36b0168b3bf885919b7fe73e30962842db5d8c128586682841fc3b85f89736a781418caa3be24d411d1985197535c85f741a5e42f70a8c2e323cdd1c42ed238c244b42fda48c9bc842857e8681da8c9333867945420d58805f5742db508c12783cc162418c9d86789c8bb3683c6252805eae8b32ad7fddf38c78cb3cb82441f2f085ef4c369e36857fbb7fd55e3084488a4af63af9e07ef63c8c9db6
      else
        if p < 30 then
          if p < 29 then
            0x3c5129804d853be198308cde411c6435c7aa2a72f08c78cc3cb8258b99aa85ef4d8044f03b697235bf1579bb713af9e12fa5278ca68c42f73e8c2e663cdd5042ffc642f7318c2e598c94ac427e62867abe8ca71b8c9ddd8683ef8ca5c942f67b8c2da33cdc8d42ede6427e553cd3f88bb57d36ba0a42fe6742f5d28c2cfa3cdbe48c93f68c2465867a088bb4d442e4a88c1bd03ccaba4195f57fe7f48683e28c94923cd3eb420eb7860b1336b9fd42ed308c24588679fb420e0e36b9548b3ca1
          else
            0x4274623cca0586012d8056d042db5e41fc3c8ac3d38519768ca7028ca65942f70b42877a3cdd1d8c9d1b4286d186832d42edcd427e3c3cd3df8bb56436b9f142fe4e42f5b98c2ce13cdbcb42ed243cd336420e028060018c8b484274fe4195dc7fe7db42fda58c9bc98c2c388681db42e3e63cc9f88bab7d36b00a42db513cc16341fc2f804e2e8ac3c642f46786813242ebd286789d420cb03c625336b7f63cc94f42041b86007736af6141948a3bea2d363fd07a3c2c8c81613cc0ba8ba23f
        else
          if p < 31 then
            0x420d673c630a36b8ad42e3f48670bf8bab8b3c5a758056d13beae43640877a3ce342db5f86682a41fc3d85f89936a7833be24f308d958ac3d43b72be7f6f1a42f73f4287ae3cdd5142ffc78c2e5a8ca5d78c9d424286f88c94ad8c251c867abf8bb58b36ba1842f67c3cdc8e42fe688c2cfb42e4a94275183ccabb4205878ca6664287873cdc81427e493cd3ec8bb571860b148060b742fe5b8c2cee42ed31420e0f8c8b5542750b3ccaae8bac338057794195e93beb8c3096d242fdb28c2c45
          else
            if p < 32 then
              0x42fe6a8c2cfd8c93f98bb4d78c8b6442751a3ccabd8bac423c5b2c8057888b3cb185925443008b8c9df94287af86840b42ffc842f7338c2e5b3cdd4542edf58c251d8ca71d42ffbb8c9ddf8c2e4e8683f142ff128c9d364286ec8683488c94a1867ab3420ec68060c542fe6942f5d48c2cfc3cdbe68c93f8867a0a8bb4d636b9638c8b634275198671758b3cb042f7198683e4867aa68bb5723c645c8060b842ed328679fd420e10860a6c36b9564195ea3641308c9bd73cdb3042ec89867954
            else
              0x8ca6918c9dfc4287b243008042f7423cdd5442ffca8c2e5d42ff2142f68c8c2db43cdc9e8c94b08c251f867ac28bb58e3cdd5342ffc98c2e5c42edf68c251e867ac1420ed436ba1a42ffbc8c2e4f8c9d373cdc908c2511867ab43c646a36ba0d

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62580 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62580 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1702

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1702 (table)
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section WallGroup1702
-- Generated by generate.py from 1702 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1702

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1702
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1702 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4323 through 4341.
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
   ⟨32,[(865,false),(60504,false)]⟩,
   ⟨33,[(866,false),(60504,false)]⟩,
   ⟨34,[(867,false),(60504,false)]⟩,
   ⟨35,[(868,false),(60504,false)]⟩,
   ⟨36,[(869,false),(60504,false)]⟩,
   ⟨37,[(870,false),(60504,false)]⟩,
   ⟨38,[(871,false),(60504,false)]⟩,
   ⟨39,[(872,false),(60504,false)]⟩,
   ⟨40,[(873,false),(60504,false)]⟩,
   ⟨42,[(875,false),(60504,false)]⟩,
   ⟨43,[(876,false),(60504,false)]⟩,
   ⟨44,[(877,false),(60504,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4342 through 4356.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60517,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨4,[(837,false),(60517,false)]⟩,
   ⟨5,[(838,false),(60517,false)]⟩,
   ⟨6,[(839,false),(60517,false)]⟩,
   ⟨7,[(840,false),(60517,false)]⟩,
   ⟨19,[(852,false),(60517,false)]⟩,
   ⟨20,[(853,false),(60517,false)]⟩,
   ⟨21,[(854,false),(60517,false)]⟩,
   ⟨22,[(855,false),(60517,false)]⟩,
   ⟨23,[(856,false),(60517,false)]⟩,
   ⟨34,[(867,false),(60517,false)]⟩,
   ⟨48,[(881,false),(60517,false)]⟩,
   ⟨49,[(882,false),(60517,false)]⟩,
   ⟨50,[(883,false),(60517,false)]⟩,
   ⟨51,[(884,false),(60517,false)]⟩,
   ⟨53,[(886,false),(60517,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4357 through 4364.
def bundle2 : Bundle :=
  ⟨(![0,1,2,5,11],true,4), ⟨60534,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨9,[(842,false),(60534,false),(62137,false)]⟩,
   ⟨11,[(844,false),(60534,false),(62137,false)]⟩,
   ⟨40,[(873,false),(60534,false),(62137,false)]⟩,
   ⟨41,[(874,false),(60534,false),(62137,false)]⟩,
   ⟨42,[(875,false),(60534,false),(62137,false)]⟩,
   ⟨43,[(876,false),(60534,false),(62137,false)]⟩,
   ⟨44,[(877,false),(60534,false),(62137,false)]⟩,
   ⟨46,[(879,false),(60534,false),(62137,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4365 through 4365.
def bundle3 : Bundle :=
  ⟨(![0,2,4,5,7],true,3), ⟨60780,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨51,[(884,false),(60780,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4366 through 4366.
def bundle4 : Bundle :=
  ⟨(![0,2,5,7,10],true,3), ⟨60810,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨51,[(884,false),(60810,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4367 through 4368.
def bundle5 : Bundle :=
  ⟨(![0,2,7,9,10],true,5), ⟨60828,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨62148,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62246,![0,1,3,4,5,2]⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨27,[(860,false),(60828,false)]⟩,
   ⟨31,[(864,false),(60828,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4369 through 4399.
def bundle6 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61130,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨2,[(835,false),(61130,false)]⟩,
   ⟨4,[(837,false),(61130,false)]⟩,
   ⟨6,[(839,false),(61130,false)]⟩,
   ⟨8,[(841,false),(61130,false)]⟩,
   ⟨10,[(843,false),(61130,false)]⟩,
   ⟨12,[(845,false),(61130,false)]⟩,
   ⟨14,[(847,false),(61130,false)]⟩,
   ⟨16,[(849,false),(61130,false)]⟩,
   ⟨18,[(851,false),(61130,false)]⟩,
   ⟨20,[(853,false),(61130,false)]⟩,
   ⟨22,[(855,false),(61130,false)]⟩,
   ⟨24,[(857,false),(61130,false)]⟩,
   ⟨26,[(859,false),(61130,false)]⟩,
   ⟨28,[(861,false),(61130,false)]⟩,
   ⟨30,[(863,false),(61130,false)]⟩,
   ⟨32,[(865,false),(61130,false)]⟩,
   ⟨34,[(867,false),(61130,false)]⟩,
   ⟨36,[(869,false),(61130,false)]⟩,
   ⟨38,[(871,false),(61130,false)]⟩,
   ⟨40,[(873,false),(61130,false)]⟩,
   ⟨42,[(875,false),(61130,false)]⟩,
   ⟨44,[(877,false),(61130,false)]⟩,
   ⟨46,[(879,false),(61130,false)]⟩,
   ⟨48,[(881,false),(61130,false)]⟩,
   ⟨50,[(883,false),(61130,false)]⟩,
   ⟨52,[(885,false),(61130,false)]⟩,
   ⟨54,[(887,false),(61130,false)]⟩,
   ⟨56,[(889,false),(61130,false)]⟩,
   ⟨58,[(891,false),(61130,false)]⟩,
   ⟨60,[(893,false),(61130,false)]⟩,
   ⟨62,[(895,false),(61130,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4400 through 4406.
def bundle7 : Bundle :=
  ⟨(![1,2,5,6,10],false,3), ⟨61223,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨2,[(835,false),(61223,false)]⟩,
   ⟨3,[(836,false),(61223,false)]⟩,
   ⟨16,[(849,false),(61223,false)]⟩,
   ⟨18,[(851,false),(61223,false)]⟩,
   ⟨19,[(852,false),(61223,false)]⟩,
   ⟨51,[(884,false),(61223,false)]⟩,
   ⟨53,[(886,false),(61223,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4407 through 4408.
def bundle8 : Bundle :=
  ⟨(![1,3,4,6,10],false,2), ⟨61303,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62344,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61301,![0,1,2,3,4,5]⟩]⟩

def rows8 : List Row :=
  [⟨49,[(882,false),(61303,false),(62344,false),(61301,true)]⟩,
   ⟨57,[(890,false),(61303,false),(62344,false),(61301,true)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4409 through 4409.
def bundle9 : Bundle :=
  ⟨(![1,3,4,6,11],false,2), ⟨61305,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62414,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61302,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨49,[(882,false),(61305,false),(61302,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4410 through 4411.
def bundle10 : Bundle :=
  ⟨(![1,3,6,7,10],false,2), ⟨61363,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62362,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61361,![0,1,2,3,4,5]⟩]⟩

def rows10 : List Row :=
  [⟨49,[(882,false),(61363,false),(62362,false),(61361,true)]⟩,
   ⟨57,[(890,false),(61363,false),(62362,false),(61361,true)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4412 through 4412.
def bundle11 : Bundle :=
  ⟨(![1,3,6,7,11],false,2), ⟨61365,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62363,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61362,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨49,[(882,false),(61365,false),(62363,false),(61362,true)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4413 through 4414.
def bundle12 : Bundle :=
  ⟨(![2,3,4,5,7],true,0), ⟨61540,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨50,[(883,false),(61540,false)]⟩,
   ⟨54,[(887,false),(61540,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4415 through 4433.
def bundle13 : Bundle :=
  ⟨(![2,5,6,7,10],true,3), ⟨61754,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨4,[(837,false),(61754,false)]⟩,
   ⟨5,[(838,false),(61754,false)]⟩,
   ⟨6,[(839,false),(61754,false)]⟩,
   ⟨7,[(840,false),(61754,false)]⟩,
   ⟨17,[(850,false),(61754,false)]⟩,
   ⟨20,[(853,false),(61754,false)]⟩,
   ⟨21,[(854,false),(61754,false)]⟩,
   ⟨22,[(855,false),(61754,false)]⟩,
   ⟨23,[(856,false),(61754,false)]⟩,
   ⟨32,[(865,false),(61754,false)]⟩,
   ⟨36,[(869,false),(61754,false)]⟩,
   ⟨37,[(870,false),(61754,false)]⟩,
   ⟨38,[(871,false),(61754,false)]⟩,
   ⟨39,[(872,false),(61754,false)]⟩,
   ⟨49,[(882,false),(61754,false)]⟩,
   ⟨50,[(883,false),(61754,false)]⟩,
   ⟨51,[(884,false),(61754,false)]⟩,
   ⟨52,[(885,false),(61754,false)]⟩,
   ⟨54,[(887,false),(61754,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4434 through 4436.
def bundle14 : Bundle :=
  ⟨(![2,6,7,9,10],false,5), ⟨61793,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨62402,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62499,![0,2,3,4,5,1]⟩,⟨62516,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨26,[(859,false),(61793,false)]⟩,
   ⟨27,[(860,false),(61793,false)]⟩,
   ⟨30,[(863,false),(61793,false)]⟩]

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1702

-- cert35 section WallGroups1702
-- Generated by generate.py from 1702 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1702

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1702
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1702 (key table)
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
  rw [MinorLinks.extend,MinorDictionary1702.free] at h
  exact active s h

theorem rows_length : rows.length = 114 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1702

-- cert35 section MinorProducts1702
-- Generated by generate.py from 1702 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,080 product atoms used by the optional
point-1702 core. A second packed table selects 1,089 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1702
open Maths.Counterexample
open MinorDictionary1702 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 106462 then
    if x < 95924 then
      if x < 78790 then
        if x < 65664 then
          0x1007ff2b0f31d10071000000001006ef31800001006d0000f2b61006a0000ed4010039f2aded4010038f2aded3f100360000ec5a10035f317ec59100320000ed320ff9cf2aeed310ff9bf2ac00000fe6c0000f3090fe6b0000ece30fe68f2afece40fe67f2aeece40fe5ff2ac00000f8b40000f2e00f8b30000ec940f8b0f2afec930f8aff2adec760f6140000ec750f6130000ec720f5c5f2adec710f5c2f2b9ec560f4fd0000ec560f4fcf2b9ec550f4fb0000ec550f4d4f2b0ec560f4d30000ec570f4d1f2adec580f4ce
        else
          0xf3e012b2cf2ab000012b2b0000ecb512b28f384ecb612b27f2ca000012b240000f3a412b230000ef9312a60f2abef9412a5f0000ecaf12a5cf384ecb012a5bf2ac000012a180000f3de12a170000ef7512a14f2afef7612a13f2caeee0128380000eedf128370000f38d1263df2ca00001263a0000000012204f2b9f39d12203f2adeed611e480000eed511e47f2b0eeca11ded0000eec911dea0000ee8411d38f2aeee8311d370000ed85105b4f2aeed86105b3f2abed8d1054d0000ed8d1054cf2abed8e1054bf317f2b710080
      else
        if x < 92134 then
          0xee6d167e4f385ee6e167e3f2aef12214bbd0000f12114bbaf2adf13c14a980000f13b14a97f317ef4514a940000ef4614a930000000014998f2b9f421149970000f07513eacf2aef07613eab0000f09113dbdf2adf09213dba0000eee113db9f317eee213db60000f024136f5f2acf023136f2f2aff006136f10000f005136eef2abf022136bd0000f021136baf384ed17136b90000ed18136b60000f3fa1366df2ac00001366af2aff000136690000efff136660000f3f7134f9f2ac0000134f60000ef3c133c9f2caef3b133c6
        else
          0x1b6f2b0176b300c40000176b00244f2af176af00fb0000175bc027bf2ad175bb012a0000175b802aaf2ac175b7025700001758d00d700001758c0257f2ad1758b00d7f2ad1758a025100001758900d10000175880251f2ad1758700d1f2ad1758600c40000175500244f2ac1754f01970000174cd0017f2ad174ca01910000174c90011f2ad174c6019600001749d0016f2ac1749a01900000174990010f2ac1749601840000174910004f2ac1748ef2adf240167f00000f23f167eff2cbf121167ec0000f122167ebf317f006167e6
    else
      if x < 100056 then
        if x < 99115 then
          0x12300001832802a3f2b71832702430000182c900c30000182c80243f2b7182c700c3f2b7182c600c20000182c00242f2b4182bf012a00001814402aaf2b818143012400001814002a4f2b81813f0123f2b61812802a300001812702a8000018125012800001812402a8f2b3181230128f2b31812202a20000181210122f2b31811e01e80000180250068f2b31802201e200001802101e2f2b31801f0062f2b31801e01b6f2b4178f500360000178f20244f2b2178f100c40000178ee01ec000017705006cf2b01770200360000176b4
        else
          0x2810000186d7027bf2bc186d500fb0000186d2027f00001867900fff2ba18676027900001867500f9f2ba1867200d00000186480250f2ac1864700ca000018644024af2ac1864300c40000186400244f2ac1863f0096f2b9183e002160000183df0090f2b9183dc02100000183db01f8f2b9183cd0078f2b9183cc00780000183ca0072f2b9183c801f20000183c7006cf2b9183c401ec0000183c30066f2b9183c001e60000183bf0042f2b9183a801c20000183a70036f2b9183a001b600001839f012900001832c02a9f2b71832b
      else
        if x < 100803 then
          0xe9f2bd189c2012ff2bb189c002af0000189bf00e30000189bc0263f2bd189bb00e3f2bd189ba0129f2bb189b802a90000189b700dd0000189b4025df2bd189b300ddf2bd189b20123f2bb189b002a30000189af02570000189ad00d7f2bd189aa00d10000189a80251f2bd189a7024b0000189a500cbf2bd189a200f9f2bb18994027900001899300d5f2bb1898c025500001898b00cff2bb18988024f00001898700c9f2bb18984024900001898300c3f2bb18980024300001897f01b60000188b10036f2b9188ae0101f2bc186d8
        else
          0x218000019f650098f2c419f6200cbf2c118f6c02aa000018f69012af2b018f6600e3f2b918ef40263000018ef300e2000018ef00262f2b018eef0023f2b918db401a2000018db10022f2b018dae01d4f2c018c6d0054000018c6a01cef2c018c69004e000018c6601bcf2c018c55003c000018c5202870000189dd0107f2bd189da02810000189d901010000189d80281f2bd189d70101f2bd189d6027b0000189d500fb0000189d4027bf2bd189d300fbf2bd189d202750000189d100f5f2bd189ce00e90000189c40269f2bd189c3
  else
    if x < 121392 then
      if x < 107776 then
        if x < 107394 then
          0x1ec00001a345006cf2c11a34201e600001a3410066f2c11a33e003600001a2e401b6f2c11a2e30035f2bd1a2e001b500001a2df015300001a26802d3f2c81a267015800001a26402d8f2c51a26300f300001a2080273f2c81a20700f200001a2000272f2c51a1ff02d800001a0650158f2c41a06202d200001a061015200001a06002d2f2c41a05f0152f2c41a05e02aaf2b81a025012a00001a02202a4f2b81a021012400001a01e027bf2bc19fe500fb000019fe20275f2bc19fe100f5f2bc19fe00275000019fdf00f5000019fde
        else
          0x18600001a4ff0165f2c91a47c02e500001a47b017000001a47802f0f2c61a4770153f2c91a46802d300001a46702d800001a4650158f2c61a46202d200001a4610152f2c61a45e0129f2c91a44c02a900001a44b02a3f2c91a4490123f2c91a44802a300001a44702a800001a445012800001a44402a8f2c61a4430128f2c61a44202a200001a441012200001a44002a2f2c61a43f0122f2c61a43e00fbf2bd1a404027b00001a40300f5f2bd1a400027500001a3ff00c5f2bd1a3c0024500001a3bf021c00001a385009cf2c11a382
      else
        if x < 114039 then
          0x17000001bd7402f0f2da1bd73017500001bd7002f5f2d71bd6f002400001b79c01a4f2dd1b79b019e00001b799001e00001b798019ef2dd1b797001ef2dd1b79601e800001b7450068f2d91b7420101ec931b1c802b000001b1c50130f2d41b1c200e800001b1740268f2d41b17300dc00001b168025cf2d41b167011f00001aa7c029ff2d21aa7b014e00001aa7802cef2d11aa77017500001aa7402f5f2cd1aa730240f2cc1a5fd00c000001a5fa029ff2cb1a5f9011f00001a5f602f5f2ca1a5f5017500001a5f20006f2cc1a500
        else
          0x2b000001da2f015f00001da2c02dff2b41da2b0245ecb51d9c500c5ecb61d9c202a300001d9c10123f2b41d9be00cff2b41d94a024300001d94100c3f2b41d93e00cb00001cdc4024bf2d01cdc30263f2e01c06100e300001c05e0129f2dd1c05c02b9f2d81c059013900001c056025df2e01c05500dd00001c05202a3f2dd1c0510123f2dd1c050012300001c04e00f5f2cc1bfa8027500001bfa700c400001bfa40244f2df1bfa300f3f2b01bfa0027300001bf9f00c000001bd7c0240f2e01bd7b014e00001bd7802cef2de1bd77
    else
      if x < 150670 then
        if x < 131423 then
          0xcff2bb2014c024f00002014b00c3f2bb20140024300002013f011f00001fe7c029ff2fb1fe7b017500001fe7802f5f2f61fe77013cecc41ec6002bcecc31ec5f02c0ecb61ec3d0140ecb51ec3a02c5f2e91ec39014500001ec3602b9f2e91ec31013900001ec2e0121f2e91ec2002a100001ec1f00f5ec941ebc40275ec931ebc300c4ecc41ebc00244ecc31ebbf025af2ec1e22500da00001e22202cef2ef1e07d014e00001e07a02f0f2eb1e079017000001e07602f5f2e61e075017500001e0720101ecb61da320130f2ee1da30
        else
          0x268f2ee24c8100e8000024c7e024ff31424c7d00cf000024c7a01c2000024b090042f30524b0601bff2c524b05003f000024b020275f2f923c2100f5000023c1e00dd000022468025df30922467013c00002246402bcf2df22463012300002246002a3f3072245f0240f3092217d00c000002217a02f0f30422179017000002217602f5f2ff221750175000022172027100002067100f1f2f92066e00e80000206640268f2d420663029ff2fc201fd011f0000201fa02f5f2f7201f901750000201f600f3f2bb20160027300002015f
      else
        if x < 154283 then
          0x11000025aa80191f31725aa702f0ed2125a7d0170ed2125a7c0170ed2225a7a02f5f31225a790175000025a7602d2ed2125a650152ed2225a6201700000257fc02f0f315257fb01750000257f802f5f311257f702a30000257a10123f2c92579e02d9f2c825559015900002555602d1f31025555015100002555201700000252fc02f0f313252fb01750000252f802f5f30f252f700f5ed2224d320153f2c524d3002d3000024d2f0279f31424cb100f9000024cae0289f30d24cad0109000024caa0273f2c524c9100f3000024c8e
        else
          0x192f32226891001200002688e01a000002680d0020f2ae2680a019a000026809001af2ae268060244f31a25cd100c4000025cce000bf31b25c44018b000025c430078f31825b7c01f8000025b7b00d7000025b780257f31725b7701b6f31825b250036000025b220244f31625b2100c4000025b1e01a4f31825b150024000025b12019ef31825b11001e000025b0e018cf31825b05000c000025b020186f31825b010006000025afe002f000025abc01aff31725abb0029000025ab801a9f31725ab70017000025aac0197f31725aab

private def productPage1 (x : Nat) : Nat :=
  if x < 277224 then
    if x < 173956 then
      if x < 166462 then
        if x < 161499 then
          0xd00000276d80250f326276d700d1f31b27690025100002768f01e8f2b3276250068f2b32762401e8000027623006800002762201e2f2b327621006200002761e0011f31b27590019100002758f0005f31b2758401850000275830002f2b327580018200002757f0072f3222691001f200002690f01c8f322268d500480000268d20256f321268d100d60000268ce01c2f322268cd00420000268ca0250f321268c900d00000268c601b0f322268ad00300000268aa01aaf322268a9002a0000268a60198f322268950018000026892
        else
          0x470000289ec01c7f328289eb00410000289e801c1f328289e7019e000028911001ef3272890e02b5ed5e288cd0135ed5d288ca0257f3202884d00d700002884a0251f3202884900d1000028846013500002793c02b5f3252793b012f00002793802aff3252793700cf0000278d8024ff325278d7012a00002774c02aaf3262774b0158f2b32774802d8000027747012400002774402a4f326277430152f2b32774002d200002773f012ff3242773802af00002773702a8f2b32772501280000277220101f31b276dc02810000276db
      else
        if x < 167614 then
          0x2b0000028ebd0130f32928eba0152f32728eb80257f32a28e6d00d7000028e6a02b6000028e690136f31828e660128f32728e6400d0000028e140250f32928e1300f2f32728e100272000028e0f00ca000028e0c024af32928e0b00f8f2b928e080278000028e0700e2000028dec0262f31828deb00e0f2b928de80260000028de700dc000028de4025cf31828de300daf2b928de0025a000028ddf00a8f32928adc0228000028adb0107000028ad80287f32828ad701bcf32928a45003c000028a4201b6f32928a410036000028a3e
        else
          0x2b600002a7810136f3222a77e00eff3272a70c026f00002a70b00ee00002a708026ef3222a70700e9f3272a704026900002a70300e800002a7000268f3222a6ff019e00002a511001ef3342a50e00a8f3332a4e4022800002a4e300a2f3332a4e0022200002a4df01c2f3332a461004200002a45e00c400002a2940244f3322a29300f2f2bd2a290027200002a28f0107f3322a05c028700002a05b00d5f32c2948c025500002948b00c9f32c29484024900002948300c3f32c29480024300002947f0281f32a28ec10101000028ebe
    else
      if x < 239739 then
        if x < 193527 then
          0x12f00002f3f402aff31e2f3f30165eda12c47c02e5eda22c47b0165eda22c47a0275f3322c41100f500002c40e0048ed8d2c30c01c8ed8e2c30b0047f3322c30801c700002c30702b500002badd0135f3372bada02af00002bad9012ff3372bad602a800002bac50128f2c62bac2012200002bac002a2f2c62babf01f2f3342b9d1007200002b9ce015800002b8e402d8f2c52b8e3027800002b88500f8f2c52b882027200002b88100f2f2c52b87e015200002b6e002d2f2c42b6df01c700002b5750047f32d2b57200d7f3342a784
        else
          0x17500003a87802f5f3743a877027300003a7c100f3f3303a7be011fee7539f7c02f5f37139f790175000039f760275ee7539f5100f5ee7639f4e0136f34c3947c02b600003947b012800003947802a8f372394770122ecb6351a002a3f32534805012300003480202a2f2ec3480101220000347fe014e0000345fc02cef360345fb01750000345f802f5f35c345f700c0000030f7c0240f35a30f7b014e000030f7802cef35830f770175000030f7402f5f35430f7301f2000030ef50072f35a30ef200d100002f3f80251f3522f3f7
      else
        if x < 264284 then
          0x1cef3904085b00dc000040858025cf38f4085700fb00003fe3c027bf3883fe3b012a00003fe3802aaf3873fe37019700003fd4d0017f3883fd4a026300003fcbd00e3f3853fcba02a900003fcb90129f3843fcb602f5f3833f97d017500003f97a0152ed213f95e017500003f6fc02f5f3823f6fb02af00003f6b5012ff3373f6b202f5f3813f47d017500003f47a00fff3363f3e4027f00003f3e3017500003f1fc02f5f3803f1fb00c000003c47c0240f37f3c47b017500003c47802f5f37a3c477011f00003a87c029ff3793a87b
        else
          0x1e2f3a443ae70249f39e41f4d00c9000041f4a0248f39b41f4500c8000041f420242f39b41f4100c2000041f3e02aaf39f41dc5012a000041dc20128f39a41da402a8000041da30122f39a41da002a2000041d9f0068f39a41ca401e8000041ca301e2f39a41ca10062f39a41ca001e2000041c9f0062000041c9e0185000041c010005f38841bfe009c000041624021cf39b4162300fb000041620027bf39a4161f012a00004161c02aaf3994161b0216f397411a500960000411a202a4f396411a1012400004119e004e00004085c
  else
    if x < 326558 then
      if x < 296776 then
        if x < 284026 then
          0x1ed000045579006df2bd455760257f3af448ad00d7f3af448ac02570000448ab00d70000448aa00d1f3af448a802510000448a7025500004488d00d5f3ad4488a0249f3ad448830012f3a74478801920000447870006f3a744780018600004477f01ecf3a743cc5006c000043cc2012f000043c3402aff3a643c33013a000043c3002baf3a443c2f02a9000043c2d0129f3a643c2a0123000043c2802a3f3a643c270128000043c2402a8f3a443c230122000043c2002a2f3a443c1f0072f39743aec01f2000043aeb0062000043ae8
        else
          0x2a300004874700f5f3af4870002750000486ff024af39b47a0500ca000047a020181000046d810001f2c046d7e0078f3b745acc01f8000045acb0048f3b745aac01c8000045aab003cf3b745aa401bc000045aa30018f3b745a8c0198000045a8b0192f3b745a890012f3b745a880192000045a87018cf3b745a850006f3b745a800186000045a7f012a00004573c02aaf3b34573b0151f3af4573602b00000456f50130f38d456f202ad0000456f1012df2bd456ee01f20000455810072f3ab4557e01f000004557d0070f38d4557a
      else
        if x < 313138 then
          0x244f3da4c73100c400004c72e001ef3db4c718019e00004c7170186f3db4c701000600004c6fe00cff38b4bbc8024f00004bbc700c3f38b4bbc0024300004bbbf00cdf2d04b444024d00004b44300c1f2d04b440024100004b43f0078f3cd4b0e401f800004b0e30075f3884b0de029ff3d24ad7d011f00004ad7a02cef3d14ad79014e00004ad760240f3ce4a57d00c000004a57a029ff3cd4a579011f00004a576015300004a3e802d3f3cc4a3e7015800004a3e402d8f3cb4a3e30153f3c74876802d30000487670123f3c748748
        else
          0x2cef3e84f97d014e00004f97a02f0f3e44f979017000004f97600cbefb14f2d002a900004f2cd0129f39b4f2ca00c9f39b4f24600c300004f2440243f39b4f24300c1f2e44f240024100004f23f0078f3d84ee6401f800004ee630075f39a4ee5e00e300004cfe00263f3de4cfdf0129f3db4cfda027b00004cf3900fbf3ce4cf36024af3dd4cf3500ca00004cf32027900004cf3100f9f3904cf2e0240f3de4ccfd00c000004ccfa02cef3dc4ccf9014e00004ccf602f0f3d84ccf5017000004ccf201b6f3db4c735003600004c732
    else
      if x < 388462 then
        if x < 351865 then
          0x170000055e76003600005585001b6f3f85584f00fff3b154878027f0000548770107f000540e2027df2f95407500fd000054072029ff3f253bfd011f000053bfa00c9f3ad53b480249000053b47011f00005387c029ff3f15387b012aefc05054802aaefbf5054702c0efb25053d0140efb15053a02b9000050531013900005053002b9f2e95052f0139f2e95052e012100005052002a1f2e95051f0245ef755048500c5ef7650482024100005048100c1f2e95047e02c0f3e54fbad014000004fbaa02b9f2e74fba1013900004fb9e
        else
          0x6f00005ec3801eff41c5ec37003000005dfac01b0f41a5dfab002a00005dfa801aaf41a5dfa700fb00005b7bc027bf40c5b7bb012a00005b7b802aaf40b5b7b702f0f3ff598fd01700000598fa0129f3c7598a802a90000598a702f0f3fd593fd01700000593fa00fbf04558e4002d9000058e3d0159f3c358e3a0105000058da40285f3c358da300f9000058d980279f3c358d9702cef3fa5657d014e00005657a02e5f3f956579016500005657602f0f3f75657501700000565720240f3fa55e7d00c0000055e7a02f0f3f555e79
      else
        if x < 420218 then
          0x2a8f43566979012800006697600fb000065b54027bf43565b53012f000062bb802aff42562bb702a2f3a462ba10122000062b9e012ff421607b802af0000607b70122f39a607a002a200006079f00d1f40c60710025100006070f0062f39a606a001e200006069f009000005ed9c0210f41f5ed9b013500005ed9802b5f41c5ed97008a00005ed94020af41f5ed93012f00005ed9002aff41c5ed8f007e00005ed8001fef41f5ed7f012300005ed7c02a3f41c5ed7b013af3925ed7802ba00005ed7701f200005ed710072f41f5ed6e
        else
          0x2aff4476b759012ff4476b75802af00006b7570122f3c46b74002a200006b73f0101f4356b710028100006b70f00d1f4356b6d0025100006b6cf01f200006b6510072f4406b64e0041f4346b1f001c100006b1ef0228000069a5500a8f44469a520222000069a5100a2f44469a4e009f0000698f8021ff441698f700eff42668a0c026f000068a0b00ee000068a08026ef41a68a07019e000068811001ef4406880e00920000686f00212f3b4686ef0050f3b4686ba004af3b4686b60032f3b4686ae02b600006697d0136f4116697a

private def productPage2 (x : Nat) : Nat :=
  if x < 503563 then
    0x13500007af0802b5f46b7af070140f4687af0402c000007af03013aefcb791b802baefcc791b702aff425791b1012f0000791ae0128efb177b2802a8efb277b27025500007711d00d5f4227711a02cef46476f7d014e000076f7a00c000007367c0240f4617367b014e00007367802cef45f7367701f80000735fd0078f461735fa00d70000708040257f45a70803013500007080002b5f40f707ff010700006c09c0287f4396c09b00f500006c0900275f4396c08f0158f3c46b76402d800006b7630152f3c46b76002d200006b75f
  else
    0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff0170f0458267802f0f046826770158f0468266602b50000823bd0135f447823ba0105f446820ec02850000820eb02cef474801fd014e0000801fa02e5f473801f901650000801f60136f4618016c02b600008016b02b5f440801690240f4747fafd00c000007fafa0050f3f37f43c01d000007f43b029ff4717de7d011f00007de7a00f9f4377ddc8027900007ddc7014e00007af0c02cef4507af0b

private def productPage (x : Nat) : Nat :=
  if x < 157842 then
    productPage0 x
  else
    if x < 440159 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1a719b95c0d380dcab869b46cc1834d73660a1a671ad6c0d32cd6b5869846b38e34bf359bf1a5b1abd48d2ccd5e98695a6223a34aa311191a50987f48d278c3f94693661fc43492301811a47980be8d224c0550690c602943483301471a401809f8d1dcc02b068e8601543471300a21a37180500d1acc025868ca5fdaa34622fed11a2e17da20d164bed0868ac5f67234532fb351a2697d8f8d11cba87068885d43434412ea111a1f175068d0c8b88f0685e5c47434292e1501a13170a30d068b7be4682e5bdea34142def11a0716f3e8d02cb79e4680a5bce834022de6a
        else
          0x1ad321bd68d68d0dea46b3a7c670359a3e32f1aca1efe40d644f7f186b1c7bf78358b3dfba1ac29ee640d608f73186af87780a35793bc021ab99dc9c0d5c0ee4b86ada77258356a3b9221ab21d2700d584e93586abc749a6355b3a4cb1aaa9d21b8d548e90bc6a9e74856354c3a4231aa31d1a40d50ce8cf86a8074676353d3a3331a9b9cf760d4d0e7b886a5c736b8352b39b521a929c0c28d488e06046a3e702f2351c381751a8b1c0b60d44ce05a86a1a6fe42350a37f1d1a839bf8a8d410dfc4469fc6fc9034fb37e461a7c1bf1e8d3d4df8e469de6f15034ec378a6
      else
        if x < 3 then
          0x1b4e241b18da6520d6c6d26900de3690480671b43a40318da112017c6d02900b4367546ae01b392356b0d9bd1ab506cd88d59436664650f1b31a32838d975190706cb48c8343657464101b2a232070d8fd184d06c788c2643639461281b1b230930d8a91829c6c4e8c1483624460a31b10a30510d8791827c6c2a8c1363612460981b07a304b0d8311824c6c0c8bfe0360345fee1afea2f338d7e91797c6bee8bcbc35f145e5b1af722f298d7a11775c6bca8bb9e35df45dcb1aee22ee18d759176cc6ba68bb5635b5437d01ad921be70d6bd0df106b5886f8435a9437b4
        else
          0x1bfc24a3b0dfc924dac6fde926c637e94935f1bf3249ab8df8124b606fba925ac37d7492cc1bea249650df3924b006f969257c37aa48ba11bd3a45ce8de8522e506f3c91722379548b671bc9245b30de3d22d786f12916b2378648b551bc0245a68ddf522d246eee91682377448b3d1bb72457c8ddad22bd46eca915c2376248add1b7fa44c20dbf1226086dec912f036f3489761b752442d8db9d221606dc8910ac36e1488531b6da44200db61220f86d929079836c6483ca1b60241e00daf520ef86d6e906f236b4483751b55a41b78daa120db06d4a906d436a248367
    else
      if x < 6 then
        if x < 5 then
          0x1c6fa4ecb8e3712763c71a693b1638d049d881c66a4ec30e3292760c718293afe38be49d7c1c5da4ebd0e2e1275dc716493ae638af49d6b1c5324ea60e28d27524714093a90389d49d411c4d24e9e8e245274d0711c93a62388b49d301c4424e948e2152749470f893a38387949d191c3b24e8c0e1cd2744470e093a1a386a49d071c33a4e7f8e185273e070bc939ec385849cef1c2aa4e738e13d272f4709893972384649ca51c21a4e508e0f52726470749392a383449c8d1c18a4e448e0ad272047050938fa380d49a131c0524d058e0112522470029290a37fb49480
        else
          0x1cec274e18e7553a6ec739e9d15839cc4e8aa1ce4a74508e7193a274737a9ce7039ba4e7361cd8a73960e6b939ca873509cc3039a54e6161ccfa73000e671397f8731a9c25e398a4e1271cc0a70918e5f93848072f69c23c39784e11b1cb9270380e5bd3819872d29c0c839664e05a1cb026fd80e57537e9872a89bf4839514dfa11ca726fce8e52d37e68728a9bc5e39424de271c99a57230e4c12b8ec725a95c6639274acdd1c922566c8e4852b340723c9599c39184a91e1c8aa54898e4492a42c721294a9039064a53e1c802529e0e3f5294c871ee94a0038f44a4f6
      else
        if x < 7 then
          0x1d5fa7fb90eaf13fda075729fecc3ab64ff5c1d59a7fad0ea9d3c7e075489e3dc3aa14f1ec1d4f278f10ea6d3c78075309e3ac3a924ef011d47a777e8e9f53b5d074f49dae23a774ed681d3a276b30e9b93b4e474d69da6a3a624ed2f1d2fa76940e9713b49c74ac9da463a534ed1b1d26a76728e9293b38474829d9ba3a3e4ecd91d1da766a8e8c93b33c745e9d9983a2c4ecca1d14a76648e8993b31c743a9d9863a1a4ecc01d0ba765f0e8513b2ec740a9d81a3a024ec091cfe276008e7e53aff473e69d68239f04eb3d1cf5275478e79d3aa1c73c29d39e39de4e9c7
        else
          0x1dc5ac6a30ee216350c770ab1a763b7f58be01dbcac5e18edd962eec76e0ad2983b6d5694a1db3aa0920ed915046876c2a822c3b5e5410c1dadaa0810ed4950400769ea81ec3b4c540f41da4aa0790ed19503a87680a7df23b3d53ef51d9d29f760ecdd4fba87668a7dc23b3153edd1d95a9c3a0eca14e1c8764aa70d03b22538661d8fa9c2e0ec714e1687632a70a03b165384e1d882936a0ec3549b487608a4d963b01526c81d7f293630ebed49b0875eaa4b9e3af2525c71d7328aad0eb8d4553c75c0a2a8e3ada5145c1d6ba8a2d0eb45450e0759ca286c3ac24ff74
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1e2d332300f15d991587896c26a63c486134b1e21309960f0fd84ca87872c0bf03c36605ee1e19b02f60f0c1817887854c08423c276041d1e0db01f28f06180f847824c07823c0f603bd1e04afdba0f0197edc87806bf6d03c005fb661dfbae2900efd17147877dcb896e3beb5c4af1df42e2560ef957128877beb89283bdc5c48a1deb2e2308ef4d71174779ab869a3bca5c3491de3ae1a00ef1170cf8777cb4ce03bbb5a6661ddaad0bc0eec9685b8775eb42d83bac5a1621dd4ad0b00ee99685587740b1d303b9d58e911dcd2c7468ee5d63a107728b1d043b8e58d50
        else
          0x1e88b87b70f439c3db07a16e1ec43d0570f2f1e81387938f3f1c1fd079f2e0fe43cf6707e81e79b83f30f3b5c1b8c79d4e0db63ce47000c1e70b80010f379c000079b6dffec3cd56f8f41e6937c790f33dbe3a07998df1cc3cc66e7981e61b73c88f301b9e347974dcc283cb76e60a1e5a373040f2c5b97f87956dcb683ca86e5aa1e51372c20f27db95e87938dcaf03c996e56e1e49b708d8f241b844c791adc2203c8a6e1061e4235a320f205ad16878f6cda703c7866d361e3ab36960f1c99b4a878decda403c6c66d1e1e333323c0f18d991b878c0cc8d83c5d66462
      else
        if x < 11 then
          0x1f00b9d3a0f7f9ce9a87bf0e74d03df573a5e1ef939d2e0f7bdce9487bd2e74103de6739fe1ef039cfe0f775ce7c87baee73803dd4739b61ee739cda0f72dce6a87b6ce704e3db37381f1ed6b9c0d8f6a9ce04c7b36e2ce83d987166a1ec938a668f63dc53247b0ce24ea3d83712711ec0389340f5f5c49987aeee22e03d74711661eb8b88b20f5b9c45687ad0e22803d65711361eafb889a0f571c44a87aace22203d53711061ea6b88820f529c43e87a88e20683d41710321e9db88140f4e1c40987a64e20083d2f710021e94b87fc0f499c3fd87a2ee1ef03d1470f76
        else
          0x1f713cd998fb7de6ca87db2f34d03ed679a5e1f653cc740fb1de63787d82f31b83ebe798d21f5c3b5da0fad5daec87d5eed7503eac76ba61f533b5440fa8ddaa187d34ecbc83e97765e21f4a3b2ec8fa45d97547d16ecb983e88765ca1f42bb2e08fa09d96f47cf8ecb523e79765a51f39bb2b80f9c1d95987cd4ec92a3e67764911f323b2440f985d92187cb6ec7623e58763ad1f24bb1380f919d89b47c86ec4d23e40762661f1d3b1320f8ddd89687c62ec1623e2e760ad1f143b0468f895d82247c44ec1023e1f7607d1f0839d988f835cecb47c0ee75003e0473a76
    else
      if x < 14 then
        if x < 13 then
          0x1fdd3f3d88feddf9eb47f62fc22a3fae7e1111fd13ded28fe7def6847f32f7b1a3f967bd891fc83dec08fe35ef5f47ef6f58883f787ac3a1fbabd61b8fdc9eb0bc7edef58543f697ab481fb33d59f0fd8deacec7ec0f56663f5d7ab2e1fabbd51e0fd51ea8e87ea2f54623f4e7aa2d1fa43d5120fd15ea8887e84f54323f3f7aa151f9cbd4e20fcd9ea7087e66f53723f307a9b51f953d4d60fc9dea6a87e48f53423f217a99d1f8dbd04a8fc61e82447e2af41103f127a0861f863cf680fc25e7b187e06f3d883f0079eba1f7d3cee20fbdde77087de2f3b703eee79db6
        else
          0x2059c26b8102aa130d0814f0985440a184924204f424911026e1246481310922a4092830972047c1847902260c22c810d06106407a8304f203bc1823901c60c10080dd0607c406882d742032c16b51017e0aab080b905554404d8298f2025414c3901120a60c8083052f6403b824a0201c4124f100b20817c8053040ae401a7f68e200bbfb4190051fd9ec801cfea4a400b7f52120043fa8c10015fd4587ffefea1a3ffc7f5091ffcbfa800ffd9fd3f87fe0fde663fed7ef2a1ff23f7568ff85fbaa47fb6fdd423fd87ee9d1fe93f6920ff3dfb4687f80fcf783fbd7e7ba
      else
        if x < 15 then
          0x20be5eebc105e6f75b882e77b75a4170bdba920b55eafa1059ef57c882c369ae8415eb4d7220adda6b410562d359882a55f2e8414faf97220a657cb410526be59882875ee864140af73b209d56f3b104deb79b082695bcc4412eaddf32095d6ef59047eaf5d4823957ae24119abd68208b55eb3104427d38882153b02041079d80620824ec021040675fe881f73a3e840f89d1f2207ace8f4103ca7479881d925ce840e992e722073497341038e4b99881c125cb840dd92e5a206bc966f903524b35c819d1b7d040cb8dbe6206446dee1031636f68817309ae840b684d72
        else
          0x213662ee2109a7176e884bb8b2a0425ac5946212a62c7690947163a484978b1c24248c58dd212162af6908ff157b084798abd24233c55e4211862af0908b71577484558abb4421ec5403210de29fd90857109b08425884d4420fc426021066212f1082710950840d884a44200c34f020fee1a73107eb0d39083ef869b441f1c191420f760c89107af0642083d18320c41dcbfab420ecdfd591075afeaa083a77f54c41cdbf7e720e55fbef10712fd8dc83837ec5e41bebf62b20dddfb1190676fb1e083357d8dc4194bec1c20c75f27a1062ef93c8830b7c83e4182be417

private def refPage1 (x : Nat) : Nat :=
  if x < 19 then
    if x < 17 then
      0x21ab682d910d4f41690869ba09be434ad04d721a3e826990d134132c867da0106433bd007b219c6803b90cd7401bc8665a00d6432fd00632191e6d0490c8336820863b9b408431acda01218be6cff10c47367e0861d9b3ea4308cd9a72182e6ccf90bff3662c85bd9ad3242dbcd695216ae6b4090b4b359f4859996ca042c9cb646216065a4e10af72d26885759692042b7cb48e2158e5a4390abb2d1fc8551968f042a5cb476214fe5a3610a732d1a8852d968c04293cb45e2146e586290a2b2c304850f961704284cb0b6213f62ef4109ef1777884eb8bba04272c5dc6
    else
      if x < 18 then
        0x223e719ac911e78cd5488e7c66824470e333d2233f0e66911938732488bdc3982445be1cbd222af09569114b84aa4889fc25384449e08782223704371110f821b08881c10c44434df0782218ef837110bb7c1b08857be0c4441cdebb8220cef5db1104f7aeb08821bd754440ad96392203ecb1a910076576487fdb2baa43f2d950121f7eca7e90f775b84087b5adc0c43d4d488321e8ea43d90f2f441948791a20c243c2d100521dfe880090ee743fb4876da1fd243b0d0fa521d6e87d090e9343e748743a1f32439ed0f9521cc687c890e4b43e04871fa1efa4359d05b4
      else
        0x22a1787b0114ffc3d788a73e1b204536f0d862299f86c1914c3c35ec8a55de6104527ef2fe2290f79721147bbcb688a31dd8f04515eec6e2289776361143fbb1888a13db0e44506ed8672281f6c2f913f7b5b5089efdad9844f4ed6ca2278f6b60913bbb5af489d1d965a44e5ecb2922717658e113739be8089b3cdf3c44d6e6f902268736d5913379b68c8995cdb4044c7e6d962262736c9913079b62c8977ccdf044b8e66ee225af3376112cb99b88895fccdc044ace66d6225372ad01128f956588941cab28449de558a224bf2aa41125395514891dcaa08448be54fa
  else
    if x < 21 then
      if x < 20 then
        0x231689394118a849c988c42195f0461e0caee230c064fc91854327e08c24193ea460c0bbf8230485df71180c2ab088c001556e45fd0aaaf22fb85476117d02a3a88bdc1519045eb0a8c622f28183c117880c1b88bbe060d845dc0306222ec81830117580c1588ba0036f045cd01b6e22e500db61171c06d888b82011e045be008ee22d47ecb491697f65948b3ff85504596fc16022c9fe0ab11637ecfe08b15f67dc457efb1d922bdfd8ec115e3ec7548ae5f52e8456ffa97222b3787ec1158fc3f588abbe1f6e455af0faf22a8f87c99153bc3e408a97e1f1c4548f0f8b
      else
        0x23a81cc1511cb0e53408e527299a471d39430238b9ca1211c38e50308e10678ee470533c6f238119e3611bfccf1888df2623f846f6311fa23709419411b78a0c988db0505c846d5282da236490b9491b1885c948d8042dc246bd216dd235b90a9891ad0854b48d50427c246a5213dd234f8e46a11a70723488d323919046961c8c623480e45e11a34722e88d143916046871c8ae23408e440119f8721f88cf6390e846781c872233a8e434919c8721948cd8390a646691c84b23318e25411980712988c9633e08464819f0223210cf7c118fc67bd88c6624e68463012732
    else
      if x < 22 then
        0x241eb38bc120e99c5d89068ca6ae48316534f2415b273c120a1939b89038b46e848195a372240b2d1b41204d68d989014b43ee48075a1ef2400a8c0611ff9460288ff6a300047f8517fe23f7a20ea11fb1107488fcc8836047e3441ae23eea131691f69098a48fa884c4247d14261d23e42130691f15098248f8484c0a47b6425c123d9a12de91eb5094c48f5484a5a47a44247123d0a123691e6d08bcc8f30845d6478f415d123c620ae691e18f3bfc8f0679dee477d3cef323bd1e77591dd0f2ba08ee2795cc476239e2523af9cf1091d70e78608eb273c2c475339833
      else
        0x48cd873682465439b3123121ccd0917d0d66e48bb86b2f245c43597122ca18b14915f0c58248a9805f82453402f71228e017b0914100bc4489a80445244bc022092252010f4911cfe1f0488b7f0ee2442bee5a92209f72c490ecf36f0487379b6e2436bccac921a9e655490c8e1a48486170d22242f3868c1216dc345890b0e1a1a485570d092427b5a9492131ad494908cd6a2848436b50a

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

def db : Database := MinorProducts.database 62582 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1089).map item

theorem count : rows.length = 1089 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 1,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4438,[(62670,false),(60504,true)]) ∧
    item 1 = (4439,[(62673,false)]) ∧
    item 6 = (4446,[(62717,true),(60502,false),(62137,false)]) ∧
    item 30 = (4483,[(65649,false),(62128,true)]) ∧
    item 831 = (5787,[(290174,false),(1,true)]) ∧
    item 1088 = (6212,[(534136,false),(61509,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62582 by omega),
    MinorLinks.extend,MinorDictionary1702.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62582 := by
    by_contra! h
    rw [MinorDictionary1702.outside _ (Or.inr (show 62580 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1702

-- cert35 section ProductTrace1702
-- Generated by generate.py from 1702 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1702

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4437. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1702
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1702 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 7 then
    if x < 3 then
      if x < 1 then
        0x15405411a805301480510140469013c04e013404c11a004b01280490120467011c0460114044119804301084650104040119003f00f803d00f046300ec03a118803900e003700d846100d403400cc032118003100c045f117802f00b845d00b402c117045b00ac02a116845900a40281160457009c0261158025009045511500230088021114c452008001f114401e007401c006c450113c01a0064018005c0161138015005044d004c0120044010113000f112c00e003400c002c44a11244480028009111c008001c446111444400180050010443000c00211080010000441
      else
        if x < 2 then
          0x28849d02840a0127049b027c09e027409c126809b0268499126049712580990260495025c09612500950250493124809302480910240491023c08e124008d023048f123808b0228089123448c122c088021c086021448a02100831224082020408001fc488121c4861214484120c07e01f407c01ec482120448001e807901e007701d847f11f807501d007301c847d01c407011f006f01b806d11ec06c01ac47a01a806911e4068019c478019806511dc47611d447411cc47211c447011bc064018c0620184060017c05e11b805d017046d016c05a016405811b0057015846b
        else
          0x3640d8035c0d603544e603500d313940d203444e403400cf138c0ce03344e203300cb13840ca03244e003200c7137c0c603144de13744dc136c4da13644d8135c0c4030c4d603080c113540c002fc4d402f80bd134c0bc02ec4d202e80b913440b802dc4d002d80b5133c4ce13344cc132c4ca13244c8131c4c602d00b313140b202c44c4130c0b002bc0ae13080ad02b04c102ac0aa13000a902a04bf029c0a612f80a502904bd12f04bb12e84b912e04b712d84b512d04b312c84b112c04af12b84ad12b04ab12a84a912a04a712984a512904a312884a1128049f12780a3
    else
      if x < 5 then
        if x < 4 then
          0x49c12614601250490517048c12214581210480515047c11e145011d047011b0468513144811904605111440117045850f04541141438113044850d143050b14281110440509142010f043810d0430507042c10a14181090420505041c10614105030414104040c1021408101040050114004ff13f80ff03f80fd13f40fc03ec0fa03e44fc03e00f703d84fb13e80f503d04f903cc0f213e00f103c04f713d84f513d04f313c80ef03b84f113c00ed03b00eb03a84ef13b80e903a00e703984ed03940e413b04eb038c0e203840e0037c4ea13a40de03740dc036c0da13a04e7
        else
          0x151017b05e854305e4178150817705d817505d0173150454005c817105c016f05b853f05b416c05ac16a05a416814f8167059816505901630588161058053d057c15e14f053b057415c056c15a14e8159056053914e0537055c1560554536055015314d4152054453414cc532054014f053814d053014b14c453014bc14a0524148051c146051452e051014314b452c14ac52a14a4142050414004fc52804f813d149c52604f013b04e852504e4138149013704d8523148813504d0133148452004c813104c012f04b851f147812d04b012b04a851d147051b146812904a0519
      else
        if x < 6 then
          0x7681d907601d715941d6075456407501d307481d1158c1d0073c1ce073456207301cb072856107241c8071c1c615801c5071055f070c1c207041c015781bf06f81bd06f055d06ec1ba15701b906e01b706d81b506d055b06cc1b206c41b006bc1ae156855915601ad06b055706ac1aa15581a906a01a7069855506941a4155055315481a3068855106841a0154019f067819d067054f153819b066854d0664198065c1961530195065054b064c1921528191064018f0638549063418c152018b0628189062018706185470614184060c1820604546060017f05f817d151417c
        else
          0x8a4228165822708985950894224088c222165022108805931648591164021f087821d087058f086c21a1638219086058d085c2160854214163058b1628589084c2121620211084020f0838587083420c082c20a16182090820585081c20616102050810583080c2021608581160057f15f857d080420015f01ff07f857b15e857915e01fd07f057707ec1fa15d857507e41f807dc1f615d01f507d01f307c857307c41f015c81ef07b857107b41ec15c01eb07a856f07a41e815b81e7079856d07941e415b01e3078856b15a856915a01e107801df07781dd159c1dc076c566
  else
    if x < 10 then
      if x < 8 then
        0x9f027b09e85c309e427817085c109dc276170027509d05bf09cc27216f85bd16f05bb09c427009bc26e16e826d09b05b916e05b709ac26a16d826909a05b5099c26616d05b316c85b116c02650990263098826116bc260097c25e097425c16b825b096825909605ad095c256095425416b0253094825109405ab093c24e093424c16a824b092824909205a9091c24616a024509105a7090c242169824109005a516905a308fc23e168823d08f05a1168059f08ec23a167823908e059d08dc236167023508d059b08cc232166859908c423008bc22e166022d08b022b08a8597
      else
        if x < 9 then
          0xb3c2ce17c02cd0b305ef0b2c2ca17b82c90b202c70b185ed0b142c40b0c2c217b02c10b005eb0afc2be0af45ea0af02bb17a45e8179c2ba0ae42b80adc5e60ad85e50ad42b40acc2b217902b10ac02af0ab85e30ab42ac0aac2aa0aa42a817882a70a985e10a942a40a8c2a217805df17782a10a8029f17745dc0a7829d176c29c0a6c29a0a645da0a6029717642960a545d8175c5d60a5029317542920a445d40a4028f174c28e0a345d217445d0173c28c0a2c5ce0a2828917342880a1c5cc172c5ca0a1828517245c8171c5c60a102830a085c50a0428009fc27e171027d
        else
          0x189862518906231888621188061f187861d0c6431818703170c5861b0c5431418686190c4c3120c44310186030f0c386170c3430c185830b0c286150c2430818503070c183050c106130c0c30218483010c006110bfc2fe184060f18382fd0bf060d0bec2fa18302f90be060b0bdc2f60bd460a18242f40bcc2f20bc4608181c6060bc02ef18142ee0bb42ec0bac2ea0ba46040ba02e70b982e5180c2e40b8c2e20b8460218046000b802df0b782dd17fc2dc0b6c5fe0b682d90b602d717f45fc17ec5fa17e45f817dc5f617d42d60b545f40b505f30b4c2d217c82d10b405f1
    else
      if x < 12 then
        if x < 11 then
          0xd7c35e198035d0d7065f197835b0d6865d0d6435819703570d58355196c3540d4c3520d4465a19646580d4034f0d3834d195c65619546540d3034b194c34a0d246520d2034719443460d14650193c64e0d10343193464c192c64a19243420d046480d0033f191c33e0cf46460cf033b191433a0ce46440ce0337190c6420cd83350cd06410ccc6400cc833118fc63e18f463c18ec63a18e463818dc63618d463418cc63218c463018bc3300cbc32e18b832d0cb032b0ca862d0ca43280c9c3260c9432418b062b18a83230c883210c8031f18a431e0c746280c7031b189c31a
        else
          0xed068b0ecc3b21a283b10ec06890ebc3ae0eb43ac0eac3aa1a203a90ea03a70e986870e943a41a186851a106831a086810e8c3a21a003a119fc67e0e8039f19f439e0e7467c19ec67a0e7039b0e686790e6439819e06770e5c39619d83950e5067519d03930e483910e406730e3c38e19c838d0e3038b0e286710e2438819c03870e1866f0e143840e0c38219b83810e0037f19b437e19b037d0df037b0de866b0de43780ddc66a0dd83750dd06690dcc3720dc43700dbc36e19a036d0db036b0da83690da06670d9c3660d9436419983630d886650d8436019906631988661
      else
        if x < 13 then
          0xfe03f71b1c3f60fd46c61b146c41b0c3f40fcc3f20fc46c20fc03ef1b046c01afc6be1af46bc1aec6ba1ae46b81adc3ee0fb46b61ad46b40fb06b30fac6b21ac43ea1ac03e90fa03e70f986af0f943e41ab86ad1ab06ab1aa86a90f8c3e21aa03e10f806a71a986a50f7c3de1a903dd0f706a30f6c3da1a886a11a803d90f6069f0f5c3d60f543d41a783d30f483d10f4069d0f3c3ce0f343cc0f2c3ca1a703c90f2069b0f1c3c61a686991a606971a586950f143c41a503c30f086931a486910f043c00efc3be1a4068f0ef43bc1a383bb0ee83b91a343b80edc68c0ed83b5
        else
          0x6f0110043f1bbc43e1bb843d10f043b1bb443a10e46ec10e043710d84351bac43410cc4321ba843110c06e910bc42e1ba06e71b9842d10b06e510ac42a1b9042910a0427109842510906e3108c4221b8842110806e1107c41e1b8041d10706df106c41a1b786dd1b70419106041710586db1b6841510506d9104c41210444101b606d7103c40e1b5840d10306d5102c40a1b5040910206d31b4840710184051b446d01b3c404100c6ce10084011b344000ffc6cc0ff83fd1b2c6ca0ff03fb1b243fa0fe46c8

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        0x56c815920555015140535014940515014320504813d404e50135404c5012d404a5012540485011d40468c1182045881115043501076041481032040480ff203e580f3603bd00eb403a0c0e44038100dc4036100d44034100cc4032100c62031080c22030080be202f080ba202e080b1702b500a760290c0a0402698094602398089502150081401f14078401c9806d501a500672018d006030178805a4016080553014c804f4012d004830118804420104c03c500dd4031600b500285009880215007c801b4005d001340044800d40028c0064000900002
      else
        0x9e88278209d1026f509ad026920995026140975025b2096482572095482532093d024b4091d0243408fd023b408d94230608ad422560881421a60859021240839020a408190202407f901fa407e081f6207d081f2207c081ee207b081e84079101e04077101d84075101d04073101ca2072081c62071081c22070081be206f081ba206d901b2406b901ab3069d01a34067d019b4065d01952064c81912063c818d2062c81892061c81852060c8181205fc817d205ec8179205dc8175205cc8171205bc816d205ac81692059c81652058c81612057c815d2
    else
      if x < 3 then
        0xfe0c3f350fb943eb30f91c3dc80f6883d640f4903ce40f2183c440f0883c020ef103b840ec983b020eb103a660e89039e40e61839440e32038660e05437f20df0c37930dcd836e50da9036370d66835540d45034d40d25034720d14834050cf1033840cd8833420cb2032a20ca0832080c71031a20c60831620c50830e60c29030640c0cc2ff40bed02f740bd0c2f040bb102e840b9102e220b8082de20b6902d640b4902ce40b2902c640b0182bc40ae102b440ac102ac40aa102a620a9082a220a79029a40a59029240a39028a40a190282409f9027c2
      else
        0x1581055c41568855821558855151535054b21524854541505053d414ec8539214dc8535214bd852961491451f5146945155143d850b4141d0503413fd04fd213ec84f7413cd04f1213bc84eb4139d04e34137d04db4136484d36133584c94131504bf612ed04b9212dc84b3412bd04ab4129d04a16127c849d2126c849741245848b6121d0483411fd047b411e48477211d48473211c4846d411a504672119484632117d045b411648453611358449411150441410f50439410d50431410b5042b210a4842361079441a4105184104102984046100103fb5
  else
    if x < 6 then
      if x < 5 then
        0x1b0086be21af086b841ad106b041ab886a861a9106a041a71069841a49868e41a29068641a108682219f9067a419d90672419b9066a419a0866621989065b71955864f61934864b219158641418ed8639218dc8635218cc8631218bc862d218ac862741890c6204187106184185106104182986046180105fb517dd05f5217cc85ee517acc5e56177d85d78174d05cd6172c85c83171105c2216f905b8616d105b0416b885ac216a105a441681059c41668859821658859241639058a416208586216090580215f8857c215e10573515b9456a415a085644
      else
        0x1fe8c7f821fd107f041fb887ec21fa107e441f8887de41f6907d641f4907ce41f2187c441f0107ba61ed907b421ebd47ab41e9d07a071e62079261e39078a41e20878621e10878041df1077a21dd9077241db9076861d98876421d79875c21d68875821d51075041d31074841d18874421d01073e21cf0873a21ce0873531cc8c72e41ca9072641c89071f31c6d071831c51071221c40870e21c30870a21c20870621c10870221c0086fe21bf086fa21be086f621bd086f041bad46e471b8106dd31b6506d541b4506ce31b3086ca21b2086c621b1086c22
    else
      if x < 7 then
        0x24c9092e424b0892a224918920424710916624508910424310908424110900423f4c8fb223e488f5423c508ed423a508e72238d08df4236d08d74235488d32234488cc5232108c62231088c22230088be222f088ba222e088b6222d088b0422b888ac222a4c8a63229088a132271489842258889422248889022231088842211088222200887c421e10874421c88870221b1086662181885882151085042138884c221288848221188842420f9083c220e88834620c8882e420a9082642089081f32070c8157203d880b4202488072201488032200487fd4
      else
        0x25c5096e325a9096642585495d4256509554254c895122535094942509c93e424e909364

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0xeec6076d04416d220b670ec89082a644152e1db420eda2882a683cc9e1e572100808803fc3b574200e31006e88036c401aa1daba0ed5387699c400d62006510038076a9c400e62006d100358801943b4d01ff390ff9b8762c43b4fc1fcd90fe6b87f3443f99e1d9880ed2187f2f83e2d21f1670f8b087c57c3b3101e5bb0f2b007b0a43d84e1d8dd0ec8a07644c3d8521ec270ec6d07642c3d7161eb850ec6a07960c3cae41d8cb0f4fc87a7dc3b1b41d8dd0ec6587a7e83b1921e9a90f4d38762c03b1861e9a30f4ce8762a83cad21e55c
        else
          0xf0c189edec4f6ea27b7313db68783683c14e26deb136f289b78c4dbba1df8c0f04f89b5ec4daea26d73136b6877a804d9b626cd51366989b3343bf001e08d134f989a7b43bec826793133c68768243c0882565912b2b8959444ac9e1df980efb28959244ac8e1d96c0efbd8953044a97e254b912a5b8777584a8622542f12a1489509c3bf00250711283787651c3be501e7b70f2b0077bb4498f624c750ec930910244880e1e78e0f3b78795c83bbaa23c9111e478776583ce6e1e55c11ded88ef543bb801dd970ec5508e9c4474de1da61
      else
        if x < 3 then
          0xec550762ac5d6322eb17000780762b4001e22eb16000728bac4c5d61a1d8aa0ec558bac445d61e000e40ec558baa845d53e0006c000788ba66c5d32a1d8aa000728ba64c5d31a1d8aa0ec568ba4ec5d26a003900ec568ba4cc5d25a003840ec568ba48c5d23a0036c000188762a83b15a00330000128762a80064a1d8ac0ec56800c903b156000240000c8762a83b15a00318167f08b3f7c59fb22cfd7167e48b3f1c59f981e2cb14bbd8a5dd43bd441e2cb14a988a54bc52a52295270f1150a4cc45265e1e88e0f0c189f5644faae1ddd4
        else
          0x181448c0a1c3b1881d8c3181448c0a1c002701d8c3181408c09fc002581d8c3181288c093c001f8000f1181258c09143b1841d8c3181248c091c001e0000e5181218c08f43b184000f1180258c01143b184000e5180218c00f43b1841d8c5000728c00f8001b21d8c20ec618003605e3d62f1e5178f18bc7743b1641d8b1177058bb8140032c2ed69176b38007ac5dac22ed5f0ec5800011c3b1601d8b1000230762c4000741d8b10000b0010e45d6f22eb77175b88badbc3b1581d8ab175bc8baddc5d6e22eb6f0009c0003c45d6362eb15
    else
      if x < 6 then
        if x < 5 then
          0x880004143b1941d8cb000820003e43b1941d8cb0007c0003b43b1941d8cb000760003843b1941d8cb000700003543b194003d50ec6607632c001a8000c90ec6507632c001900005d0ec6507632c000b8000510ec6507632c000a0000450ec6507632c00088000390ec6507632c000700002d0ec6507632c00058000210ec6507632c00040000150ec6507632c00028001c71832c8c195c3b190001bb183288c193c3b190001bb182c88c163c3b1901d8c9182c98c163400374001a3182c08c15fc3b190001970ec640763240032c00439
        else
          0xec6a8c33cc619da000b40ec6a8c33ac619ca000a8000128c32446191e1d8d40000c8c32246190e1d8d4000068c3204618fe1d8d4000488763503b1aa000900ec69800e400010a1d8d40ec6a8002103b1a6003840003c8763503b1aa000780ec69800de03b196307c1183df8009203b196307b9183db800a7060f3630795001368763283b19a0026d183cc07632c60f223078f0013007632c60f12307870012a07632c60f023077f0012407632c60ea23074f000d007632c60e823073f000c40004743b1941d8cb0008e0004443b1941d8cb
      else
        if x < 7 then
          0xec6d801614626e23136f189ba07636c626f231377189b88c4dbc005081d8db002bc8c4d84626be313640ec6d8c4da4626ce31361189af8009e0626b631355001368763683b1b631351189a780098062696313450012a8763683b1b631329189938007103b1b6313191898b8007703b1b631311189878007403b1b631309189838007103b1b6313011897f8006e00035a1d8da0ec6d8006b0003421d8da0ec6d8006800032a1d8da0024a8763703b1b600194188b18c4574000121d8da000a28c36c461b5e1d8d40ec6a8c36ac61b4a00138
        else
          0x19f62876428002721d90a0ec868010e03b216001380ec768c7b4c63d9a31ed818ef48c779c63bc231ddf0ec760763b4636c631b5d18db40003543b1d0318db18c6a80089c3b1c4318d318c6680086c3b1c4318ab18c528007dc3b1c4000a70ec710763940074c0009b0ec7107639400734000770ec710c4eec6276a0026d0ec6d0c4ecc6275a002610ec6d07636c62762313af001300c4eac6274a002550ec6d07636c62752313a70012a0c4e8c6273a002490ec6d07636c00b2231381189bf8c4e103b1b631389189c38c4e04626fe00290
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x6a87644868d16346850006a87644868d063467d000648764483b226345c91a2e38d170468b7e000080010d8d13446899e1d9100ec878d13446899e0051a001078d13246898e1d9100ec878d13246898e0050e0010d8d10446881e1d910001018d1004687fe1d9100027b876438003ee1d9100ec888007d8002a2340cb1a0628764280028a340c31a05e8764283b216340c11a05f800510001b23404b1a0228764280019a340431a01e876428000f233fcb19fe2876428000da33fc319fde8764283b21633fc119fdf8001b0002a233ecb
        else
          0x1a5008d27fc0030e1d9180003f8764603b22e0037e000338764600003e1d9180ec898d23e4691ee348f11a477800a703b226348d11a4678009e0004da348cb1a4628764483b2260056d1a46200098469186348bd0ec8907644c69132348970014207644c691223488f0013c07644c00af234892001368d222c6910a1d9120ec898d22246910e0026c001308d220c690fa1d9120ec898d2204690fe002600012a8764483b22a005540ec898009503b226348091a4038006503b226348011a3ff8006203b226347811a3bf80062068e1634705
      else
        if x < 11 then
          0x1c04e8765183b292380ab1c0528e02806fea237f4f1bfa48dfd1c6fe8237f3f0eca407650c6f5f237af71bd788debbc6f5d237ae71bd708deb7c0059436f391b79b80071c3b27836f311b7978006ec3b2781d93d1b7998dbcb4003741d93d1b7458dba140005c1d93d0000b00002c3b2781d9311b1c58d8e1400b7e363901b1748d8b9c003fe1d9301b1688d8b3c003ce1d930000cf8764c03b2620019e0ec8f8d53e46a9ee354f11aa778d53a46a9ce001800002a8764783b242003540ec8c8d2fec697ea34bf31a5f68d2fac697ca002ca
        else
          0xd0900a648052e1d9c4000c4900a04804fe1d9c40ecdd8ff3e47f9ee3fcf11fe778006000016a1d9ba1ec608f62fc0054e1d9940ecca8f61ec7b0ea3d8731ec368009a83b32a3d8631ec2e800948004a63d8411ec1f8766507af123d7871ebc08f5dfc003ce1d994000e98f112c7888a1d9820ecc08f03ec781ea3c0f31e0768f03ac781ca001800ecb98ed184768be3b4591da2b8ed190767163b3851d9c18ecdf43b2e41d9731d94a0eca0c764fa1d9721cdc48e6e1c3b2c01d9491c0618e02f470166380ad1c05c0e02ac7014a380a3
    else
      if x < 14 then
        if x < 13 then
          0xed2c92aacc9555a4aaab255528007d83b4a64a5f9252fb9297c494bde001800ed25926984934be49a6424cb1926574932b6499550ed2512648c9323a1da4a24c819263f4931f6498f50ed2512584c92c1a4960b24b028769288f0864783d0ed171123448919e448c9224639123048917e1da080ed02910bec885ea442f322176910bac885ca002ca000ff876738003e640ce32066e8767383b3a240ce32066e8013c88199240cc70024f8767403b38a403fb201fa900fcc807da0029c000c4900b048057e1d9c4000e88767103b386004d0
        else
          0x36000364971124b8870ed340000343b4d01da6325b7c92dbdc96de24b6ef0012812d92c96c8a4b64325b1e8007943b4c44b62b25b128007043b4c44b62325b0e8006d43b4c44b60b25b028006443b4c44b60325afe8006143b4c41da6325abc92d5dc002001da6325ab892d5bc001e81da6325aac92d55c001a01da6325aa892d53c00188000410ed310000d43b4c41da6125a7d92d3d4969e64b4ed0016507698400b964b4f325a7692d3e03b4c24b4cb25a62800af83b4b64aff9257fb92bfc495fde0029c0012492bd0c95e7a1da5a
      else
        if x < 15 then
          0x6c0003349d8864ec3d0ed53076a9c9d6424eb1f00012076a9c9d6124eb072758093abfc00018001010ed4a0003d43b528000d10ed4a0769fc9a4424d21f000d11346ac9a34a0020f268d19346743b4fc4d19b268ca80080c9a3264d18d0ed3f13456c9a2aa001df0ed3f13454c9a29a001d30ed3f1344ac9a24a001af0ed3f13448c9a23a001a30ed3f00017c3b4fc1da81001af0769fc000bc000530ed3f0769fc000a4000472680d9340543b4fc0003b268099340343b4fc0002f0ed3f0769fc0005c001910ed3d0769a4973464b99d
        else
          0x920002843b5b4000950ed6d076b64a24465121d000dc14466ca232a002810ed690009443b5a41dad30012814426ca212a001910ed6914424ca211a001850ed6900077c9e4f24f2770ed5600074c9e4e24f26f0ed5600074c9e3624f1af0ed56076ab40035c1daa72774c93ba5c9dd224ee8f0009c076a9c9dd124ee872774093b9fc002581daa72773893b9bc00228000d92772593b9143b54c1daa7276dc93b6dc9db624edaf00042076a9c9da424ed1f000120003c43b54c1daa7000780003649d8964ec450ed53076a9c9d8924ec47

private def payloadPage1 (x : Nat) : Nat :=
  if x < 23 then
    if x < 19 then
      if x < 17 then
        0x2a05b800ac43b610001f10ed84076c24003e01daf32948c94a45c003b81daf32948494a41c003881daf32948094a3fc003701daf3000ca0006243b5e41daf500244076bcc003101dae528ec19475f4a3af651d7528eb8076b94a39b651cd528e69947334a399051c2928e13947084a383e1dae428e0c94705ca382251c0f0ed72146f64a37ae51bd128de7876b90a379251bc728de0946efc3b5c81dadb28adc9456dca2b62515af0015814522ca290a001f10ed6d14520ca28fa001e50ed6d076b6ca27b2513d700098076b6ca27a2513cf
      else
        if x < 18 then
          0xed9d95c724ae38e001f600107876ce83b67a0050e0ed9d800838003ee5710b2b882876ce8003d6571032b87e876ce80025a56dc12b6df876ce0002a21db380ed9c8005403b67256aeb2b572800240002c21db1e000aa876c78002621db1e0ed8c953c0ca9dfa54f082a70c95385ca9c2254e0f0ed8c153824a9c0e54e012a6ff876c603b62a54a232a50e8006e0000121db140ed87952724a938e0020e0ed87952704a937e002022a4619522f4004061db0e0005f876c38001661db0e0ed87800238a8a52545272a29095147c3b618540b9
        else
          0x394778773703b8d200247351a0077164d201669005348019a3ff4003141dc53345fc9a2fdcd17e268bef000c0076f7cc3df261ef730f78987bbcc3dd261ee7001651877acc3bca0025f0edef076e9cbcfe25e7ef2f3f4979f9c00488001870edcc076d4c00bc2588f40eda99623e4b11ee002e000158876d48b10465881d000f2876d483b6a6586192c30b961844b0c1e000700eda095d6ecaeb6a0029c0eda095d6ccaeb5a0029000136876d003b6820026c0eda095d62caeb0a002540012495d604aeafe1db400eda095ce8cae73a000e0
    else
      if x < 21 then
        if x < 20 then
          0x3fcbd9fe5d4ff2e67f96d00139077654003f41dd930027d077654003c41dd95000cd077654003041dd950003d077654000c41dd950000d077634fe5f67f2f50016507762c0054e7f2bc0eec39fb7e4fdbee0029c001309fb5acfdaca1dd860eec29fa3ecfd1ea0023e001019f9f24fcf8e1dd840eebf9f8fe4fc7ee001800ee999e23e4f11ee788f13c477800b283b9fe750f93a87b9d43c4ea1de002e03a7c19d3df4003ca1dcfe0ee7a80172ce7de673eed39f7c0773d4e7d4673e9d0015300079c3b9e81dcf5000f31ca3e4e51ee728f1
        else
          0x41f4a8777580035e83e8b41f428777580034683e8341f3e877758003161ddd60eeeb8006283bbaa83b8b41dc28004e0001e283b4941da3877750001ca83b4141d9f877750001e28394941ca3877750001ca8394141c9f8777503bbaa8394341c9e8003900019a1ddd40eeea8003303bbaa8380341bfe8000310589282c4741620a0b0fd0587282c370eee2208d2d0468a823434119e800a8c3bb74810b94085b80086d02162810af0eed600011c3bb580003b0eed607765cff8f27fc773fe389ff1bc00270000f13fd4d9fea543bb2c1dd95
      else
        if x < 22 then
          0xef158009b5122b41de2d448ada24554004d889151448a78009843bc581de2d4488da24454003b81de2d00262a244180035a1de2c0ef168006b03bc56004ac000d08778b03bc5a001a00ef15801280003121de2c0ef168006203bc560048844788a23c3c000421de2c44780a23bfc000121de2c43cc5a1e614004aa1de0a0ef058001110f0d28786743c30a1e17c005161de080ef04a1e16d0f0aa0027243c28a1e13c004e61de0843c24a1e11c004b61de0843c20a1e0fc004b61de0843aeca1d75d0eba2875cf0006d8778200038e83e9b
        else
          0x45acb8009b03bc9e8b55945aab8006b03bc9e8b54945aa38006503bc9e8b51945a8b8006b03bc9e004a145a8907793d16a228b50f000d007793c0092a8b50a0ef27a2d405169fe001880ef278004703bc9e00104000768779383bc9e000ec0ef27800380001921de4e0ef278003203bc9e0005c0ef278001103bc9e000380ef278000b03bc9e000200000a8779383bc9e00014000048779383bc9e000080ef21a2b9e515cee8ae6c456f5a2b79515bc68addd0ef2122ac0d155fa8aafb4557aa2abcd155da1de42448aca2455c004da1de2c
  else
    if x < 27 then
      if x < 25 then
        if x < 24 then
          0x4bbc0a5ddfc003061df080ef798006a83bde6968894b4438006783bde6968814b43f8006183bdde961c94b0e3a586f03bdca95afb4ad7aa56bcd2b5da0018000030877b903bdc6003600ef68a52bed295ea94af34a576800b28001161ded000039877b40000561ded04a3e8a51f3c005a61decc4a3e4a51f1c005761decc0ef51a43b4521d9e002780ef51a43a4521d1e0027800124877a883bd46002480ef51a4380521bfe00188000f5877a803bd42001ea0ef4f8013a80025a1de9a47a05a3d0143bd148db0346d7e8779d83bc9e8b599
        else
          0x5051f877e303bf1aa090b50482a8240d411fa00186000efa7dd6d3eeaa1df7a000dda7dd0d3ee7a1df7a0efbca7cbed3e5ea9f2f34f9768006003beda9e59b4f2caa796803bed69e48c4f244a7921d3c9029e47f0efb6077d9d3b9929dcc74ee5e077c9d33f8299fbf4cfda2679cd33cda99e6b4cf32a6798d33cba1df260ef92a667ed333ea999f34ccf6a667ad333ca002ca4c735a63994003d698e634c72e877c683be3698e314c7178006e931c0698dfd000c5877c683be360003a0ef8d8000283be12001ca4bbc8a5de3c003361df08
      else
        if x < 26 then
          0xf04a2c6cc56365e1e0945657dab2bd5595e6acaed56575ab2b943c08c1e04155e7daaf3d5579e6abced001652ac2855613e001eb0f01a0780d4001341e0350003b0001ac3c0681e035000350008ac3c030a90f1548778007ec3c0301e007002e5aa0710004161e006000ffaa03ad501ca1e0060effea9dfed4efea0029c000ee877ff03bff6004dc000caa9da454ed1e1dffc0eff9a9c3e54e1ee0018000060877fc941522a0a8f00159877e303bf1aa0a7b5053a8009a80048ea0a615052f877e303bf1aa0a635052e8009180048ea0a41
        else
          0xf0c1b0350581a7e000cc5ed9caf6cdd7b662bdb2f001458785217b652bdb275ed90af6c7c005161e1485ed80af6bfd7b5f2bdaf75ed78af6bbc004e61e1480f0a4af6b8d7b5ba0025a5ec38af61bc002161e148000808784d8008021e1380007a8784d8007ea1e1380f09b8003d177eb2bbf57000ef87849177ea2bbf4f000e9878490000be1e124000298784903c1b6b6f795b7bbadbdc56dede00138000028783083c14ab31fb598fa800a70004aab3151598a78782903c13ab27fb593fa8006003c12ab1c7b58e3aac720163692b1b47
    else
      if x < 29 then
        if x < 28 then
          0xf13a8003203c4ea000440f13a8000e03c4ea00014000048789d03c4ea000080f137b43785a1bbe0006a0005f8789b8001661e26e0f137800e9da1ae81e26f001cdb435b0001061e26e0f137800dada1ab8cd2fb6697ab34bcd9a5da1e2420f115b2daa596d4e00254000d08788a80032a1e22a0f115800650003121e22a62bb8b15dbc005161e1d00f0e7b15dc58aede0058a0f0e8b15d0d8ae7a00242001228786b83c362005440f0c1b03dc581ede001140f0c1b03d0581e7e000cc0f0c1b0388581c3e00024000728786083c306000e4
        else
          0x6c090b6047c003ca1e2e00f165b5bb25add8e002540f165b5bb05add7e002480f165b5bac5add5e002900f165801645add64002610f165078b2c004c01e2cb6b740b5b9fc004901e2cb6b710b5b87c003401e2cb6b6d0b5b67c00340d6ca36b64e8003843c5941e2c3000a2078b0dac7c2d63df00042078a65a6956d34a50015d078a65a6946d349d0015d34c7c5a63de0016b0f14c0005843c4fc001550f13f0004943c4fcd141968a0bb45045a281e1e2780f13ab4408da203a001b80f13a8004703c4ea001040f13a8003e03c4ea000d4
      else
        if x < 30 then
          0x8016cc00b5e005a41e5097fafdbfd7d400594000a77f43cbfa1dc3c9f80008f0f27e0793f40011c1e4d97de7dbef3d4005c0fbb917ddc78007c43c9b0f5e197af0bbd7845ebc1ef5e097af03879201e46e2f236f001398791403c8a2f2363791ae800968004a6ef65177b278790b00035eee23b7711a8790683c832edefb76f7a8006000018a1e3c40f1e1800f103c756e6cf97367bb9b3c5cd9de002ca735fdb9afd4004d61e3aa0f1d6b9afedcd7ea0056a0f1adb84025c200ee1001707ff8009400054a1e2e06c09cb604dc003e21e2e0
        else
          0x2b382678c133bc3ca981e54b00159c13330004db0477b823ba8795180041f041d9820eb879512007f7003f5801f9c00fb43ca1c1e50f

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

def leftover : Clauses := (List.range 688).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1089 then (item (selector i)).2
  else remaining ((selector i - 1089) % 688)

def suffix : Clauses := (List.range 1777).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 688 ∧ suffix.length = 1777 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1089) % 688,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 688)),rfl⟩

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
    [[(62126,false),(62132,true)],
     [(62670,false),(60504,true)],
     [(62673,false)],
     [(60501,false),(62670,true),(62673,true),(60513,true)],
     [(62675,false),(60502,true)],
     [(62676,false)],
     [(60504,false),(62675,true),(62676,true),(60516,true)],
     [(62715,false),(60501,true)],
     [(62716,false)],
     [(62717,true),(60502,false),(62137,false)],
     [(62717,false),(60517,true),(60526,true)],
     [(60525,false),(62715,true),(62716,true),(60517,true)],
     [(62137,false),(62145,true)],
     [(62914,false),(60529,true)],
     [(62917,false)],
     [(60522,false),(62914,true),(62917,true),(60549,true)],
     [(62995,false)],
     [(62996,false),(60534,true)],
     [(60525,false),(62995,true),(62996,true),(60553,true)],
     [(60554,false),(60526,true),(62995,true),(62996,true)],
     [(62128,false),(62173,true)],
     [(63663,false),(60563,true)],
     [(63664,false)],
     [(63667,false)],
     [(63668,false)],
     [(60612,false),(63663,true),(63664,true),(63667,true),(63668,true)],
     [(65119,true),(60644,false),(62126,false)],
     [(65119,false),(60705,true)],
     [(65127,false),(60644,true)],
     [(65128,false)],
     [(65131,false)],
     [(65132,false)],
     [(60612,false),(65127,true),(65128,true),(65131,true),(65132,true)],
     [(65435,false),(60721,true)],
     [(65436,false)],
     [(60735,false),(60504,true),(65435,true),(65436,true)],
     [(65586,false),(60505,true)],
     [(65589,false)],
     [(65590,false),(60735,true)],
     [(65592,true),(60736,false),(62125,false)],
     [(65593,false)],
     [(60724,false),(65586,true),(65589,true),(65590,true),(65593,true),(60755,true)],
     [(65592,false),(65586,true),(65589,true),(60723,true),(60755,true)],
     [(65642,false)],
     [(65645,false)],
     [(65646,false)],
     [(65649,false),(62128,true)],
     [(60765,false),(65642,true),(65645,true),(65646,true),(65649,true)],
     [(65663,false)],
     [(65664,false),(62231,true)],
     [(60765,false),(65663,true),(65664,true)],
     [(62137,false),(62247,true)],
     [(66891,false),(62123,true)],
     [(66892,false)],
     [(66893,true),(60813,false),(62123,false)],
     [(66893,false),(60834,true)],
     [(60833,false),(66891,true),(66892,true)],
     [(66995,false),(60806,true)],
     [(66996,false)],
     [(60553,false),(66995,true),(66996,true),(60832,true)],
     [(73015,false),(62126,true)],
     [(73016,false)],
     [(61126,false),(60720,true),(73015,true),(73016,true)],
     [(60501,false),(61131,true)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1702

-- cert35 section SumBatch1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1702 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
open Maths.Counterexample
open MinorDictionary1702 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1702 (db)
open ProductTrace1702 (selector remaining)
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
  4437 ≤ q.core ∧ q.core ≤ 6213 ∧ q.index < 688 ∧
    selector (q.core - 4437) = 1089 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4437 ≤ n ∧ n ≤ 6213 ∧ selector (n - 4437) = 1089 + k ∧
    ProductTrace1702.row (n - 4437) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1702.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 688))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1702.truth base B r) ProductTrace1702.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1702.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1702.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumOrder1702
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1702

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 2 ++ List.range' 3 2)) ++ (List.range' 5 1 ++ (List.range' 6 1 ++ List.range' 7 2))) ++ ((List.range' 9 1 ++ (List.range' 10 1 ++ List.range' 11 2)) ++ (List.range' 13 1 ++ (List.range' 14 2 ++ List.range' 16 1)))) ++ (((List.range' 17 1 ++ (List.range' 18 1 ++ List.range' 19 2)) ++ (List.range' 21 1 ++ (List.range' 22 1 ++ List.range' 23 1))) ++ ((List.range' 24 1 ++ (List.range' 25 1 ++ List.range' 26 1)) ++ (List.range' 27 1 ++ (List.range' 28 1 ++ List.range' 29 1)))))

def packet1 : List Nat :=
  ((((List.range' 30 1 ++ (List.range' 31 1 ++ List.range' 32 1)) ++ (List.range' 33 1 ++ (List.range' 34 2 ++ List.range' 36 1))) ++ ((List.range' 37 1 ++ (List.range' 38 1 ++ List.range' 39 1)) ++ (List.range' 40 1 ++ (List.range' 41 1 ++ List.range' 42 1)))) ++ (((List.range' 43 1 ++ (List.range' 44 1 ++ List.range' 45 1)) ++ (List.range' 46 1 ++ (List.range' 47 21 ++ List.range' 68 6))) ++ ((List.range' 74 1 ++ (List.range' 75 12 ++ List.range' 87 7)) ++ (List.range' 94 40 ++ (List.range' 134 16 ++ List.range' 150 28)))))

def packet2 : List Nat :=
  ((((List.range' 178 8 ++ (List.range' 186 1 ++ List.range' 187 3)) ++ (List.range' 190 12 ++ (List.range' 202 9 ++ List.range' 211 22))) ++ ((List.range' 233 6 ++ (List.range' 239 3 ++ List.range' 242 5)) ++ (List.range' 247 6 ++ (List.range' 253 1 ++ List.range' 254 4)))) ++ (((List.range' 258 1 ++ (List.range' 259 4 ++ List.range' 263 1)) ++ (List.range' 264 1 ++ (List.range' 265 5 ++ List.range' 270 2))) ++ ((List.range' 272 6 ++ (List.range' 278 4 ++ List.range' 282 1)) ++ (List.range' 283 1 ++ (List.range' 284 1 ++ List.range' 285 5)))))

def packet3 : List Nat :=
  ((((List.range' 290 1 ++ (List.range' 291 1 ++ List.range' 292 2)) ++ (List.range' 294 3 ++ (List.range' 297 12 ++ List.range' 309 3))) ++ ((List.range' 312 1 ++ (List.range' 313 16 ++ List.range' 329 3)) ++ (List.range' 332 13 ++ (List.range' 345 4 ++ List.range' 349 5)))) ++ (((List.range' 354 1 ++ (List.range' 355 7 ++ List.range' 362 6)) ++ (List.range' 368 7 ++ (List.range' 375 3 ++ List.range' 378 1))) ++ ((List.range' 379 6 ++ (List.range' 385 2 ++ List.range' 387 3)) ++ (List.range' 390 3 ++ (List.range' 393 4 ++ List.range' 397 6)))))

def packet4 : List Nat :=
  ((((List.range' 403 7 ++ (List.range' 410 5 ++ List.range' 415 1)) ++ (List.range' 416 1 ++ (List.range' 417 2 ++ List.range' 419 1))) ++ ((List.range' 420 1 ++ (List.range' 421 1 ++ List.range' 422 1)) ++ (List.range' 423 4 ++ (List.range' 427 2 ++ List.range' 429 1)))) ++ (((List.range' 430 1 ++ (List.range' 431 2 ++ List.range' 433 2)) ++ (List.range' 435 2 ++ (List.range' 437 9 ++ List.range' 446 2))) ++ ((List.range' 448 3 ++ (List.range' 451 1 ++ List.range' 452 1)) ++ (List.range' 453 9 ++ (List.range' 462 5 ++ List.range' 467 6)))))

def packet5 : List Nat :=
  ((((List.range' 473 2 ++ (List.range' 475 17 ++ List.range' 492 3)) ++ (List.range' 495 24 ++ (List.range' 519 1 ++ List.range' 520 1))) ++ ((List.range' 521 1 ++ (List.range' 522 3 ++ List.range' 525 5)) ++ (List.range' 530 2 ++ (List.range' 532 4 ++ List.range' 536 3)))) ++ (((List.range' 539 1 ++ (List.range' 540 3 ++ List.range' 543 3)) ++ (List.range' 546 5 ++ (List.range' 551 1 ++ List.range' 552 2))) ++ ((List.range' 554 1 ++ (List.range' 555 3 ++ List.range' 558 1)) ++ (List.range' 559 2 ++ (List.range' 561 6 ++ List.range' 567 2)))))

def packet6 : List Nat :=
  ((((List.range' 569 4 ++ (List.range' 573 3 ++ List.range' 576 2)) ++ (List.range' 578 5 ++ (List.range' 583 1 ++ List.range' 584 1))) ++ ((List.range' 585 3 ++ (List.range' 588 1 ++ List.range' 589 2)) ++ (List.range' 591 1 ++ (List.range' 592 1 ++ List.range' 593 4)))) ++ (((List.range' 597 5 ++ (List.range' 602 5 ++ List.range' 607 6)) ++ (List.range' 613 2 ++ (List.range' 615 3 ++ List.range' 618 5))) ++ ((List.range' 623 1 ++ (List.range' 624 7 ++ List.range' 631 11)) ++ (List.range' 642 1 ++ (List.range' 643 3 ++ List.range' 646 3)))))

def packet7 : List Nat :=
  ((((List.range' 649 2 ++ List.range' 651 10) ++ (List.range' 661 3 ++ List.range' 664 1)) ++ ((List.range' 665 3 ++ List.range' 668 2) ++ (List.range' 670 1 ++ (List.range' 671 1 ++ List.range' 672 1)))) ++ (((List.range' 673 2 ++ List.range' 675 1) ++ (List.range' 676 2 ++ List.range' 678 3)) ++ ((List.range' 681 1 ++ List.range' 682 2) ++ (List.range' 684 1 ++ (List.range' 685 1 ++ List.range' 686 2)))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 688 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumColumns1702
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1702

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62154,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62340,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62230,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62341,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨62231,![0,5,1,2,3,4]⟩,⟨62155,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62125,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62232,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨62137,![0,1,2,5,3,4]⟩,⟨62128,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumPilot1702
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1702

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,4,5]⟩,⟨62131,![0,1,2,3,4,5]⟩,⟨62132,![0,1,2,3,4,5]⟩,⟨60506,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60505,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 5,[⟨0,4437,5,true,true,62126⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def groups42 : List Group :=
  [⟨.face 40,[⟨74,4648,6,true,true,60505⟩]⟩]

theorem match42 : passed cols frame0 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 74 1) :=
  (batch columns_checked frame0_checked match42).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 4,[⟨1,4440,4,true,true,60501⟩]⟩,
   ⟨.column 5,[⟨2,4443,5,false,false,60504⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 2) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 5,[⟨3,4447,3,false,true,62717⟩,⟨4,4448,6,false,false,60525⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 3 2) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,4,5]⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 5,[⟨5,4449,3,false,true,62137⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 5 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def groups49 : List Group :=
  [⟨.face 17,[⟨186,4869,6,false,false,60532⟩]⟩]

theorem match49 : passed cols frame3 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 186 1) :=
  (batch columns_checked frame3_checked match49).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,4,5]⟩,⟨62125,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.face 1,[⟨47,4585,5,true,false,396⟩,⟨48,4586,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨49,4587,5,false,false,18⟩,⟨50,4588,5,true,false,402⟩,⟨51,4589,6,false,false,60502⟩,⟨52,4590,6,true,true,60501⟩]⟩,
   ⟨.face 3,[⟨53,4591,5,true,false,408⟩,⟨54,4592,6,true,true,60501⟩]⟩,
   ⟨.face 8,[⟨55,4595,5,true,false,438⟩]⟩,
   ⟨.face 10,[⟨56,4598,5,true,false,450⟩]⟩,
   ⟨.face 11,[⟨57,4601,5,true,false,456⟩]⟩,
   ⟨.face 18,[⟨58,4604,6,true,true,60501⟩]⟩,
   ⟨.face 19,[⟨59,4608,6,true,true,60501⟩]⟩,
   ⟨.face 40,[⟨60,4611,5,false,false,54⟩]⟩,
   ⟨.face 50,[⟨61,4616,5,false,false,114⟩,⟨62,4617,6,true,true,60501⟩]⟩,
   ⟨.face 51,[⟨63,4623,4,true,false,95627⟩,⟨64,4624,5,false,false,120⟩,⟨65,4625,6,true,true,60501⟩]⟩,
   ⟨.face 57,[⟨66,4630,5,false,false,156⟩,⟨67,4631,6,false,false,60502⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 47 21) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover42, ``cover1, ``cover2, ``cover3, ``cover49, ``cover40] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumStress1702
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1702

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame44 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,3,4,5]⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.face 1,[⟨94,4695,3,false,false,10⟩,⟨95,4696,6,true,true,60517⟩]⟩,
   ⟨.face 2,[⟨96,4697,3,false,false,16⟩,⟨97,4698,6,true,true,60517⟩]⟩,
   ⟨.face 3,[⟨98,4699,3,false,false,22⟩,⟨99,4700,6,true,true,60517⟩]⟩,
   ⟨.face 4,[⟨100,4701,3,false,false,28⟩,⟨101,4702,6,true,true,60517⟩]⟩,
   ⟨.face 5,[⟨102,4703,3,false,false,34⟩,⟨103,4704,6,true,true,60517⟩]⟩,
   ⟨.face 6,[⟨104,4705,3,false,false,40⟩,⟨105,4706,6,true,true,60517⟩]⟩,
   ⟨.face 7,[⟨106,4707,3,false,false,46⟩,⟨107,4708,6,true,true,60517⟩]⟩,
   ⟨.face 16,[⟨108,4709,3,false,false,100⟩,⟨109,4710,6,true,true,60517⟩]⟩,
   ⟨.face 17,[⟨110,4711,3,false,false,106⟩,⟨111,4712,6,false,false,60518⟩,⟨112,4713,6,true,true,60517⟩]⟩,
   ⟨.face 18,[⟨113,4714,3,false,false,112⟩,⟨114,4715,6,true,true,60517⟩]⟩,
   ⟨.face 19,[⟨115,4716,3,false,false,118⟩,⟨116,4717,6,true,true,60517⟩]⟩,
   ⟨.face 20,[⟨117,4718,3,false,false,124⟩,⟨118,4719,6,true,true,60517⟩]⟩,
   ⟨.face 21,[⟨119,4720,3,false,false,130⟩,⟨120,4721,6,true,true,60517⟩]⟩,
   ⟨.face 22,[⟨121,4722,3,false,false,136⟩,⟨122,4723,6,true,true,60517⟩]⟩,
   ⟨.face 23,[⟨123,4724,3,false,false,142⟩,⟨124,4725,6,true,true,60517⟩]⟩,
   ⟨.face 40,[⟨125,4728,3,false,false,196⟩]⟩,
   ⟨.face 42,[⟨126,4731,3,false,false,208⟩]⟩,
   ⟨.face 48,[⟨127,4734,3,false,false,292⟩]⟩,
   ⟨.face 49,[⟨128,4737,3,false,false,298⟩]⟩,
   ⟨.face 50,[⟨129,4740,3,false,false,304⟩]⟩,
   ⟨.face 51,[⟨130,4744,5,true,true,99276⟩,⟨131,4745,6,true,true,60517⟩]⟩,
   ⟨.face 55,[⟨132,4748,3,false,false,334⟩]⟩,
   ⟨.face 56,[⟨133,4751,3,false,false,292⟩]⟩]

theorem match45 : passed cols frame44 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 94 40) :=
  (batch columns_checked frame44_checked match45).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61509,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61967,![1,2,3,4,5,0]⟩,⟨62049,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,3,4,5]⟩]
        else ![⟨62339,![1,2,3,4,5,0]⟩,⟨61510,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61968,![1,2,3,4,5,0]⟩,⟨62050,![1,2,3,4,5,0]⟩,⟨62580,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 57,[⟨686,6210,1,false,false,534118⟩]⟩,
   ⟨.face 61,[⟨687,6213,6,false,false,62118⟩]⟩]

theorem match185 : passed cols frame174 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 686 2) :=
  (batch columns_checked frame174_checked match185).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover45, ``cover185] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumPacked1702_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1702

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,2,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,4,5,3]⟩,⟨60522,![0,1,2,4,5,3]⟩,⟨60530,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60538,![0,1,2,4,5,3]⟩,⟨60544,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60549,![0,1,2,3,5,4]⟩,⟨60551,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,2,4,5,3]⟩,⟨60521,![0,1,2,4,5,3]⟩,⟨60529,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60537,![0,1,2,4,5,3]⟩,⟨60543,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60550,![0,1,2,3,5,4]⟩,⟨60552,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 4,[⟨6,4452,4,true,true,60522⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 6 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,2,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,4,5,3]⟩,⟨60526,![0,1,2,4,5,3]⟩,⟨60534,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60542,![0,1,2,4,5,3]⟩,⟨60548,![0,1,2,4,5,3]⟩,⟨60552,![0,1,2,4,5,3]⟩,⟨60554,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,4,5,3]⟩,⟨60525,![0,1,2,4,5,3]⟩,⟨60533,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60541,![0,1,2,4,5,3]⟩,⟨60547,![0,1,2,4,5,3]⟩,⟨60551,![0,1,2,4,5,3]⟩,⟨60553,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 4,[⟨7,4455,4,false,false,60525⟩,⟨8,4456,6,false,false,60554⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 2) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62172,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62173,![0,1,2,3,4,5]⟩,⟨60573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 5,[⟨9,4457,4,false,true,62128⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 9 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def groups57 : List Group :=
  [⟨.face 0,[⟨247,5028,6,false,false,60574⟩]⟩,
   ⟨.face 1,[⟨248,5029,4,true,true,11⟩]⟩,
   ⟨.face 19,[⟨249,5032,4,true,true,23⟩]⟩,
   ⟨.face 36,[⟨250,5037,4,true,true,221⟩,⟨251,5038,6,false,false,60574⟩]⟩,
   ⟨.face 37,[⟨252,5041,6,false,false,60574⟩]⟩]

theorem match57 : passed cols frame6 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 247 6) :=
  (batch columns_checked frame6_checked match57).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60564,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62185,![0,1,2,4,5,3]⟩,⟨60598,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60612,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60618,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,2,4,5,3]⟩,⟨62176,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60597,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60611,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60617,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 3,[⟨10,4462,6,false,false,60612⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 10 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def groups64 : List Group :=
  [⟨.face 40,[⟨265,5104,6,false,false,60618⟩]⟩,
   ⟨.face 49,[⟨266,5107,6,false,false,60618⟩]⟩,
   ⟨.face 53,[⟨267,5110,2,true,true,297⟩]⟩,
   ⟨.face 55,[⟨268,5115,2,true,true,309⟩]⟩,
   ⟨.face 60,[⟨269,5118,6,false,false,60618⟩]⟩]

theorem match64 : passed cols frame7 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 265 5) :=
  (batch columns_checked frame7_checked match64).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60611,![0,1,3,4,5,2]⟩,⟨60643,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62226,![0,1,3,4,5,2]⟩,⟨60705,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60720,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60612,![0,1,3,4,5,2]⟩,⟨60644,![0,1,3,4,5,2]⟩,⟨62217,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60706,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60719,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 1,[⟨11,4464,4,true,false,65119⟩]⟩,
   ⟨.column 3,[⟨12,4469,3,false,false,60612⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 11 2) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def groups75 : List Group :=
  [⟨.face 58,[⟨294,5208,2,true,true,351⟩]⟩,
   ⟨.face 63,[⟨295,5214,1,true,true,154236⟩,⟨296,5215,2,true,true,357⟩]⟩]

theorem match75 : passed cols frame8 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 294 3) :=
  (batch columns_checked frame8_checked match75).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,2,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60735,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60741,![0,1,2,3,5,4]⟩,⟨60745,![0,1,2,3,5,4]⟩,⟨60747,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60721,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60736,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60742,![0,1,2,3,5,4]⟩,⟨60746,![0,1,2,3,5,4]⟩,⟨60748,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 1,[⟨13,4472,6,false,false,60735⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 13 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,2,3,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60506,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60724,![0,1,2,4,5,3]⟩,⟨60736,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60749,![0,1,2,3,5,4]⟩,⟨60753,![0,1,2,3,5,4]⟩,⟨60755,![0,1,2,3,5,4]⟩,⟨60757,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60505,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,4,5,3]⟩,⟨60735,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60750,![0,1,2,3,5,4]⟩,⟨60754,![0,1,2,3,5,4]⟩,⟨60756,![0,1,2,3,5,4]⟩,⟨60758,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 4,[⟨14,4478,4,true,true,60724⟩,⟨15,4479,5,true,true,65592⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 14 2) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,2,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60759,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60766,![0,1,2,3,4,5]⟩,⟨60768,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62134,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60760,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60765,![0,1,2,3,4,5]⟩,⟨60767,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 5,[⟨16,4484,6,true,true,60765⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 16 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62135,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62245,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60761,![0,1,2,3,5,4]⟩,⟨60765,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60762,![0,1,2,3,5,4]⟩,⟨60766,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 4,[⟨17,4487,6,false,false,60765⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 17 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60780,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,4,5]⟩,⟨60779,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 5,[⟨18,4488,3,false,true,62137⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 18 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def groups84 : List Group :=
  [⟨.face 36,[⟨354,5367,3,true,true,220⟩]⟩]

theorem match84 : passed cols frame13 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 354 1) :=
  (batch columns_checked frame13_checked match84).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60771,![0,1,3,4,5,2]⟩,⟨62258,![0,1,3,4,5,2]⟩,⟨60813,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60833,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60842,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60772,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60814,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨60834,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60841,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 2,[⟨19,4492,5,false,true,66893⟩,⟨20,4493,6,false,false,60833⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 19 2) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def groups97 : List Group :=
  [⟨.face 11,[⟨410,5516,1,false,false,56⟩]⟩,
   ⟨.face 40,[⟨411,5519,6,true,true,60841⟩]⟩,
   ⟨.face 57,[⟨412,5520,6,true,true,60841⟩]⟩,
   ⟨.face 63,[⟨413,5524,1,false,false,368⟩,⟨414,5525,2,false,false,181370⟩]⟩]

theorem match97 : passed cols frame14 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 410 5) :=
  (batch columns_checked frame14_checked match97).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60554,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60777,![0,1,3,4,5,2]⟩,⟨60805,![0,1,3,4,5,2]⟩,⟨60819,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60831,![0,1,3,4,5,2]⟩,⟨60839,![0,1,3,4,5,2]⟩,⟨60841,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60553,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60778,![0,1,3,4,5,2]⟩,⟨60806,![0,1,3,4,5,2]⟩,⟨60820,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60832,![0,1,3,4,5,2]⟩,⟨60840,![0,1,3,4,5,2]⟩,⟨60842,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 1,[⟨21,4496,1,false,false,60553⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 21 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,9,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60720,![0,2,3,4,5,1]⟩,⟨60842,![0,2,3,4,5,1]⟩,⟨60990,![0,2,3,4,5,1]⟩,⟨61060,![0,2,3,4,5,1]⟩,⟨61096,![0,2,3,4,5,1]⟩,⟨61118,![0,2,3,4,5,1]⟩,⟨61126,![0,2,3,4,5,1]⟩,⟨61128,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60719,![0,2,3,4,5,1]⟩,⟨60841,![0,2,3,4,5,1]⟩,⟨60989,![0,2,3,4,5,1]⟩,⟨61059,![0,2,3,4,5,1]⟩,⟨61095,![0,2,3,4,5,1]⟩,⟨61117,![0,2,3,4,5,1]⟩,⟨61125,![0,2,3,4,5,1]⟩,⟨61127,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 1,[⟨22,4499,6,false,false,61126⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 22 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![1,2,3,4,12],
   fun i b => (if b then ![⟨60501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61129,![0,1,2,3,5,4]⟩,⟨61131,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61133,![0,1,2,3,5,4]⟩,⟨61135,![0,1,2,3,5,4]⟩,⟨61137,![0,1,2,3,5,4]⟩,⟨61139,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61130,![0,1,2,3,5,4]⟩,⟨61132,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61134,![0,1,2,3,5,4]⟩,⟨61136,![0,1,2,3,5,4]⟩,⟨61138,![0,1,2,3,5,4]⟩,⟨61140,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 0,[⟨23,4500,0,true,true,60501⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 23 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![1,2,3,5,12],
   fun i b => (if b then ![⟨60503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61130,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61141,![0,1,2,3,5,4]⟩,⟨61143,![0,1,2,3,5,4]⟩,⟨61145,![0,1,2,3,5,4]⟩,⟨61147,![0,1,2,3,5,4]⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨61151,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61129,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61142,![0,1,2,3,5,4]⟩,⟨61144,![0,1,2,3,5,4]⟩,⟨61146,![0,1,2,3,5,4]⟩,⟨61148,![0,1,2,3,5,4]⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨61152,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 5,[⟨24,4503,6,true,true,61152⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 24 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,3,5,4]⟩,⟨62366,![0,1,2,3,5,4]⟩,⟨61157,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62352,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61158,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 1,[⟨25,4504,4,true,false,62126⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def groups118 : List Group :=
  [⟨.face 32,[⟨462,5665,4,false,false,197⟩,⟨463,5666,6,true,true,61163⟩]⟩,
   ⟨.face 34,[⟨464,5669,6,true,true,61163⟩]⟩,
   ⟨.face 35,[⟨465,5672,6,true,true,61163⟩]⟩,
   ⟨.face 37,[⟨466,5675,6,true,true,61163⟩]⟩]

theorem match118 : passed cols frame19 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 462 5) :=
  (batch columns_checked frame19_checked match118).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![1,2,3,6,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,4,5,3]⟩,⟨61142,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61153,![0,1,2,3,5,4]⟩,⟨61155,![0,1,2,3,5,4]⟩,⟨61159,![0,1,2,3,5,4]⟩,⟨61161,![0,1,2,3,5,4]⟩,⟨61163,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,4,5,3]⟩,⟨61141,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61154,![0,1,2,3,5,4]⟩,⟨61156,![0,1,2,3,5,4]⟩,⟨61160,![0,1,2,3,5,4]⟩,⟨61162,![0,1,2,3,5,4]⟩,⟨61164,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 4,[⟨26,4507,4,false,false,61131⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62391,![0,1,2,3,4,5]⟩,⟨61224,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61223,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 5,[⟨27,4508,3,true,false,62137⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 27 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def groups123 : List Group :=
  [⟨.face 0,[⟨495,5749,3,false,false,4⟩,⟨496,5750,6,true,true,61223⟩]⟩,
   ⟨.face 1,[⟨497,5751,3,false,false,10⟩,⟨498,5752,6,true,true,61223⟩]⟩,
   ⟨.face 2,[⟨499,5753,3,false,false,16⟩]⟩,
   ⟨.face 3,[⟨500,5754,3,false,false,22⟩]⟩,
   ⟨.face 4,[⟨501,5755,3,false,false,28⟩]⟩,
   ⟨.face 5,[⟨502,5756,3,false,false,34⟩]⟩,
   ⟨.face 7,[⟨503,5757,3,false,false,46⟩]⟩,
   ⟨.face 16,[⟨504,5758,3,false,false,100⟩,⟨505,5759,6,true,true,61223⟩]⟩,
   ⟨.face 18,[⟨506,5760,3,false,false,112⟩]⟩,
   ⟨.face 19,[⟨507,5761,3,false,false,118⟩,⟨508,5762,6,true,true,61223⟩]⟩,
   ⟨.face 21,[⟨509,5763,3,false,false,130⟩]⟩,
   ⟨.face 23,[⟨510,5764,3,false,false,142⟩]⟩,
   ⟨.face 32,[⟨511,5767,3,false,false,196⟩]⟩,
   ⟨.face 33,[⟨512,5769,5,false,true,285317⟩]⟩,
   ⟨.face 34,[⟨513,5773,3,false,false,208⟩,⟨514,5774,5,false,true,285321⟩]⟩,
   ⟨.face 35,[⟨515,5777,3,false,false,214⟩]⟩,
   ⟨.face 41,[⟨516,5780,3,false,false,202⟩]⟩,
   ⟨.face 43,[⟨517,5783,3,false,false,214⟩]⟩,
   ⟨.face 51,[⟨518,5786,3,false,false,310⟩]⟩]

theorem match123 : passed cols frame21 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 495 24) :=
  (batch columns_checked frame21_checked match123).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![1,2,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,2,3,4,5]⟩,⟨61258,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61257,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 5,[⟨28,4511,6,false,false,62407⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 28 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![1,3,4,10,11],
   fun i b => (if b then ![⟨60563,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62349,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61302,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61322,![0,1,2,3,4,5]⟩]
        else ![⟨60564,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,1,2,4,5,3]⟩,⟨61301,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61311,![0,1,2,4,5,3]⟩,⟨62422,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61321,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 0,[⟨29,4514,0,true,true,60563⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 29 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62423,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62427,![0,1,2,3,4,5]⟩,⟨61326,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61325,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 5,[⟨30,4515,4,true,false,62128⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 30 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def groups135 : List Group :=
  [⟨.face 0,[⟨546,5847,4,false,false,5⟩]⟩,
   ⟨.face 4,[⟨547,5848,4,false,false,29⟩]⟩,
   ⟨.face 32,[⟨548,5851,6,true,true,61325⟩]⟩,
   ⟨.face 36,[⟨549,5854,4,false,false,221⟩]⟩,
   ⟨.face 40,[⟨550,5859,6,true,true,61325⟩]⟩]

theorem match135 : passed cols frame24 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 546 5) :=
  (batch columns_checked frame24_checked match135).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,3,5,11,12],
   fun i b => (if b then ![⟨60579,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61152,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61332,![0,1,2,4,5,3]⟩,⟨61340,![0,1,2,4,5,3]⟩,⟨61350,![0,1,2,4,5,3]⟩,⟨61354,![0,1,2,4,5,3]⟩,⟨61356,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60580,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61151,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61296,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61331,![0,1,2,4,5,3]⟩,⟨61339,![0,1,2,4,5,3]⟩,⟨61349,![0,1,2,4,5,3]⟩,⟨61353,![0,1,2,4,5,3]⟩,⟨61355,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨31,4518,6,false,false,61332⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 31 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61301,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61362,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨61376,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61382,![0,1,2,3,4,5]⟩]
        else ![⟨62185,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61302,![0,1,3,4,5,2]⟩,⟨62430,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61361,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61381,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 3,[⟨32,4523,6,false,false,61376⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 32 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def groups142 : List Group :=
  [⟨.face 32,[⟨561,5908,2,true,true,195⟩]⟩,
   ⟨.face 48,[⟨562,5911,6,false,false,61382⟩]⟩,
   ⟨.face 52,[⟨563,5916,2,true,true,291⟩,⟨564,5917,6,false,false,61382⟩]⟩,
   ⟨.face 55,[⟨565,5920,2,true,true,309⟩]⟩,
   ⟨.face 57,[⟨566,5923,6,false,false,61382⟩]⟩]

theorem match142 : passed cols frame26 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 561 6) :=
  (batch columns_checked frame26_checked match142).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,3,6,11,12],
   fun i b => (if b then ![⟨60591,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61164,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61305,![0,1,3,4,5,2]⟩,⟨61331,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61366,![0,1,2,4,5,3]⟩,⟨61374,![0,1,2,4,5,3]⟩,⟨61380,![0,1,2,4,5,3]⟩,⟨61382,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60592,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61163,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61306,![0,1,3,4,5,2]⟩,⟨61332,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61365,![0,1,2,4,5,3]⟩,⟨61373,![0,1,2,4,5,3]⟩,⟨61379,![0,1,2,4,5,3]⟩,⟨61381,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 2,[⟨33,4528,2,false,false,61163⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 33 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,3,7,10,11],
   fun i b => (if b then ![⟨60597,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62432,![0,1,3,4,5,2]⟩,⟨61361,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61388,![0,1,2,4,5,3]⟩,⟨62442,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61398,![0,1,2,3,4,5]⟩]
        else ![⟨60598,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61362,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61397,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨34,4531,0,false,false,60598⟩]⟩,
   ⟨.column 2,[⟨35,4536,6,false,false,61388⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 34 2) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,5,9,11,12],
   fun i b => (if b then ![⟨60675,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61244,![0,2,3,4,5,1]⟩,⟨61354,![0,2,3,4,5,1]⟩,⟨61430,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61473,![0,1,3,4,5,2]⟩,⟨61489,![0,1,3,4,5,2]⟩,⟨61497,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60676,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61243,![0,2,3,4,5,1]⟩,⟨61353,![0,2,3,4,5,1]⟩,⟨61429,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61474,![0,1,3,4,5,2]⟩,⟨61490,![0,1,3,4,5,2]⟩,⟨61498,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 0,[⟨36,4539,6,true,true,61474⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 36 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,6,7,10,11],
   fun i b => (if b then ![⟨62222,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61362,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62455,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61510,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62404,![0,2,3,4,5,1]⟩,⟨61361,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62463,![0,1,2,4,5,3]⟩,⟨61509,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 3,[⟨37,4542,3,true,true,61362⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 37 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨62226,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61376,![0,2,3,4,5,1]⟩,⟨61440,![0,2,3,4,5,1]⟩,⟨62458,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61509,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61524,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61375,![0,2,3,4,5,1]⟩,⟨61439,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61510,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 3,[⟨38,4547,3,true,true,61376⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 38 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,6,9,11,12],
   fun i b => (if b then ![⟨60695,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61264,![0,2,3,4,5,1]⟩,⟨61380,![0,2,3,4,5,1]⟩,⟨61444,![0,2,3,4,5,1]⟩,⟨61474,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61513,![0,1,3,4,5,2]⟩,⟨61519,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61524,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60696,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61263,![0,2,3,4,5,1]⟩,⟨61379,![0,2,3,4,5,1]⟩,⟨61443,![0,2,3,4,5,1]⟩,⟨61473,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61514,![0,1,3,4,5,2]⟩,⟨61520,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61523,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 2,[⟨39,4552,2,true,true,61264⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 39 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,6,10,11,12],
   fun i b => (if b then ![⟨60697,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61266,![0,2,3,4,5,1]⟩,⟨61382,![0,2,3,4,5,1]⟩,⟨61446,![0,2,3,4,5,1]⟩,⟨61476,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61515,![0,1,3,4,5,2]⟩,⟨61521,![0,1,3,4,5,2]⟩,⟨61523,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60698,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61265,![0,2,3,4,5,1]⟩,⟨61381,![0,2,3,4,5,1]⟩,⟨61445,![0,2,3,4,5,1]⟩,⟨61475,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61516,![0,1,3,4,5,2]⟩,⟨61522,![0,1,3,4,5,2]⟩,⟨61524,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 3,[⟨40,4557,3,true,true,61382⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 40 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![2,3,6,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61153,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61549,![0,1,3,4,5,2]⟩,⟨61585,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61627,![0,1,2,3,5,4]⟩,⟨61631,![0,1,2,3,5,4]⟩,⟨61633,![0,1,2,3,5,4]⟩,⟨61635,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61550,![0,1,3,4,5,2]⟩,⟨61586,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61628,![0,1,2,3,5,4]⟩,⟨61632,![0,1,2,3,5,4]⟩,⟨61634,![0,1,2,3,5,4]⟩,⟨61636,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 4,[⟨41,4562,4,true,true,61549⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 41 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![2,3,6,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61557,![0,1,3,4,5,2]⟩,⟨61595,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61634,![0,1,2,4,5,3]⟩,⟨61646,![0,1,2,4,5,3]⟩,⟨61652,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61655,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61162,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61558,![0,1,3,4,5,2]⟩,⟨61596,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61633,![0,1,2,4,5,3]⟩,⟨61645,![0,1,2,4,5,3]⟩,⟨61651,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61656,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 1,[⟨42,4565,1,false,false,61162⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 42 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover57, ``cover7, ``cover64, ``cover8, ``cover75, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover84, ``cover14, ``cover97, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover118, ``cover20, ``cover21, ``cover123, ``cover22, ``cover23, ``cover24, ``cover135, ``cover25, ``cover26, ``cover142, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame36 : Frame :=
  ⟨![2,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62535,![0,1,2,3,4,5]⟩,⟨61790,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61789,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 5,[⟨43,4568,6,false,false,62535⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 43 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![2,6,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61253,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61636,![0,2,3,4,5,1]⟩,⟨61718,![0,2,3,4,5,1]⟩,⟨61756,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61792,![0,1,2,4,5,3]⟩,⟨61796,![0,1,2,4,5,3]⟩,⟨61798,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61254,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61635,![0,2,3,4,5,1]⟩,⟨61717,![0,2,3,4,5,1]⟩,⟨61755,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61791,![0,1,2,4,5,3]⟩,⟨61795,![0,1,2,4,5,3]⟩,⟨61797,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 4,[⟨44,4573,4,false,false,61717⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 44 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![2,6,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61265,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61656,![0,2,3,4,5,1]⟩,⟨61730,![0,2,3,4,5,1]⟩,⟨61764,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61797,![0,1,3,4,5,2]⟩,⟨61805,![0,1,3,4,5,2]⟩,⟨61807,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61266,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61655,![0,2,3,4,5,1]⟩,⟨61729,![0,2,3,4,5,1]⟩,⟨61763,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61798,![0,1,3,4,5,2]⟩,⟨61806,![0,1,3,4,5,2]⟩,⟨61808,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 1,[⟨45,4576,1,true,true,61265⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 45 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![4,6,10,11,12],
   fun i b => (if b then ![⟨61037,![1,2,3,4,5,0]⟩,⟨61445,![1,2,3,4,5,0]⟩,⟨61729,![1,2,3,4,5,0]⟩,⟨61877,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62016,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62055,![0,1,3,4,5,2]⟩,⟨62061,![0,1,3,4,5,2]⟩,⟨62063,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61038,![1,2,3,4,5,0]⟩,⟨61446,![1,2,3,4,5,0]⟩,⟨61730,![1,2,3,4,5,0]⟩,⟨61878,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62015,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62056,![0,1,3,4,5,2]⟩,⟨62062,![0,1,3,4,5,2]⟩,⟨62064,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 4,[⟨46,4584,1,false,false,92134⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 46 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62127,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62128,![0,1,2,3,4,5]⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.face 1,[⟨68,4632,4,true,true,11⟩]⟩,
   ⟨.face 4,[⟨69,4633,4,true,true,29⟩]⟩,
   ⟨.face 5,[⟨70,4634,4,true,true,35⟩,⟨71,4635,6,false,false,60504⟩]⟩,
   ⟨.face 40,[⟨72,4640,6,false,false,60504⟩]⟩,
   ⟨.face 49,[⟨73,4643,4,true,true,203⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 68 6) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62131,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62136,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 17,[⟨75,4649,5,false,false,108⟩,⟨76,4650,6,true,true,60513⟩]⟩,
   ⟨.face 18,[⟨77,4654,1,true,false,98335⟩,⟨78,4655,6,true,true,60513⟩]⟩,
   ⟨.face 19,[⟨79,4658,6,true,true,60513⟩]⟩,
   ⟨.face 50,[⟨80,4661,6,true,true,60513⟩]⟩,
   ⟨.face 51,[⟨81,4666,5,false,false,120⟩,⟨82,4667,6,true,true,60513⟩]⟩,
   ⟨.face 52,[⟨83,4670,5,false,false,126⟩]⟩,
   ⟨.face 56,[⟨84,4673,5,false,false,150⟩]⟩,
   ⟨.face 57,[⟨85,4676,5,false,false,156⟩,⟨86,4677,6,false,false,60514⟩]⟩]

theorem match43 : passed cols frame42 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 75 12) :=
  (batch columns_checked frame42_checked match43).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62128,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,5,4]⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 33,[⟨87,4678,4,true,true,203⟩,⟨88,4679,6,false,false,60516⟩]⟩,
   ⟨.face 34,[⟨89,4682,6,false,false,60516⟩]⟩,
   ⟨.face 36,[⟨90,4687,4,true,true,221⟩,⟨91,4688,6,false,false,60516⟩]⟩,
   ⟨.face 52,[⟨92,4691,6,false,false,60516⟩]⟩,
   ⟨.face 53,[⟨93,4694,6,false,false,60516⟩]⟩]

theorem match44 : passed cols frame43 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 87 7) :=
  (batch columns_checked frame43_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 9,[⟨134,4752,5,false,true,444⟩,⟨135,4753,5,true,true,60⟩,⟨136,4754,6,false,false,60522⟩]⟩,
   ⟨.face 10,[⟨137,4755,5,false,true,450⟩,⟨138,4756,5,true,true,66⟩,⟨139,4757,6,false,false,60522⟩]⟩,
   ⟨.face 11,[⟨140,4758,5,false,true,456⟩,⟨141,4759,5,true,true,72⟩,⟨142,4760,6,false,false,60522⟩]⟩,
   ⟨.face 32,[⟨143,4763,6,false,false,60522⟩]⟩,
   ⟨.face 33,[⟨144,4766,6,false,false,60522⟩]⟩,
   ⟨.face 34,[⟨145,4769,6,false,false,60522⟩]⟩,
   ⟨.face 45,[⟨146,4772,5,true,true,84⟩]⟩,
   ⟨.face 46,[⟨147,4775,5,true,true,90⟩]⟩,
   ⟨.face 57,[⟨148,4778,5,true,true,156⟩]⟩,
   ⟨.face 58,[⟨149,4781,6,false,false,60522⟩]⟩]

theorem match46 : passed cols frame45 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 134 16) :=
  (batch columns_checked frame45_checked match46).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62137,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62141,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 8,[⟨150,4784,6,true,true,60525⟩]⟩,
   ⟨.face 33,[⟨151,4785,3,false,false,202⟩,⟨152,4786,6,false,false,60526⟩,⟨153,4787,6,true,true,60525⟩]⟩,
   ⟨.face 34,[⟨154,4788,3,false,false,208⟩,⟨155,4789,6,true,true,60525⟩]⟩,
   ⟨.face 35,[⟨156,4790,3,false,false,214⟩,⟨157,4791,6,true,true,60525⟩]⟩,
   ⟨.face 36,[⟨158,4794,3,false,false,220⟩]⟩,
   ⟨.face 37,[⟨159,4797,3,false,false,226⟩]⟩,
   ⟨.face 38,[⟨160,4800,3,false,false,232⟩]⟩,
   ⟨.face 39,[⟨161,4803,3,false,false,238⟩]⟩,
   ⟨.face 45,[⟨162,4806,3,false,false,226⟩]⟩,
   ⟨.face 49,[⟨163,4809,6,true,true,60525⟩]⟩,
   ⟨.face 50,[⟨164,4812,3,false,false,304⟩]⟩,
   ⟨.face 51,[⟨165,4815,6,true,true,60525⟩]⟩,
   ⟨.face 52,[⟨166,4821,3,false,false,316⟩,⟨167,4822,4,false,false,100786⟩]⟩,
   ⟨.face 53,[⟨168,4828,3,false,false,322⟩,⟨169,4829,4,false,false,100794⟩]⟩,
   ⟨.face 54,[⟨170,4835,3,false,false,328⟩,⟨171,4836,4,false,false,100802⟩]⟩,
   ⟨.face 56,[⟨172,4839,6,true,true,60525⟩]⟩,
   ⟨.face 57,[⟨173,4844,3,false,false,298⟩,⟨174,4845,6,true,true,60525⟩]⟩,
   ⟨.face 58,[⟨175,4850,3,false,false,304⟩,⟨176,4851,6,true,true,60525⟩]⟩,
   ⟨.face 59,[⟨177,4854,6,true,true,60525⟩]⟩]

theorem match47 : passed cols frame46 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 150 28) :=
  (batch columns_checked frame46_checked match47).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62144,![0,1,2,3,4,5]⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 9,[⟨178,4855,6,true,true,60529⟩]⟩,
   ⟨.face 12,[⟨179,4856,4,true,false,461⟩,⟨180,4857,6,true,true,60529⟩]⟩,
   ⟨.face 13,[⟨181,4858,4,true,false,467⟩,⟨182,4859,6,true,true,60529⟩]⟩,
   ⟨.face 41,[⟨183,4862,6,true,true,60529⟩]⟩,
   ⟨.face 44,[⟨184,4865,6,true,true,60529⟩]⟩,
   ⟨.face 45,[⟨185,4868,6,true,true,60529⟩]⟩]

theorem match48 : passed cols frame47 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 178 8) :=
  (batch columns_checked frame47_checked match48).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60534,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62144,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60533,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 5,[⟨187,4873,4,true,true,101812⟩]⟩,
   ⟨.face 37,[⟨188,4878,6,false,false,60534⟩]⟩,
   ⟨.face 49,[⟨189,4882,4,true,true,102252⟩]⟩]

theorem match50 : passed cols frame48 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 187 3) :=
  (batch columns_checked frame48_checked match50).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,2,4,5,3]⟩,⟨62140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60550,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 25,[⟨190,4883,5,false,false,156⟩,⟨191,4884,5,true,false,540⟩,⟨192,4885,6,true,true,60549⟩]⟩,
   ⟨.face 27,[⟨193,4888,6,true,true,60549⟩]⟩,
   ⟨.face 40,[⟨194,4893,5,false,false,54⟩,⟨195,4894,6,true,true,60549⟩]⟩,
   ⟨.face 41,[⟨196,4897,6,true,true,60549⟩]⟩,
   ⟨.face 48,[⟨197,4900,6,true,true,60549⟩]⟩,
   ⟨.face 49,[⟨198,4903,6,true,true,60549⟩]⟩,
   ⟨.face 58,[⟨199,4908,5,false,false,162⟩,⟨200,4909,6,true,true,60549⟩]⟩,
   ⟨.face 59,[⟨201,4912,6,true,true,60549⟩]⟩]

theorem match51 : passed cols frame49 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 190 12) :=
  (batch columns_checked frame49_checked match51).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62144,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60552,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨62152,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 41,[⟨202,4913,4,true,true,251⟩,⟨203,4914,6,false,false,60552⟩,⟨204,4915,6,true,true,60551⟩]⟩,
   ⟨.face 42,[⟨205,4918,6,false,false,60552⟩]⟩,
   ⟨.face 44,[⟨206,4921,6,false,false,60552⟩]⟩,
   ⟨.face 59,[⟨207,4924,4,false,true,647⟩,⟨208,4925,6,false,false,60552⟩]⟩,
   ⟨.face 60,[⟨209,4928,4,false,true,653⟩,⟨210,4929,6,false,false,60552⟩]⟩]

theorem match52 : passed cols frame50 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 202 9) :=
  (batch columns_checked frame50_checked match52).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60554,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62145,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62150,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60553,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 8,[⟨211,4934,3,false,false,4⟩]⟩,
   ⟨.face 16,[⟨212,4937,6,true,true,60553⟩]⟩,
   ⟨.face 17,[⟨213,4940,6,true,true,60553⟩]⟩,
   ⟨.face 25,[⟨214,4943,6,true,true,60553⟩]⟩,
   ⟨.face 32,[⟨215,4946,3,false,false,196⟩]⟩,
   ⟨.face 40,[⟨216,4949,3,false,false,196⟩]⟩,
   ⟨.face 41,[⟨217,4952,3,false,false,202⟩]⟩,
   ⟨.face 49,[⟨218,4953,3,false,false,298⟩,⟨219,4954,3,true,false,682⟩,⟨220,4955,6,true,true,60553⟩]⟩,
   ⟨.face 50,[⟨221,4960,3,false,false,304⟩,⟨222,4961,6,true,true,60553⟩]⟩,
   ⟨.face 51,[⟨223,4967,3,false,false,310⟩,⟨224,4968,6,true,true,60553⟩]⟩,
   ⟨.face 52,[⟨225,4972,2,false,true,107593⟩,⟨226,4973,3,false,false,316⟩]⟩,
   ⟨.face 53,[⟨227,4976,3,false,false,322⟩]⟩,
   ⟨.face 58,[⟨228,4979,6,true,true,60553⟩]⟩,
   ⟨.face 59,[⟨229,4983,1,false,false,107618⟩,⟨230,4984,6,true,true,60553⟩]⟩,
   ⟨.face 60,[⟨231,4987,3,false,false,316⟩]⟩,
   ⟨.face 63,[⟨232,4992,3,false,false,334⟩]⟩]

theorem match53 : passed cols frame51 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 211 22) :=
  (batch columns_checked frame51_checked match53).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62155,![0,1,2,3,4,5]⟩,⟨62156,![0,1,2,3,4,5]⟩,⟨60556,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60555,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 2,[⟨233,4993,6,false,false,60556⟩]⟩,
   ⟨.face 8,[⟨234,4994,6,false,false,60556⟩]⟩,
   ⟨.face 10,[⟨235,4995,2,false,true,447⟩,⟨236,4996,6,false,false,60556⟩]⟩,
   ⟨.face 32,[⟨237,4999,6,false,false,60556⟩]⟩,
   ⟨.face 63,[⟨238,5006,2,true,true,357⟩]⟩]

theorem match54 : passed cols frame52 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 233 6) :=
  (batch columns_checked frame52_checked match54).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60560,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62157,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,3,4,5]⟩,⟨62162,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60559,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 6,[⟨239,5007,5,true,false,426⟩,⟨240,5008,6,true,true,60559⟩]⟩,
   ⟨.face 63,[⟨241,5015,5,false,false,192⟩]⟩]

theorem match55 : passed cols frame53 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 239 3) :=
  (batch columns_checked frame53_checked match55).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60563,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60568,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62164,![0,1,2,3,5,4]⟩,⟨60564,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60567,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 34,[⟨242,5016,2,true,true,207⟩,⟨243,5017,6,false,false,60568⟩]⟩,
   ⟨.face 44,[⟨244,5020,6,false,false,60568⟩]⟩,
   ⟨.face 46,[⟨245,5023,6,false,false,60568⟩]⟩,
   ⟨.face 58,[⟨246,5027,4,true,true,111048⟩]⟩]

theorem match56 : passed cols frame54 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 242 5) :=
  (batch columns_checked frame54_checked match56).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62167,![0,1,2,3,5,4]⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62174,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62176,![0,1,2,3,4,5]⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 63,[⟨253,5050,2,false,false,357⟩]⟩]

theorem match58 : passed cols frame55 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 253 1) :=
  (batch columns_checked frame55_checked match58).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62156,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62168,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62173,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62175,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 40,[⟨254,5057,6,false,false,60580⟩]⟩,
   ⟨.face 52,[⟨255,5063,2,true,true,114768⟩,⟨256,5064,6,true,true,60579⟩]⟩,
   ⟨.face 53,[⟨257,5070,2,true,true,114780⟩]⟩]

theorem match59 : passed cols frame56 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 254 4) :=
  (batch columns_checked frame56_checked match59).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,2,3,5,4]⟩,⟨62183,![0,1,2,3,5,4]⟩,⟨60585,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,4,5,3]⟩,⟨62168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60586,![0,1,2,3,5,4]⟩,⟨62185,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 33,[⟨258,5073,6,false,false,60592⟩]⟩]

theorem match60 : passed cols frame57 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 258 1) :=
  (batch columns_checked frame57_checked match60).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,3,5,4]⟩,⟨60597,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60602,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62188,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60598,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60601,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 32,[⟨259,5076,6,true,true,60601⟩]⟩,
   ⟨.face 34,[⟨260,5078,2,false,false,121162⟩]⟩,
   ⟨.face 48,[⟨261,5083,6,true,true,60601⟩]⟩,
   ⟨.face 58,[⟨262,5089,4,false,false,121394⟩]⟩]

theorem match61 : passed cols frame58 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 259 4) :=
  (batch columns_checked frame58_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover36, ``cover37, ``cover38, ``cover39, ``cover41, ``cover43, ``cover44, ``cover46, ``cover47, ``cover48, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover58, ``cover59, ``cover60, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame59 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62182,![0,1,2,4,5,3]⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62191,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60608,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60607,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 63,[⟨263,5096,5,true,true,192⟩]⟩]

theorem match62 : passed cols frame59 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 263 1) :=
  (batch columns_checked frame59_checked match62).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60603,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60610,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨62183,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60604,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 38,[⟨264,5099,6,true,true,60609⟩]⟩]

theorem match63 : passed cols frame60 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 264 1) :=
  (batch columns_checked frame60_checked match63).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60638,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62198,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60637,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 14,[⟨270,5119,6,true,true,60637⟩]⟩,
   ⟨.face 63,[⟨271,5124,5,false,false,192⟩]⟩]

theorem match65 : passed cols frame61 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 270 2) :=
  (batch columns_checked frame61_checked match65).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62194,![0,1,2,4,5,3]⟩,⟨62199,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62204,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60642,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60641,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 32,[⟨272,5127,6,false,false,60642⟩]⟩,
   ⟨.face 34,[⟨273,5130,6,false,false,60642⟩]⟩,
   ⟨.face 38,[⟨274,5131,3,false,true,616⟩,⟨275,5132,6,false,false,60642⟩]⟩,
   ⟨.face 40,[⟨276,5135,6,false,false,60642⟩]⟩,
   ⟨.face 63,[⟨277,5140,3,true,true,334⟩]⟩]

theorem match66 : passed cols frame62 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 272 6) :=
  (batch columns_checked frame62_checked match66).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60643,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60648,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60644,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 38,[⟨278,5143,6,false,false,60648⟩]⟩,
   ⟨.face 41,[⟨279,5146,2,true,false,633⟩,⟨280,5147,6,true,true,60647⟩]⟩,
   ⟨.face 42,[⟨281,5148,6,true,true,60647⟩]⟩]

theorem match67 : passed cols frame63 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 278 4) :=
  (batch columns_checked frame63_checked match67).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,2,4,5,3]⟩,⟨62212,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩,⟨60674,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,3,4,5,2]⟩,⟨62195,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60673,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 63,[⟨282,5155,2,true,true,357⟩]⟩]

theorem match68 : passed cols frame64 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 282 1) :=
  (batch columns_checked frame64_checked match68).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60676,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨62175,![0,1,3,4,5,2]⟩,⟨62196,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62208,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62215,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62217,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 52,[⟨283,5162,6,false,false,60676⟩]⟩]

theorem match69 : passed cols frame65 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 283 1) :=
  (batch columns_checked frame65_checked match69).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60585,![0,1,3,4,5,2]⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨62208,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60696,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60586,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,4,5,3]⟩,⟨62224,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60695,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 40,[⟨284,5165,6,true,true,60695⟩]⟩]

theorem match70 : passed cols frame66 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 284 1) :=
  (batch columns_checked frame66_checked match70).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,3,4,5,2]⟩,⟨62190,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62228,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60705,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60710,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60706,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60709,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 10,[⟨285,5170,6,true,true,60709⟩]⟩,
   ⟨.face 38,[⟨286,5175,6,true,true,60709⟩]⟩,
   ⟨.face 40,[⟨287,5178,6,true,true,60709⟩]⟩,
   ⟨.face 45,[⟨288,5183,6,true,true,60709⟩]⟩,
   ⟨.face 56,[⟨289,5187,4,false,false,150834⟩]⟩]

theorem match71 : passed cols frame67 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 285 5) :=
  (batch columns_checked frame67_checked match71).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62191,![0,1,3,4,5,2]⟩,⟨62203,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨62227,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 63,[⟨290,5192,5,false,false,192⟩]⟩]

theorem match72 : passed cols frame68 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 290 1) :=
  (batch columns_checked frame68_checked match72).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨60603,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62215,![0,1,3,4,5,2]⟩,⟨62224,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60716,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60604,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60715,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 57,[⟨291,5197,4,true,true,251⟩]⟩]

theorem match73 : passed cols frame69 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 291 1) :=
  (batch columns_checked frame69_checked match73).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨62225,![0,1,3,4,5,2]⟩,⟨62229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 48,[⟨292,5200,6,true,true,60717⟩]⟩,
   ⟨.face 63,[⟨293,5205,3,false,false,334⟩]⟩]

theorem match74 : passed cols frame70 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 292 2) :=
  (batch columns_checked frame70_checked match74).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 4,[⟨297,5216,6,true,true,60721⟩]⟩,
   ⟨.face 5,[⟨298,5217,6,true,true,60721⟩]⟩,
   ⟨.face 18,[⟨299,5220,1,false,false,98⟩]⟩,
   ⟨.face 19,[⟨300,5223,1,false,false,104⟩]⟩,
   ⟨.face 22,[⟨301,5226,1,false,false,122⟩]⟩,
   ⟨.face 23,[⟨302,5229,1,false,false,128⟩]⟩,
   ⟨.face 32,[⟨303,5232,6,true,true,60721⟩]⟩,
   ⟨.face 33,[⟨304,5235,6,true,true,60721⟩]⟩,
   ⟨.face 36,[⟨305,5238,6,true,true,60721⟩]⟩,
   ⟨.face 37,[⟨306,5241,6,true,true,60721⟩]⟩,
   ⟨.face 40,[⟨307,5246,6,true,true,60721⟩]⟩,
   ⟨.face 51,[⟨308,5251,1,false,false,296⟩]⟩]

theorem match76 : passed cols frame71 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 297 12) :=
  (batch columns_checked frame71_checked match76).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,2,3,4,5]⟩,⟨62235,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 0,[⟨309,5252,6,false,false,60724⟩]⟩,
   ⟨.face 17,[⟨310,5255,6,false,false,60724⟩]⟩,
   ⟨.face 40,[⟨311,5258,5,true,true,54⟩]⟩]

theorem match77 : passed cols frame72 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 309 3) :=
  (batch columns_checked frame72_checked match77).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,5,4]⟩,⟨60727,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60728,![0,1,2,3,5,4]⟩,⟨62240,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 33,[⟨312,5259,6,true,true,60733⟩]⟩]

theorem match78 : passed cols frame73 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 312 1) :=
  (batch columns_checked frame73_checked match78).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62242,![0,1,2,3,4,5]⟩,⟨60736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62126,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 3,[⟨313,5260,4,false,false,23⟩,⟨314,5261,6,true,true,60735⟩]⟩,
   ⟨.face 4,[⟨315,5264,6,true,true,60735⟩]⟩,
   ⟨.face 5,[⟨316,5267,6,true,true,60735⟩]⟩,
   ⟨.face 6,[⟨317,5268,4,false,false,41⟩,⟨318,5269,6,true,true,60735⟩]⟩,
   ⟨.face 7,[⟨319,5270,4,false,false,47⟩,⟨320,5271,4,true,false,431⟩,⟨321,5272,6,true,true,60735⟩]⟩,
   ⟨.face 34,[⟨322,5275,6,true,true,60735⟩]⟩,
   ⟨.face 35,[⟨323,5278,6,true,true,60735⟩]⟩,
   ⟨.face 38,[⟨324,5281,6,true,true,60735⟩]⟩,
   ⟨.face 39,[⟨325,5284,6,true,true,60735⟩]⟩,
   ⟨.face 42,[⟨326,5289,6,true,true,60735⟩]⟩,
   ⟨.face 43,[⟨327,5294,6,true,true,60735⟩]⟩,
   ⟨.face 50,[⟨328,5297,4,false,false,209⟩]⟩]

theorem match79 : passed cols frame74 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 313 16) :=
  (batch columns_checked frame74_checked match79).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60737,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60744,![0,1,2,3,4,5]⟩,⟨60746,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60738,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60743,![0,1,2,3,4,5]⟩,⟨60745,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 17,[⟨329,5298,6,false,false,60746⟩]⟩,
   ⟨.face 20,[⟨330,5299,6,false,false,60746⟩]⟩,
   ⟨.face 21,[⟨331,5300,6,false,false,60746⟩]⟩]

theorem match80 : passed cols frame75 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 329 3) :=
  (batch columns_checked frame75_checked match80).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62131,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60756,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60755,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 0,[⟨332,5305,5,false,false,6⟩]⟩,
   ⟨.face 2,[⟨333,5308,5,false,false,18⟩]⟩,
   ⟨.face 16,[⟨334,5311,6,true,true,60755⟩]⟩,
   ⟨.face 17,[⟨335,5316,5,false,false,108⟩,⟨336,5317,6,true,true,60755⟩]⟩,
   ⟨.face 19,[⟨337,5318,5,false,false,120⟩,⟨338,5319,6,true,true,60755⟩]⟩,
   ⟨.face 34,[⟨339,5322,5,false,false,18⟩]⟩,
   ⟨.face 42,[⟨340,5327,5,false,false,66⟩]⟩,
   ⟨.face 49,[⟨341,5330,6,true,true,60755⟩]⟩,
   ⟨.face 54,[⟨342,5333,5,false,false,138⟩]⟩,
   ⟨.face 56,[⟨343,5338,5,false,false,150⟩]⟩,
   ⟨.face 57,[⟨344,5343,5,false,false,156⟩]⟩]

theorem match81 : passed cols frame76 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 332 13) :=
  (batch columns_checked frame76_checked match81).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62132,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60751,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60758,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62245,![0,1,2,3,5,4]⟩,⟨60752,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60757,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 35,[⟨345,5344,4,true,true,215⟩]⟩,
   ⟨.face 38,[⟨346,5347,6,false,false,60758⟩]⟩,
   ⟨.face 54,[⟨347,5350,6,false,false,60758⟩]⟩,
   ⟨.face 55,[⟨348,5353,6,false,false,60758⟩]⟩]

theorem match82 : passed cols frame77 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 345 4) :=
  (batch columns_checked frame77_checked match82).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,2,4,5,3]⟩,⟨60744,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60766,![0,1,2,4,5,3]⟩,⟨60772,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60778,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60743,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60765,![0,1,2,4,5,3]⟩,⟨60771,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 34,[⟨349,5356,6,true,true,60777⟩]⟩,
   ⟨.face 35,[⟨350,5359,6,true,true,60777⟩]⟩,
   ⟨.face 49,[⟨351,5360,1,false,false,296⟩,⟨352,5361,6,true,true,60777⟩]⟩,
   ⟨.face 55,[⟨353,5364,6,true,true,60777⟩]⟩]

theorem match83 : passed cols frame78 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 349 5) :=
  (batch columns_checked frame78_checked match83).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,4,5]⟩,⟨60782,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62230,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60781,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 12,[⟨355,5368,6,true,true,60781⟩]⟩,
   ⟨.face 13,[⟨356,5369,6,true,true,60781⟩]⟩,
   ⟨.face 26,[⟨357,5372,1,false,false,146⟩]⟩,
   ⟨.face 27,[⟨358,5375,1,false,false,152⟩]⟩,
   ⟨.face 40,[⟨359,5378,6,true,true,60781⟩]⟩,
   ⟨.face 41,[⟨360,5381,6,true,true,60781⟩]⟩,
   ⟨.face 59,[⟨361,5386,1,false,false,344⟩]⟩]

theorem match85 : passed cols frame79 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 355 7) :=
  (batch columns_checked frame79_checked match85).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62137,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60786,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60785,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 36,[⟨362,5391,6,false,false,60786⟩]⟩,
   ⟨.face 37,[⟨363,5396,6,false,false,60786⟩]⟩,
   ⟨.face 41,[⟨364,5401,6,false,false,60786⟩]⟩,
   ⟨.face 42,[⟨365,5406,6,false,false,60786⟩]⟩,
   ⟨.face 51,[⟨366,5412,1,true,true,167524⟩]⟩,
   ⟨.face 58,[⟨367,5418,1,true,true,167608⟩]⟩]

theorem match86 : passed cols frame80 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 362 6) :=
  (batch columns_checked frame80_checked match86).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60794,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62247,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62254,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60793,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 32,[⟨368,5419,3,false,false,196⟩,⟨369,5420,3,true,false,580⟩,⟨370,5421,6,true,true,60793⟩]⟩,
   ⟨.face 33,[⟨371,5422,3,false,false,202⟩]⟩,
   ⟨.face 36,[⟨372,5425,3,false,false,220⟩]⟩,
   ⟨.face 37,[⟨373,5428,3,false,false,226⟩]⟩,
   ⟨.face 39,[⟨374,5431,3,false,false,238⟩]⟩]

theorem match87 : passed cols frame81 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 368 7) :=
  (batch columns_checked frame81_checked match87).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60727,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62249,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60804,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60728,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60803,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 41,[⟨375,5432,1,true,true,248⟩,⟨376,5433,6,false,false,60804⟩]⟩,
   ⟨.face 59,[⟨377,5436,6,false,false,60804⟩]⟩]

theorem match88 : passed cols frame82 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 375 3) :=
  (batch columns_checked frame82_checked match88).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62141,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,2,4,5,3]⟩,⟨62257,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60806,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62250,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60805,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 40,[⟨378,5441,6,false,false,60806⟩]⟩]

theorem match89 : passed cols frame83 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 378 1) :=
  (batch columns_checked frame83_checked match89).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨60808,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62142,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62241,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60807,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 11,[⟨379,5442,4,false,false,71⟩]⟩,
   ⟨.face 14,[⟨380,5443,6,true,true,60807⟩]⟩,
   ⟨.face 15,[⟨381,5444,6,true,true,60807⟩]⟩,
   ⟨.face 42,[⟨382,5447,6,true,true,60807⟩]⟩,
   ⟨.face 58,[⟨383,5450,4,false,false,257⟩]⟩,
   ⟨.face 59,[⟨384,5453,4,false,false,263⟩]⟩]

theorem match90 : passed cols frame84 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 379 6) :=
  (batch columns_checked frame84_checked match90).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60810,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨60809,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 0,[⟨385,5454,6,false,false,60810⟩]⟩,
   ⟨.face 36,[⟨386,5457,3,true,true,220⟩]⟩]

theorem match91 : passed cols frame85 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 385 2) :=
  (batch columns_checked frame85_checked match91).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62143,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 38,[⟨387,5462,6,false,false,60812⟩]⟩,
   ⟨.face 39,[⟨388,5467,6,false,false,60812⟩]⟩,
   ⟨.face 51,[⟨389,5471,4,true,true,173956⟩]⟩]

theorem match92 : passed cols frame86 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 387 3) :=
  (batch columns_checked frame86_checked match92).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover62, ``cover63, ``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumPacked1702_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1702

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame87 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60737,![0,1,3,4,5,2]⟩,⟨62248,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60814,![0,1,2,3,4,5]⟩,⟨60816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60738,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60813,![0,1,2,3,4,5]⟩,⟨60815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 25,[⟨390,5472,6,true,true,60815⟩]⟩,
   ⟨.face 28,[⟨391,5473,6,true,true,60815⟩]⟩,
   ⟨.face 29,[⟨392,5474,6,true,true,60815⟩]⟩]

theorem match93 : passed cols frame87 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 390 3) :=
  (batch columns_checked frame87_checked match93).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60828,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62148,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62246,![0,1,3,4,5,2]⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60827,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 11,[⟨393,5477,5,true,true,72⟩]⟩,
   ⟨.face 27,[⟨394,5478,5,true,true,168⟩,⟨395,5479,6,false,false,60828⟩]⟩,
   ⟨.face 56,[⟨396,5482,6,false,false,60828⟩]⟩]

theorem match94 : passed cols frame88 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 393 4) :=
  (batch columns_checked frame88_checked match94).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60751,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60830,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60752,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60829,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 40,[⟨397,5485,6,true,true,60829⟩]⟩,
   ⟨.face 41,[⟨398,5488,6,true,true,60829⟩]⟩,
   ⟨.face 43,[⟨399,5489,4,false,false,263⟩,⟨400,5490,4,true,false,647⟩,⟨401,5491,6,true,true,60829⟩]⟩,
   ⟨.face 57,[⟨402,5494,4,false,false,251⟩]⟩]

theorem match95 : passed cols frame89 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 397 6) :=
  (batch columns_checked frame89_checked match95).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62260,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60832,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62150,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60831,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 18,[⟨403,5497,3,true,true,112⟩]⟩,
   ⟨.face 48,[⟨404,5500,6,false,false,60832⟩]⟩,
   ⟨.face 49,[⟨405,5503,3,true,true,298⟩]⟩,
   ⟨.face 51,[⟨406,5504,3,true,true,310⟩,⟨407,5505,6,false,false,60832⟩]⟩,
   ⟨.face 54,[⟨408,5508,3,true,true,328⟩]⟩,
   ⟨.face 55,[⟨409,5511,3,true,true,334⟩]⟩]

theorem match96 : passed cols frame90 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 403 7) :=
  (batch columns_checked frame90_checked match96).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62279,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,2,3,5,4]⟩,⟨60872,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 32,[⟨415,5526,6,false,false,60876⟩]⟩]

theorem match98 : passed cols frame91 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 415 1) :=
  (batch columns_checked frame91_checked match98).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60877,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60884,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62238,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,4,5,3]⟩,⟨62282,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨60878,![0,1,2,3,5,4]⟩,⟨62290,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60883,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 50,[⟨416,5531,1,false,false,290⟩]⟩]

theorem match99 : passed cols frame92 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 416 1) :=
  (batch columns_checked frame92_checked match99).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62170,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60912,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62296,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62298,![0,1,2,3,4,5]⟩,⟨60911,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 50,[⟨417,5534,6,true,true,60911⟩]⟩,
   ⟨.face 63,[⟨418,5541,2,false,false,357⟩]⟩]

theorem match100 : passed cols frame93 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 417 2) :=
  (batch columns_checked frame93_checked match100).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62286,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60970,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62244,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62300,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60969,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 63,[⟨419,5546,5,false,false,192⟩]⟩]

theorem match101 : passed cols frame94 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 419 1) :=
  (batch columns_checked frame94_checked match101).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62188,![0,2,3,4,5,1]⟩,⟨62245,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨62301,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60965,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60972,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60966,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60971,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 48,[⟨420,5551,4,true,true,197⟩]⟩]

theorem match102 : passed cols frame95 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 420 1) :=
  (batch columns_checked frame95_checked match102).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60598,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,3,4,5,2]⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60974,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60980,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60597,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨60872,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62303,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨60973,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60979,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 48,[⟨421,5553,1,true,true,217504⟩]⟩]

theorem match103 : passed cols frame96 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 421 1) :=
  (batch columns_checked frame96_checked match103).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,4,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61038,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62202,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62322,![0,1,2,4,5,3]⟩,⟨62325,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61037,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 51,[⟨422,5558,6,false,false,61038⟩]⟩]

theorem match104 : passed cols frame97 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 422 1) :=
  (batch columns_checked frame97_checked match104).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61045,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61050,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61046,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 40,[⟨423,5559,2,true,true,243⟩,⟨424,5560,6,false,false,61050⟩]⟩,
   ⟨.face 56,[⟨425,5563,2,true,true,339⟩]⟩,
   ⟨.face 63,[⟨426,5567,4,true,true,237436⟩]⟩]

theorem match105 : passed cols frame98 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 423 4) :=
  (batch columns_checked frame98_checked match105).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60878,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61056,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨60877,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62315,![0,1,3,4,5,2]⟩,⟨62324,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61055,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 40,[⟨427,5570,6,true,true,61055⟩]⟩,
   ⟨.face 63,[⟨428,5575,1,false,false,368⟩]⟩]

theorem match106 : passed cols frame99 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 427 2) :=
  (batch columns_checked frame99_checked match106).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62212,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62296,![0,2,3,4,5,1]⟩,⟨62311,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61082,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62335,![0,1,2,3,4,5]⟩,⟨61081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 63,[⟨429,5580,2,false,false,357⟩]⟩]

theorem match107 : passed cols frame100 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 429 1) :=
  (batch columns_checked frame100_checked match107).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62227,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62304,![0,2,3,4,5,1]⟩,⟨62327,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62261,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62336,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 63,[⟨430,5583,5,false,false,192⟩]⟩]

theorem match108 : passed cols frame101 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 430 1) :=
  (batch columns_checked frame101_checked match108).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62228,![0,2,3,4,5,1]⟩,⟨62262,![0,2,3,4,5,1]⟩,⟨60966,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62333,![0,2,3,4,5,1]⟩,⟨62337,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61122,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60965,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61121,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 42,[⟨431,5586,6,false,false,61122⟩]⟩,
   ⟨.face 63,[⟨432,5589,4,true,true,287⟩]⟩]

theorem match109 : passed cols frame102 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 431 2) :=
  (batch columns_checked frame102_checked match109).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62229,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62263,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62334,![0,2,3,4,5,1]⟩,⟨62338,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 50,[⟨433,5592,6,true,true,61123⟩]⟩,
   ⟨.face 63,[⟨434,5595,3,false,false,334⟩]⟩]

theorem match110 : passed cols frame103 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 433 2) :=
  (batch columns_checked frame103_checked match110).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60706,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨60974,![0,2,3,4,5,1]⟩,⟨61046,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62339,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61126,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60705,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60973,![0,2,3,4,5,1]⟩,⟨61045,![0,2,3,4,5,1]⟩,⟨62335,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61125,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 56,[⟨435,5597,1,false,false,260446⟩]⟩,
   ⟨.face 63,[⟨436,5600,2,true,true,357⟩]⟩]

theorem match111 : passed cols frame104 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 435 2) :=
  (batch columns_checked frame104_checked match111).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62341,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 2,[⟨437,5601,0,true,true,13⟩]⟩,
   ⟨.face 8,[⟨438,5602,0,true,true,49⟩]⟩,
   ⟨.face 10,[⟨439,5603,0,true,true,61⟩]⟩,
   ⟨.face 32,[⟨440,5604,0,true,true,193⟩]⟩,
   ⟨.face 34,[⟨441,5605,0,true,true,205⟩]⟩,
   ⟨.face 40,[⟨442,5606,0,true,true,241⟩]⟩,
   ⟨.face 42,[⟨443,5607,0,false,true,637⟩,⟨444,5608,0,true,true,253⟩]⟩,
   ⟨.face 53,[⟨445,5613,0,true,true,313⟩]⟩]

theorem match112 : passed cols frame105 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 437 9) :=
  (batch columns_checked frame105_checked match112).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62342,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62343,![0,1,2,3,4,5]⟩,⟨62344,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61131,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 19,[⟨446,5616,6,true,true,61131⟩]⟩,
   ⟨.face 57,[⟨447,5621,5,false,false,156⟩]⟩]

theorem match113 : passed cols frame106 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 446 2) :=
  (batch columns_checked frame106_checked match113).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61142,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62351,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62352,![0,1,2,3,4,5]⟩,⟨61141,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 4,[⟨448,5622,6,false,false,61142⟩]⟩,
   ⟨.face 5,[⟨449,5623,6,false,false,61142⟩]⟩,
   ⟨.face 44,[⟨450,5628,6,false,false,61142⟩]⟩]

theorem match114 : passed cols frame107 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 448 3) :=
  (batch columns_checked frame107_checked match114).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,3,5,4]⟩,⟨62356,![0,1,2,3,5,4]⟩,⟨62358,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62359,![0,1,2,3,4,5]⟩,⟨61150,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 56,[⟨451,5633,6,true,true,61149⟩]⟩]

theorem match115 : passed cols frame108 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 451 1) :=
  (batch columns_checked frame108_checked match115).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![1,2,3,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62360,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62361,![0,1,2,3,4,5]⟩,⟨62362,![0,1,2,3,4,5]⟩,⟨62363,![0,1,2,3,4,5]⟩,⟨61153,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 57,[⟨452,5640,6,false,false,61154⟩]⟩]

theorem match116 : passed cols frame109 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 452 1) :=
  (batch columns_checked frame109_checked match116).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62362,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62367,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61162,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62344,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61161,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 0,[⟨453,5643,5,true,true,6⟩]⟩,
   ⟨.face 16,[⟨454,5644,5,true,true,102⟩,⟨455,5645,6,false,false,61162⟩]⟩,
   ⟨.face 18,[⟨456,5650,5,true,true,114⟩,⟨457,5651,6,false,false,61162⟩]⟩,
   ⟨.face 19,[⟨458,5655,6,false,false,61162⟩]⟩,
   ⟨.face 50,[⟨459,5658,6,false,false,61162⟩]⟩,
   ⟨.face 51,[⟨460,5661,6,false,false,61162⟩]⟩,
   ⟨.face 57,[⟨461,5664,5,true,true,156⟩]⟩]

theorem match117 : passed cols frame110 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 453 9) :=
  (batch columns_checked frame110_checked match117).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,4,5,3]⟩,⟨62359,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61182,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61188,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,1,2,4,5,3]⟩,⟨62374,![0,1,2,4,5,3]⟩,⟨61181,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61187,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 18,[⟨467,5680,6,false,false,61188⟩]⟩,
   ⟨.face 50,[⟨468,5683,6,false,false,61188⟩]⟩,
   ⟨.face 51,[⟨469,5686,6,false,false,61188⟩]⟩,
   ⟨.face 52,[⟨470,5689,6,false,false,61188⟩]⟩,
   ⟨.face 53,[⟨471,5692,0,true,true,313⟩]⟩,
   ⟨.face 54,[⟨472,5697,6,false,false,61188⟩]⟩]

theorem match119 : passed cols frame111 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 467 6) :=
  (batch columns_checked frame111_checked match119).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,3,4,5]⟩,⟨61190,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61189,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 5,[⟨473,5698,3,false,false,34⟩]⟩,
   ⟨.face 49,[⟨474,5701,6,true,true,61189⟩]⟩]

theorem match120 : passed cols frame112 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 473 2) :=
  (batch columns_checked frame112_checked match120).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62383,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61206,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62381,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61205,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 0,[⟨475,5704,6,false,false,61206⟩]⟩,
   ⟨.face 2,[⟨476,5707,6,false,false,61206⟩]⟩,
   ⟨.face 32,[⟨477,5708,3,false,true,580⟩,⟨478,5709,3,true,true,196⟩,⟨479,5710,6,false,false,61206⟩]⟩,
   ⟨.face 34,[⟨480,5711,3,false,true,592⟩,⟨481,5712,3,true,true,208⟩,⟨482,5713,6,false,false,61206⟩]⟩,
   ⟨.face 35,[⟨483,5714,3,false,true,598⟩,⟨484,5715,3,true,true,214⟩,⟨485,5716,6,false,false,61206⟩]⟩,
   ⟨.face 37,[⟨486,5718,2,true,false,280707⟩]⟩,
   ⟨.face 39,[⟨487,5721,3,true,true,238⟩]⟩,
   ⟨.face 50,[⟨488,5724,6,false,false,61206⟩]⟩,
   ⟨.face 51,[⟨489,5730,3,true,true,310⟩,⟨490,5731,4,false,true,280749⟩,⟨491,5732,6,false,false,61206⟩]⟩]

theorem match121 : passed cols frame113 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 475 17) :=
  (batch columns_checked frame113_checked match121).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61218,![0,1,2,3,4,5]⟩]
        else ![⟨62141,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62379,![0,1,2,4,5,3]⟩,⟨62383,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61217,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 18,[⟨492,5739,6,true,true,61217⟩]⟩,
   ⟨.face 50,[⟨493,5744,6,true,true,61217⟩]⟩,
   ⟨.face 57,[⟨494,5748,0,false,false,284470⟩]⟩]

theorem match122 : passed cols frame114 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 492 3) :=
  (batch columns_checked frame114_checked match122).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62399,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61244,![0,1,2,3,4,5]⟩]
        else ![⟨62144,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61243,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 0,[⟨519,5789,6,true,true,61243⟩]⟩]

theorem match124 : passed cols frame115 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 519 1) :=
  (batch columns_checked frame115_checked match124).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62389,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,2,3,5,4]⟩,⟨62404,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61254,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61253,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 33,[⟨520,5792,6,true,true,61253⟩]⟩]

theorem match125 : passed cols frame116 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 520 1) :=
  (batch columns_checked frame116_checked match125).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,3,4,5,2]⟩,⟨62382,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61262,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62402,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61261,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 24,[⟨521,5793,6,true,true,61261⟩]⟩]

theorem match126 : passed cols frame117 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 521 1) :=
  (batch columns_checked frame117_checked match126).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover93, ``cover94, ``cover95, ``cover96, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover119, ``cover120, ``cover121, ``cover122, ``cover124, ``cover125, ``cover126] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame118 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61157,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62390,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61264,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61158,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,2,4,5,3]⟩,⟨62406,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61263,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 40,[⟨522,5794,4,false,true,629⟩,⟨523,5795,4,true,true,245⟩,⟨524,5796,6,false,false,61264⟩]⟩]

theorem match127 : passed cols frame118 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 522 3) :=
  (batch columns_checked frame118_checked match127).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61266,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62391,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62404,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61265,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 40,[⟨525,5799,3,false,false,196⟩]⟩,
   ⟨.face 48,[⟨526,5800,3,false,false,292⟩,⟨527,5801,6,true,true,61265⟩]⟩,
   ⟨.face 52,[⟨528,5804,3,false,false,316⟩]⟩,
   ⟨.face 60,[⟨529,5807,3,false,false,316⟩]⟩]

theorem match128 : passed cols frame119 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 525 5) :=
  (batch columns_checked frame119_checked match128).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61181,![0,1,3,4,5,2]⟩,⟨62387,![0,1,3,4,5,2]⟩,⟨62399,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61286,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61182,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62411,![0,1,3,4,5,2]⟩,⟨62412,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61285,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 59,[⟨530,5810,6,false,false,61286⟩]⟩,
   ⟨.face 60,[⟨531,5813,6,false,false,61286⟩]⟩]

theorem match129 : passed cols frame120 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 530 2) :=
  (batch columns_checked frame120_checked match129).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62413,![0,1,2,3,4,5]⟩,⟨62414,![0,1,2,3,4,5]⟩,⟨61288,![0,1,2,3,4,5]⟩]
        else ![⟨62154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61287,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 3,[⟨532,5814,6,false,false,61288⟩]⟩,
   ⟨.face 9,[⟨533,5815,6,false,false,61288⟩]⟩,
   ⟨.face 11,[⟨534,5816,6,false,false,61288⟩]⟩,
   ⟨.face 63,[⟨535,5821,2,true,true,357⟩]⟩]

theorem match130 : passed cols frame121 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 532 4) :=
  (batch columns_checked frame121_checked match130).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62342,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,1,2,3,4,5]⟩,⟨62418,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61298,![0,1,2,3,4,5]⟩]
        else ![⟨62157,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61297,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 7,[⟨536,5822,5,false,true,432⟩,⟨537,5823,6,false,false,61298⟩]⟩,
   ⟨.face 63,[⟨538,5828,5,true,true,192⟩]⟩]

theorem match131 : passed cols frame122 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 536 3) :=
  (batch columns_checked frame122_checked match131).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,3,4,6,10],
   fun i b => (if b then ![⟨62159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61302,![0,1,2,3,4,5]⟩,⟨61304,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62344,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62418,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61301,![0,1,2,3,4,5]⟩,⟨61303,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 19,[⟨539,5832,2,false,false,307422⟩]⟩]

theorem match132 : passed cols frame123 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 539 1) :=
  (batch columns_checked frame123_checked match132).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨62160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62414,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,1,2,3,5,4]⟩,⟨61301,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61306,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61302,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61305,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 32,[⟨540,5835,2,false,false,195⟩]⟩,
   ⟨.face 34,[⟨541,5838,2,false,false,207⟩]⟩,
   ⟨.face 35,[⟨542,5839,2,false,false,213⟩]⟩]

theorem match133 : passed cols frame124 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 540 3) :=
  (batch columns_checked frame124_checked match133).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62347,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61311,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61316,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62415,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,2,3,5,4]⟩,⟨61312,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61315,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 32,[⟨543,5842,6,false,false,61316⟩]⟩,
   ⟨.face 34,[⟨544,5845,6,false,false,61316⟩]⟩,
   ⟨.face 38,[⟨545,5846,0,true,true,229⟩]⟩]

theorem match134 : passed cols frame125 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 543 3) :=
  (batch columns_checked frame125_checked match134).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62428,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62430,![0,1,2,3,4,5]⟩,⟨61330,![0,1,2,3,4,5]⟩]
        else ![⟨62167,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61329,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 63,[⟨551,5866,2,true,true,357⟩]⟩]

theorem match136 : passed cols frame126 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 551 1) :=
  (batch columns_checked frame126_checked match136).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,3,5,6,11],
   fun i b => (if b then ![⟨62168,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62429,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61332,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62352,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62414,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62430,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61331,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 41,[⟨552,5873,6,true,true,61331⟩]⟩,
   ⟨.face 53,[⟨553,5877,2,false,false,315354⟩]⟩]

theorem match137 : passed cols frame127 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 552 2) :=
  (batch columns_checked frame127_checked match137).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,3,6,7,10],
   fun i b => (if b then ![⟨62179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61362,![0,1,2,3,4,5]⟩,⟨61364,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62362,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61361,![0,1,2,3,4,5]⟩,⟨61363,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 19,[⟨554,5881,2,false,false,323166⟩]⟩]

theorem match138 : passed cols frame128 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 554 1) :=
  (batch columns_checked frame128_checked match138).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,3,6,7,11],
   fun i b => (if b then ![⟨62180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,3,5,4]⟩,⟨61361,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61366,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62363,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61362,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61365,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 32,[⟨555,5886,6,false,false,61366⟩]⟩,
   ⟨.face 33,[⟨556,5888,2,false,false,324166⟩]⟩,
   ⟨.face 49,[⟨557,5892,4,true,true,324304⟩]⟩]

theorem match139 : passed cols frame129 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 555 3) :=
  (batch columns_checked frame129_checked match139).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62365,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62436,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62440,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61372,![0,1,2,3,4,5]⟩]
        else ![⟨62182,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62418,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61371,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 63,[⟨558,5897,5,true,true,192⟩]⟩]

theorem match140 : passed cols frame130 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 558 1) :=
  (batch columns_checked frame130_checked match140).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨62183,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61367,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61374,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62366,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61368,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61373,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 52,[⟨559,5900,6,true,true,61373⟩]⟩,
   ⟨.face 55,[⟨560,5903,6,true,true,61373⟩]⟩]

theorem match141 : passed cols frame131 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 559 2) :=
  (batch columns_checked frame131_checked match141).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨62198,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61434,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62380,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61433,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 15,[⟨567,5924,6,true,true,61433⟩]⟩,
   ⟨.face 63,[⟨568,5927,5,false,false,192⟩]⟩]

theorem match143 : passed cols frame132 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 567 2) :=
  (batch columns_checked frame132_checked match143).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62381,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62443,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62450,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61438,![0,1,2,3,4,5]⟩]
        else ![⟨62199,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61437,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 33,[⟨569,5931,6,false,false,61438⟩]⟩,
   ⟨.face 39,[⟨570,5932,3,false,true,622⟩,⟨571,5933,6,false,false,61438⟩]⟩,
   ⟨.face 63,[⟨572,5936,3,true,true,334⟩]⟩]

theorem match144 : passed cols frame133 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 569 4) :=
  (batch columns_checked frame133_checked match144).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨62201,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61439,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61444,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62420,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61440,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61443,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 42,[⟨573,5939,6,true,true,61443⟩]⟩,
   ⟨.face 43,[⟨574,5940,6,true,true,61443⟩]⟩,
   ⟨.face 59,[⟨575,5942,4,false,false,344290⟩]⟩]

theorem match145 : passed cols frame134 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 573 3) :=
  (batch columns_checked frame134_checked match145).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62385,![0,2,3,4,5,1]⟩,⟨62421,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61447,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61452,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61448,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61451,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 42,[⟨576,5945,6,false,false,61452⟩]⟩,
   ⟨.face 46,[⟨577,5946,6,false,false,61452⟩]⟩]

theorem match146 : passed cols frame135 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 576 2) :=
  (batch columns_checked frame135_checked match146).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61466,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62451,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62456,![0,1,2,3,4,5]⟩,⟨61465,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 8,[⟨578,5947,4,true,true,53⟩,⟨579,5948,6,false,false,61466⟩]⟩,
   ⟨.face 9,[⟨580,5949,4,true,true,59⟩]⟩,
   ⟨.face 12,[⟨581,5950,4,true,true,77⟩]⟩,
   ⟨.face 40,[⟨582,5953,6,false,false,61466⟩]⟩]

theorem match147 : passed cols frame136 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 578 5) :=
  (batch columns_checked frame136_checked match147).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62453,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,2,3,4,5]⟩,⟨61472,![0,1,2,3,4,5]⟩]
        else ![⟨62207,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,2,3,4,5,1]⟩,⟨62444,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61471,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 63,[⟨583,5958,2,true,true,357⟩]⟩]

theorem match148 : passed cols frame137 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 583 1) :=
  (batch columns_checked frame137_checked match148).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,5,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62391,![0,2,3,4,5,1]⟩,⟨62430,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62455,![0,1,2,4,5,3]⟩,⟨62457,![0,1,2,4,5,3]⟩,⟨62458,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61476,![0,1,2,3,4,5]⟩]
        else ![⟨62209,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61475,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 63,[⟨584,5965,6,true,true,61475⟩]⟩]

theorem match149 : passed cols frame138 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 584 1) :=
  (batch columns_checked frame138_checked match149).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,6,7,9,11],
   fun i b => (if b then ![⟨62221,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61509,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62403,![0,2,3,4,5,1]⟩,⟨62439,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62462,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61510,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 41,[⟨585,5968,6,false,false,61514⟩]⟩,
   ⟨.face 43,[⟨586,5971,6,false,false,61514⟩]⟩,
   ⟨.face 57,[⟨587,5975,4,true,true,364096⟩]⟩]

theorem match150 : passed cols frame139 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 585 3) :=
  (batch columns_checked frame139_checked match150).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62405,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62461,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61518,![0,1,2,3,4,5]⟩]
        else ![⟨62223,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,2,3,4,5,1]⟩,⟨62449,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 63,[⟨588,5978,5,true,true,192⟩]⟩]

theorem match151 : passed cols frame140 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 588 1) :=
  (batch columns_checked frame140_checked match151).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62407,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62457,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62463,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61522,![0,1,2,3,4,5]⟩]
        else ![⟨62225,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 49,[⟨589,5982,6,false,false,61522⟩]⟩,
   ⟨.face 63,[⟨590,5985,3,true,true,334⟩]⟩]

theorem match152 : passed cols frame141 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 589 2) :=
  (batch columns_checked frame141_checked match152).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![2,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62466,![0,1,2,3,4,5]⟩,⟨61538,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61537,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 0,[⟨591,5986,6,true,true,61537⟩]⟩]

theorem match153 : passed cols frame142 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 591 1) :=
  (batch columns_checked frame142_checked match153).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62474,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61550,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,2,3,4,5]⟩,⟨62476,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 57,[⟨592,5991,5,false,false,156⟩]⟩]

theorem match154 : passed cols frame143 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 592 1) :=
  (batch columns_checked frame143_checked match154).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62350,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62489,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62490,![0,1,2,3,4,5]⟩,⟨61585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 6,[⟨593,5992,6,false,false,61586⟩]⟩,
   ⟨.face 7,[⟨594,5993,6,false,false,61586⟩]⟩,
   ⟨.face 38,[⟨595,5996,6,false,false,61586⟩]⟩,
   ⟨.face 39,[⟨596,5999,6,false,false,61586⟩]⟩]

theorem match155 : passed cols frame144 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 593 4) :=
  (batch columns_checked frame144_checked match155).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61587,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61594,![0,1,2,3,4,5]⟩,⟨61596,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61588,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61593,![0,1,2,3,4,5]⟩,⟨61595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 20,[⟨597,6000,1,false,false,122⟩,⟨598,6001,6,false,false,61596⟩,⟨599,6002,6,true,true,61595⟩]⟩,
   ⟨.face 21,[⟨600,6003,6,false,false,61596⟩,⟨601,6004,6,true,true,61595⟩]⟩]

theorem match156 : passed cols frame145 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 597 5) :=
  (batch columns_checked frame145_checked match156).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨62354,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62468,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61604,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,1,2,3,5,4]⟩,⟨62494,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62495,![0,1,2,3,4,5]⟩,⟨61603,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 22,[⟨602,6007,6,false,false,61604⟩]⟩,
   ⟨.face 50,[⟨603,6010,0,true,true,301⟩]⟩,
   ⟨.face 52,[⟨604,6017,6,false,false,61604⟩]⟩,
   ⟨.face 54,[⟨605,6022,6,false,false,61604⟩]⟩,
   ⟨.face 55,[⟨606,6027,6,false,false,61604⟩]⟩]

theorem match157 : passed cols frame146 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 602 5) :=
  (batch columns_checked frame146_checked match157).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62362,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62476,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62499,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 16,[⟨607,6030,5,false,false,102⟩]⟩,
   ⟨.face 18,[⟨608,6031,5,false,false,114⟩,⟨609,6032,6,true,true,61633⟩]⟩,
   ⟨.face 34,[⟨610,6035,5,false,false,18⟩]⟩,
   ⟨.face 48,[⟨611,6038,5,false,false,102⟩]⟩,
   ⟨.face 54,[⟨612,6041,5,false,false,138⟩]⟩]

theorem match158 : passed cols frame147 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 607 6) :=
  (batch columns_checked frame147_checked match158).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62481,![0,1,3,4,5,2]⟩,⟨61593,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61644,![0,1,2,4,5,3]⟩,⟨61650,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61594,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61643,![0,1,2,4,5,3]⟩,⟨61649,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 48,[⟨613,6042,1,true,false,674⟩,⟨614,6043,6,true,true,61655⟩]⟩]

theorem match159 : passed cols frame148 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 613 2) :=
  (batch columns_checked frame148_checked match159).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62372,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62486,![0,1,3,4,5,2]⟩,⟨62495,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61666,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61672,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62501,![0,1,2,4,5,3]⟩,⟨61665,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 48,[⟨615,6046,0,true,true,289⟩]⟩,
   ⟨.face 54,[⟨616,6049,0,false,true,709⟩,⟨617,6050,6,false,false,61672⟩]⟩]

theorem match160 : passed cols frame149 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 615 3) :=
  (batch columns_checked frame149_checked match160).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 32,[⟨618,6051,6,true,true,61717⟩]⟩,
   ⟨.face 33,[⟨619,6052,3,false,false,202⟩,⟨620,6053,6,true,true,61717⟩]⟩,
   ⟨.face 34,[⟨621,6054,6,true,true,61717⟩]⟩,
   ⟨.face 57,[⟨622,6057,3,false,false,298⟩]⟩]

theorem match161 : passed cols frame150 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 618 5) :=
  (batch columns_checked frame150_checked match161).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame151 : Frame :=
  ⟨![2,4,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62383,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![0,1,2,4,5,3]⟩,⟨62520,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61730,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62481,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62505,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62521,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61729,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 51,[⟨623,6062,6,true,true,61729⟩]⟩]

theorem match162 : passed cols frame151 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 623 1) :=
  (batch columns_checked frame151_checked match162).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![2,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62527,![0,1,2,3,4,5]⟩,⟨61752,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62388,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62489,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61751,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 8,[⟨624,6064,1,false,false,427694⟩]⟩,
   ⟨.face 10,[⟨625,6065,6,true,true,61751⟩]⟩,
   ⟨.face 12,[⟨626,6067,1,false,false,427702⟩]⟩,
   ⟨.face 13,[⟨627,6069,1,false,false,427706⟩]⟩,
   ⟨.face 14,[⟨628,6070,6,true,true,61751⟩]⟩,
   ⟨.face 15,[⟨629,6071,6,true,true,61751⟩]⟩,
   ⟨.face 24,[⟨630,6074,4,false,false,53⟩]⟩]

theorem match163 : passed cols frame152 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 624 7) :=
  (batch columns_checked frame152_checked match163).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61754,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62528,![0,1,2,3,4,5]⟩,⟨61753,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 0,[⟨631,6075,3,true,true,4⟩,⟨632,6076,6,false,false,61754⟩]⟩,
   ⟨.face 1,[⟨633,6077,3,true,true,10⟩]⟩,
   ⟨.face 4,[⟨634,6078,3,true,true,28⟩]⟩,
   ⟨.face 5,[⟨635,6079,3,true,true,34⟩]⟩,
   ⟨.face 16,[⟨636,6080,3,true,true,100⟩]⟩,
   ⟨.face 17,[⟨637,6081,3,true,true,106⟩]⟩,
   ⟨.face 20,[⟨638,6082,3,true,true,124⟩]⟩,
   ⟨.face 21,[⟨639,6083,3,true,true,130⟩]⟩,
   ⟨.face 23,[⟨640,6084,3,true,true,142⟩]⟩,
   ⟨.face 36,[⟨641,6087,3,true,true,220⟩]⟩]

theorem match164 : passed cols frame153 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 631 11) :=
  (batch columns_checked frame153_checked match164).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![2,5,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62389,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62528,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61756,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62490,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62527,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61755,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 39,[⟨642,6092,6,false,false,61756⟩]⟩]

theorem match165 : passed cols frame154 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 642 1) :=
  (batch columns_checked frame154_checked match165).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61588,![0,2,3,4,5,1]⟩,⟨62503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61758,![0,1,2,3,4,5]⟩,⟨61760,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61587,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61757,![0,1,2,3,4,5]⟩,⟨61759,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 24,[⟨643,6093,6,true,true,61759⟩]⟩,
   ⟨.face 28,[⟨644,6094,6,true,true,61759⟩]⟩,
   ⟨.face 29,[⟨645,6095,6,true,true,61759⟩]⟩]

theorem match166 : passed cols frame155 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 643 3) :=
  (batch columns_checked frame155_checked match166).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨62394,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62494,![0,2,3,4,5,1]⟩,⟨62508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62529,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,3,4,5]⟩,⟨61771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 30,[⟨646,6098,6,false,false,61772⟩]⟩,
   ⟨.face 58,[⟨647,6101,0,true,true,349⟩]⟩,
   ⟨.face 59,[⟨648,6104,0,true,true,349⟩]⟩]

theorem match167 : passed cols frame156 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 646 3) :=
  (batch columns_checked frame156_checked match167).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62402,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62499,![0,2,3,4,5,1]⟩,⟨62516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61794,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61793,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 10,[⟨649,6107,5,false,false,66⟩]⟩,
   ⟨.face 26,[⟨650,6108,5,false,false,162⟩]⟩]

theorem match168 : passed cols frame157 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 649 2) :=
  (batch columns_checked frame157_checked match168).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62404,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62535,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61798,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62528,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61797,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 18,[⟨651,6111,6,true,true,61797⟩]⟩,
   ⟨.face 34,[⟨652,6114,3,false,false,208⟩]⟩,
   ⟨.face 42,[⟨653,6117,3,false,false,208⟩]⟩,
   ⟨.face 48,[⟨654,6120,3,false,false,292⟩]⟩,
   ⟨.face 50,[⟨655,6121,3,false,false,304⟩,⟨656,6122,6,true,true,61797⟩]⟩,
   ⟨.face 54,[⟨657,6126,2,false,true,440153⟩,⟨658,6127,3,false,false,328⟩]⟩,
   ⟨.face 56,[⟨659,6130,3,false,false,292⟩]⟩,
   ⟨.face 57,[⟨660,6133,3,false,false,298⟩]⟩]

theorem match169 : passed cols frame158 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 651 10) :=
  (batch columns_checked frame158_checked match169).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61650,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61758,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61799,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61808,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61649,![0,2,3,4,5,1]⟩,⟨62521,![0,2,3,4,5,1]⟩,⟨61757,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61800,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61807,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 40,[⟨661,6136,6,false,false,61808⟩]⟩,
   ⟨.face 43,[⟨662,6139,6,false,false,61808⟩]⟩,
   ⟨.face 56,[⟨663,6140,6,false,false,61808⟩]⟩]

theorem match170 : passed cols frame159 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 661 3) :=
  (batch columns_checked frame159_checked match170).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨62282,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61863,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62479,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62541,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61864,![0,1,2,3,5,4]⟩,⟨62554,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 51,[⟨664,6145,1,false,false,296⟩]⟩]

theorem match171 : passed cols frame160 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 664 1) :=
  (batch columns_checked frame160_checked match171).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨62292,![1,2,3,4,5,0]⟩,⟨62424,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62537,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61910,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62559,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62561,![0,1,2,3,4,5]⟩,⟨61909,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 51,[⟨665,6148,2,true,false,693⟩,⟨666,6149,6,true,true,61909⟩]⟩,
   ⟨.face 63,[⟨667,6154,2,false,false,357⟩]⟩]

theorem match172 : passed cols frame161 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 665 3) :=
  (batch columns_checked frame161_checked match172).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![3,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61913,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61920,![0,1,2,3,4,5]⟩,⟨61922,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62540,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61914,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61919,![0,1,2,3,4,5]⟩,⟨61921,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 16,[⟨668,6155,1,false,true,482⟩,⟨669,6156,6,false,false,61922⟩]⟩]

theorem match173 : passed cols frame162 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 668 2) :=
  (batch columns_checked frame162_checked match173).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62497,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62564,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61964,![0,1,2,3,4,5]⟩]
        else ![⟨62300,![1,2,3,4,5,0]⟩,⟨62436,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62550,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61963,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 63,[⟨670,6159,5,true,true,192⟩]⟩]

theorem match174 : passed cols frame163 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 670 1) :=
  (batch columns_checked frame163_checked match174).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨62301,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61959,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62437,![1,2,3,4,5,0]⟩,⟨62498,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62558,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61960,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 35,[⟨671,6162,6,true,true,61965⟩]⟩]

theorem match175 : passed cols frame164 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 671 1) :=
  (batch columns_checked frame164_checked match175).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61361,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61858,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61968,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61974,![0,1,2,3,4,5]⟩]
        else ![⟨62303,![1,2,3,4,5,0]⟩,⟨61362,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61857,![0,2,3,4,5,1]⟩,⟨62561,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61967,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61973,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 49,[⟨672,6165,6,false,false,61974⟩]⟩]

theorem match176 : passed cols frame165 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 672 1) :=
  (batch columns_checked frame165_checked match176).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![3,7,8,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61387,![1,2,3,4,5,0]⟩,⟨62501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61884,![0,2,3,4,5,1]⟩,⟨61938,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61986,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61388,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61883,![0,2,3,4,5,1]⟩,⟨61937,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61985,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 50,[⟨673,6168,0,true,true,301⟩]⟩,
   ⟨.face 52,[⟨674,6171,6,false,false,61992⟩]⟩]

theorem match177 : passed cols frame166 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 673 2) :=
  (batch columns_checked frame166_checked match177).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![4,5,6,10,11],
   fun i b => (if b then ![⟨62309,![1,2,3,4,5,0]⟩,⟨62446,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62568,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62016,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62505,![1,2,3,4,5,0]⟩,⟨62544,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62571,![0,1,2,4,5,3]⟩,⟨62572,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 55,[⟨675,6178,6,false,false,62016⟩]⟩]

theorem match178 : passed cols frame167 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 675 1) :=
  (batch columns_checked frame167_checked match178).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62519,![1,2,3,4,5,0]⟩,⟨61863,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62570,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62577,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62060,![0,1,2,3,4,5]⟩]
        else ![⟨62324,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61864,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 41,[⟨676,6181,6,false,false,62060⟩]⟩,
   ⟨.face 63,[⟨677,6184,1,true,true,368⟩]⟩]

theorem match179 : passed cols frame168 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 676 2) :=
  (batch columns_checked frame168_checked match179).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![5,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62451,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62557,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62578,![0,1,2,3,4,5]⟩,⟨62077,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 11,[⟨678,6185,4,true,true,71⟩,⟨679,6186,6,false,false,62078⟩]⟩,
   ⟨.face 13,[⟨680,6189,6,false,false,62078⟩]⟩]

theorem match180 : passed cols frame169 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 678 3) :=
  (batch columns_checked frame169_checked match180).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62580,![0,1,2,3,4,5]⟩,⟨62084,![0,1,2,3,4,5]⟩]
        else ![⟨62330,![1,2,3,4,5,0]⟩,⟨62453,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62559,![1,2,3,4,5,0]⟩,⟨62566,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 63,[⟨681,6192,2,true,true,357⟩]⟩]

theorem match181 : passed cols frame170 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 681 1) :=
  (batch columns_checked frame170_checked match181).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![5,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62528,![1,2,3,4,5,0]⟩,⟨62561,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62579,![0,1,2,4,5,3]⟩,⟨62580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,4,5]⟩]
        else ![⟨62332,![1,2,3,4,5,0]⟩,⟨62455,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62568,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 51,[⟨682,6196,2,false,true,524649⟩]⟩,
   ⟨.face 63,[⟨683,6201,6,true,true,62087⟩]⟩]

theorem match182 : passed cols frame171 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 682 2) :=
  (batch columns_checked frame171_checked match182).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62462,![1,2,3,4,5,0]⟩,⟨62534,![1,2,3,4,5,0]⟩,⟨61959,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62578,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62114,![0,1,2,3,4,5]⟩]
        else ![⟨62337,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61960,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 43,[⟨684,6204,6,false,false,62114⟩]⟩]

theorem match183 : passed cols frame172 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 684 1) :=
  (batch columns_checked frame172_checked match183).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨62338,![1,2,3,4,5,0]⟩,⟨62463,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62576,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62535,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62579,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 51,[⟨685,6208,6,true,true,62115⟩]⟩]

theorem match184 : passed cols frame173 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 685 1) :=
  (batch columns_checked frame173_checked match184).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section SumComplete1702
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1702_00
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1702_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1702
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
  (Covers.append (Covers.append (Covers.append (Covers.append cover168 cover169) (Covers.append cover170 cover171)) (Covers.append (Covers.append cover172 cover173) (Covers.append cover174 (Covers.append cover175 cover176)))) (Covers.append (Covers.append (Covers.append cover177 cover178) (Covers.append cover179 cover180)) (Covers.append (Covers.append cover181 cover182) (Covers.append cover183 (Covers.append cover184 cover185)))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered packet7_covered)))

theorem complete : Covers (List.range 688) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1702

-- cert35 section MultiArith1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1702

/-! Interpret the four determinant blocks of the point 1702 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1702 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1702.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1702.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1702.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1702.bindings base B r
  have low' : Trace414.Low (MinorProducts1702.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1702.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1702.truth base B r,MinorProducts1702.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1702.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1702.sound prod
    (SumBatch1702.all SumBatch1702.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section MultiEnd1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1702

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1702
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x7a7ca1404,0x126800004) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1702

-- cert35 section Point1702Section
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1702Keys
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1702

/-! Qualitative permanence for all 5 signed applications of point 1702.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1702Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1702Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1702.required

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
    Maths.LotkaVolterra.QualitativelyPermanent A :=
  cohort_end_to_end A ⟨host,host_in,member⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``five, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1702Section

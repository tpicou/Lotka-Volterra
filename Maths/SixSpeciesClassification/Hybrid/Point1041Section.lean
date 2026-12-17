import Maths.SixSpeciesClassification.Hybrid.FrontierRefute1041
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

-- cert31 section MultiRefute1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1041 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section MultiPrefix1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4572
def cramer : Clauses := (raw.drop 4572).take 247
def walls : Clauses := (raw.drop 4819).take 149
def columns : Clauses := (raw.drop 4968).take 279
def incidence : Clauses := (raw.drop 5247).take 2405
def gains : Clauses := (raw.drop 7652).take 1001
def ordered : Clauses := (raw.drop 8653).take 199
def connected : Clauses := (raw.drop 8852).take 1588
def saturation : Clauses := (raw.drop 10440).take 100
def portfolios : Clauses := raw.drop 10540
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 10541 ∧
    weak.length = 4572 ∧
    cramer.length = 247 ∧
    walls.length = 149 ∧
    columns.length = 279 ∧
    incidence.length = 2405 ∧
    gains.length = 1001 ∧
    ordered.length = 199 ∧
    connected.length = 1588 ∧
    saturation.length = 100 ∧
    portfolios.length = 1 := by
  have total : raw.length = 10541 := by decide +kernel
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
  refine join 4572 h0 ?_
  refine join 247 h1 ?_
  rw [List.drop_drop]
  refine join 149 h2 ?_
  rw [List.drop_drop]
  refine join 279 h3 ?_
  rw [List.drop_drop]
  refine join 2405 h4 ?_
  rw [List.drop_drop]
  refine join 1001 h5 ?_
  rw [List.drop_drop]
  refine join 199 h6 ?_
  rw [List.drop_drop]
  refine join 1588 h7 ?_
  rw [List.drop_drop]
  refine join 100 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section MultiGraph1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1041.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section MultiPortfolio1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1041 excludes subsets of the given
11-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1041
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioFrontierResident.group .p1041))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioFrontierResident.key .p1041) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioFrontierResident.not_saturated .p1041 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioFrontierResident.key .p1041) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioFrontierResident.key .p1041) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1041

-- cert31 section MultiTrace1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1041

/-! One group of 11 faces at point 1041. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62523,490824,538707,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1502,10322,11582,1522,10342,11602,15442,16702,15602,16862,1822,10642,11902,20722,30802,15922,17182,36082,15942,17202,36102,2102,
    10922,12182,21002,31082,41162,42422,51242,52502,2122,10942,12202,21022,31102,41182,42442,51262,52522,2142,10962,12222,21042,31122,
    41202,42462,51282,52542,2162,10982,12242,21062,31142,41222,42482,51302,52562,16082,17342,36242,53882,55142,56402,57662,2242,11062,
    12322,21142,31222,41302,42562,51382,52642,61462,2262,11082,12342,21162,31242,41322,42582,51402,52662,61482,2462,11282,12542,21362,
    31442,41522,42782,51602,52862,61682,243,1503,2763,4023,5283,6543,7803,9063,10323,11583,12843,14103,16623,334144,334145,334146,
    254764,254765,254766,175384,175385,175386,96004,96005,96006,16624,17883,19143,20403,21663,22923,24183,25443,26703,27963,29223,30483,31743,
    33003,34263,353044,353045,353046,273664,273665,273666,194284,194285,194286,114904,114905,114906,35524,36783,38043,39303,40563,41823,43083,44343,
    45603,46863,48123,49383,50643,51903,53163,54423,55683,56943,58203,59463,60723,61983,63243,64503,65763,67023,68283,69543,70803,72063,
    73323,74583,75843,77103,78363,249,263,1523,2783,4043,5303,6563,7823,9083,10343,11603,12863,14123,15383,17903,19163,20423,
    21683,22943,24203,25463,26723,27983,29243,30503,31763,33023,34283,35543,353064,353065,353066,273684,273685,273686,194304,194305,194306,114924,
    114925,114926,35544,36803,38063,39323,40583,41843,43103,44363,45623,46883,48143,49403,50663,51923,53183,54443,55703,56963,58223,59483,
    60743,62003,63263,64523,65783,67043,68303,69563,70823,72083,73343,74603,75863,77123,78383,269,563,1823,3083,4343,5603,6863,
    8123,9383,10643,11903,13163,14423,15683,16943,18203,19463,20723,21983,23243,24503,25763,27023,28283,29543,30803,32063,33323,34583,
    37103,38363,39623,40883,42143,43403,44663,45923,47183,48443,49703,50963,52223,53483,54743,56003,57263,58523,59783,61043,62303,63563,
    64823,66083,67343,68603,69863,71123,72383,73643,74903,393684,393685,393686,314304,314305,314306,234924,234925,234926,155544,155545,155546,76164,
    77423,78683,569,843,2103,3363,4623,5883,7143,8403,9663,10923,12183,13443,14703,15963,333484,333485,333486,254104,254105,254106,
    174724,174725,174726,95344,95345,95346,15964,17223,334744,334745,334746,255364,255365,255366,175984,175985,175986,96604,96605,96606,17224,18483,
    19743,21003,22263,23523,24783,26043,27303,28563,29823,31083,32343,33603,34863,36123,37383,38643,39903,41163,42423,43683,44943,46203,
    47463,48723,49983,51243,52503,55023,372544,372545,372546,293164,293165,293166,213784,213785,213786,134404,134405,134406,55024,55026,55027,56283,
    373804,373805,373806,294424,294425,294426,215044,215045,215046,135664,135665,135666,56284,56286,56287,57543,375064,375065,375066,295684,295685,295686,
    216304,216305,216306,136924,136925,136926,57544,57546,57547,58803,60063,61323,62583,63843,65103,66363,67623,68883,70143,71403,72663,73923,
    75183,76443,77703,78963,849,863,2123,3383,4643,5903,7163,8423,9683,10943,12203,13463,14723,15983,17243,334764,334765,334766,
    255384,255385,255386,176004,176005,176006,96624,18503,19763,21023,22283,23543,24803,26063,27323,28583,29843,31103,32363,33623,34883,36143,
    37403,38663,39923,41183,42443,43703,44963,46223,47483,48743,50003,51263,52523,53783,56303,57563,375084,375085,375086,295704,295705,295706,
    216324,216325,216326,136944,58823,60083,61343,62603,63863,65123,66383,67643,68903,70163,71423,72683,73943,75203,76463,77723,78983,869,
    883,2143,3403,4663,5923,7183,8443,9703,10963,12223,13483,14743,16003,17263,18523,19783,21043,22303,23563,24823,26083,27343,
    28603,29863,31123,32383,33643,34903,36163,37423,38683,39943,41203,42463,43723,44983,46243,47503,48763,50023,51283,52543,53803,55063,
    57583,375104,375105,375106,295724,295725,295726,216344,216345,216346,136964,58843,60103,61363,380144,380145,380146,300764,300765,300766,221384,221385,
    221386,142004,142005,142006,62624,62625,62628,63883,65143,66403,67663,68923,70183,71443,72703,73963,75223,76483,394004,394005,394006,314624,
    314625,314626,235244,235245,235246,155864,77743,79003,889,903,2163,3423,4683,5943,7203,8463,9723,10983,12243,13503,14763,16023,
    17283,18543,19803,21063,22323,23583,24843,26103,27363,28623,29883,31143,32403,33663,34923,36183,37443,38703,39963,41223,42483,43743,
    45003,46263,47523,48783,50043,51303,52563,53823,55083,56343,58863,60123,61383,380164,380165,380166,300784,300785,300786,221404,221405,221406,
    142024,142025,142026,62644,62645,62648,63903,65163,66423,67683,68943,70203,71463,72723,73983,75243,76503,77763,79023,909,983,2243,
    3503,4763,6023,7283,8543,9803,11063,12323,13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,28703,29963,
    31223,32483,33743,35003,36263,37523,38783,40043,41303,42563,43823,45083,46343,47603,48863,50123,51383,52643,53903,55163,56423,57683,
    58943,60203,61463,381504,381505,381506,302124,302125,302126,222744,222745,222746,143364,143365,143366,63984,63985,63986,63987,63988,65243,66503,
    67763,69023,70283,71543,72803,74063,75323,76583,77843,79103,989,1003,2263,3523,4783,6043,7303,8563,9823,11083,12343,13603,
    14863,16123,17383,18643,19903,21163,22423,23683,24943,26203,27463,28723,29983,31243,32503,33763,35023,36283,37543,38803,40063,41323,
    42583,43843,45103,46363,47623,48883,50143,51403,52663,371444,371445,371446,292064,292065,292066,212684,212685,212686,133304,133305,133306,53924,
    53926,53927,53928,55183,56443,57703,58963,60223,61483,62743,65263,66523,67783,69043,70303,71563,72823,74083,75343,76603,77863,79123,
    1009,1203,2463,3723,4983,6243,7503,8763,10023,11283,12543,13803,15063,16323,17583,18843,20103,21363,22623,23883,25143,26403,
    27663,28923,30183,31443,32703,33963,35223,36483,37743,39003,40263,41523,42783,44043,45303,46563,47823,49083,50343,51603,52863,54123,
    55383,56643,57903,59163,60423,61683,380464,380465,380466,301084,301085,301086,221704,221705,221706,142324,142325,142326,62944,62945,62948,64203,
    65463,66723,67983,69243,70503,71763,73023,74283,75543,78063,79323,1209,33,2553,3813,5073,6333,7593,8853,10113,11373,12633,
    13893,15153,16413,17673,18933,20193,21453,22713,23973,25233,26493,27753,29013,30273,31533,32793,34053,35313,36573,37833,39093,40353,
    41613,42873,44133,45393,46653,47913,49173,50433,51693,52953,54213,55473,56733,57993,59253,60513,61773,63033,64293,65553,66813,68073,
    69333,70593,71853,73113,74373,75633,76893,78153,39,173,1433,2693,3953,5213,6473,7733,8993,11513,12773,14033,15293,16553,
    17813,19073,20333,21593,22853,24113,25373,26633,27893,29153,30413,31673,32933,34193,35453,36713,37973,39233,40493,41753,43013,44273,
    45533,46793,48053,49313,50573,51833,53093,54353,55613,56873,58133,59393,60653,61913,63173,64433,65693,66953,68213,69473,70733,71993,
    73253,74513,75773,77033,78293,179,193,1453,2713,3973,5233,6493,7753,9013,10273,12793,14053,15313,16573,17833,19093,20353,
    21613,22873,24133,25393,26653,27913,29173,30433,31693,32953,34213,35473,36733,37993,39253,40513,41773,43033,44293,45553,46813,48073,
    49333,50593,51853,53113,54373,55633,56893,58153,59413,60673,61933,63193,64453,65713,66973,68233,69493,70753,72013,73273,74533,75793,
    77053,78313,199,333,1593,2853,4113,5373,6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,
    25533,26793,28053,29313,30573,31833,33093,34353,35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,
    53253,54513,55773,57033,58293,59553,60813,62073,63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,
    493,1753,3013,4273,5533,6793,8053,9313,10573,11833,13093,14353,15613,16873,18133,19393,20653,21913,23173,24433,25693,26953,
    28213,29473,31993,33253,34513,35773,37033,38293,39553,40813,42073,43333,44593,45853,47113,48373,49633,50893,52153,53413,54673,55933,
    57193,58453,59713,60973,62233,63493,64753,66013,67273,68533,69793,71053,72313,73573,74833,76093,77353,78613,499,653,1913,3173,
    4433,5693,6953,8213,9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,
    32153,33413,34673,35933,37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,
    61133,62393,63653,64913,66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,78773,659,673,1933,3193,4453,5713,6973,
    8233,9493,10753,12013,13273,14533,15793,17053,18313,19573,20833,22093,23353,24613,25873,27133,28393,29653,30913,32173,33433,34693,
    35953,37213,38473,39733,40993,43513,44773,46033,47293,48553,49813,51073,52333,53593,54853,56113,57373,58633,59893,61153,62413,63673,
    64933,66193,67453,68713,69973,71233,72493,73753,75013,76273,77533,78793,679,813,2073,3333,4593,5853,7113,8373,9633,10893,
    12153,13413,14673,15933,17193,18453,19713,20973,22233,23493,24753,26013,27273,28533,29793,31053,32313,33573,34833,36093,37353,38613,
    39873,41133,42393,43653,44913,46173,47433,48693,49953,52473,53733,54993,56253,57513,58773,60033,61293,62553,63813,65073,66333,67593,
    68853,70113,71373,72633,73893,75153,76413,77673,78933,819,833,2093,3353,4613,5873,7133,8393,9653,10913,12173,13433,14693,
    15953,17213,18473,19733,20993,22253,23513,24773,26033,27293,28553,29813,31073,32333,33593,34853,36113,37373,38633,39893,41153,42413,
    43673,44933,46193,47453,48713,49973,51233,53753,55013,56273,57533,58793,60053,61313,62573,63833,65093,66353,67613,68873,70133,71393,
    72653,73913,75173,76433,77693,78953,839,973,2233,3493,4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,
    19873,21133,22393,23653,24913,26173,27433,28693,29953,31213,32473,33733,34993,36253,37513,38773,40033,41293,42553,43813,45073,46333,
    47593,48853,50113,51373,52633,53893,55153,56413,57673,58933,60193,62713,63973,65233,66493,67753,69013,70273,71533,72793,74053,75313,
    76573,77833,79093,979 ]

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

theorem portfolio_checked : MultiPortfolio1041.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x6e9928a10,0x641008a00) t arithmetic) :
    WallInput.Required (0x6e9928a10,0x641008a00) :=
  MultiPortfolio1041.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section MultiCramer1041
-- Generated by generate.py from the portfolio core at 1041 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1041
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x6e9928a10,0x641008a00)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x92339c488ce38c893f42e28691c40b481d5291547a47adc180556336aeaa90e4e9473e308b3a8c4193d385902f3be976929a9848f3df922b0748844e91bb764814bd914be547a52c90dc5447359b906cc346c60a92920348eb4a922272487bb98c781542d15c91b2e1480c28914350479c97804439369d8090d3bf472d068b29624182a9857f053bd84c8ff49d464de492896e48e2b59219dd48732491aa4c480393913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x91cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d5906d6c46c6b39292ac48ebf392231b487c6291b38a480cd19143f9479d4090d468472daf8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c8c2ad842841f86807b3cd9c292abc2490509923c314895788c91d442eb1b91cca04825e7915d0f47b65692a32d48fc74
        else
          if p < 3 then
            0x91c606481f4d91567547afbc90e6e447402b92c6d349201a92be3e491785924ead48a7f48ca45042fd9792b5a9490ef0924618489f5f8c9bbb42f50291d687482fce92ad1449065b923d834896ca91cdf24827398c2395427cdc8679383cd27f915e6147b7a88bb404420d4b8609a73c62ee929bea48f531922c594885a091bcc848160f914d3747a67e90dda64736ed92c62a491f7192bd954916dc924e0448a74b92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda489621
          else
            0x92b7a44910eb92481348a15a8c9db642f6fd91d8824831c992c82549216c92bf904918d7924fff48a9468ca5a242fee992b6fb49104292476a48a0b18c9d0d42f65491d7d948312092ae664907ad923ed548981c91cf4448288b8c24e7427e2e867a8a3cd3d1915fb347b8fa8bb556420e9d860af93c644092c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e2915f0a47b85192a52848fe6f923597488ede
      else
        if p < 6 then
          if p < 5 then
            0x92c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec392ac784905bf923ce748962e91cd5648269d915dc547b70c92a3e348fd2a923452488d9991c4c1481e0891553047ae7790e59f473ee6929b4e48f495922bbd48850490dd0a473651906d7946c6c09292b948ec00922328487c6f91b397480cde914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef8ca64b42ff92
          else
            0x92c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a01592adca490711923e3948978091cea84827ef915f1747b85e92a53548fe7c9235a4488eeb91c613481f5a91568247afc990e6f147403892c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb8c2c3742857e92ad21490668923d904896d78c933342ec7a91cdff482746915e6e47b7b5805f5736b89e929bf748f53e922c664885ad91bcd548161c914d4447a68b90ddb34736fa
        else
          if p < 7 then
            0x91ce0c482753915e7b47b7c2929c0448f54b91bce2481629914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d68c2e324287798683d53cdd1c92c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be91d7e648312d8c2d894286d092ae734907ba923ee24898298c948542edcc91cf51482898915fc047b9078060a936b9f0
          else
            0x91d89c4831e392c83f49218692bfaa4918f192501948a96092b71549105c92478448a0cb91d7f348313a92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02292add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe8991c620481f6791568f47afd690e6fe47404592c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7991d6a1482fe892ad2e490675923d9d4896e4
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa168ca67242ffb992b7cb49111292483a48a1818c9ddd42f72491d8a94831f092c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab292c8e849222f92c05349199a9250c248aa0992b7be49110592482d48a174
          else
            0x92519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa308ca68c42ffd392b7e549112c92485448a19b8c9df742f73e91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d48315492ae9a4907e1923f0948985091cf784828bf
        else
          if p < 11 then
            0x90ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec48c9b2042f46792ac794905c0923ce848962f8c928b42ebd292a3e448fd2b923453488d9a91c4c2481e0991553147ae7890e5a0473ee7929b4f48f496922bbe4885058c816142daa8906d7a46c6c19292ba48ec01922329487c7091b398480cdf914407479d4e90d476472dbd9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a77
          else
            0x8c93dd42ed2492a53648fe7d9235a5488eec91c614481f5b91568347afca90e6f247403992c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc8c2c3842857f8681db3cdb2292ad22490669923d914896d88c933442ec7b91ce00482747915e6f47b7b692a48d48fdd49234fc488e438c8a9f42e3e691c56b481eb29155da47af218056c336b00a90e649473f908b3bec41953385918f3bead6929bf848f53f922c674885ae91bcd648161d914d4547a68c
      else
        if p < 14 then
          if p < 13 then
            0x92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e8c2d8a4286d186832d3cdc7492ae744907bb923ee348982a8c948642edcd91cf52482899915fc147b90892c78a4920d192bef549183c924f6448a8ab8ca50742fe4e92b660490fa79246cf48a0168c9c7242f5b992adcb490712923e3a489781
          else
            0x92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a0238c9c7f42f5c692a54348fe8a9235b2488ef991c621481f6891569047afd792c6ee49203592be594917a0924ec848a80f92b5c4490f0b924633489f7a91d6a2482fe992ad2f490676923d9e4896e591ce0d482754915e7c47b7c392a49a48fde1923509488e5091c578481ebf9155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a699906e3046c77792ca2e49237592c9854922cc
        else
          if p < 15 then
            0x92ade549072c923e5448979b91cec348280a915f3247b87992a55048fe979235bf488f0691c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71892c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b92ae814907c8923ef048983791cf5f4828a6915fce47b91592c7974920de
          else
            0x92c10a491a5192517948aac092c8f649223d92c0614919a89250d048aa178ca67342ffba92b7cc49111392483b48a1828c9dde42f72591d8aa4831f192c84d49219492bfb84918ff92502748a96e8ca5ca42ff1192b72349106a92479248a0d98c9d3542f67c91d80148314892ae8e4907d5923efd48984491cf6c4828b38c250f427e56867ab23cd3f9915fdb47b9228bb57e420ec5860b213c646892c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a03091d75848309f
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c8c9df842f73f91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b59250dd48aa248ca68042ffc792b7d949112092484848a18f8c9deb42f73292c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e6
          else
            0x8c93eb42ed3292a54448fe8b9235b3488efa90e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b92ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde292350a488e5191c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada
        else
          if p < 19 then
            0x92b67b490fc29246ea48a03192ade649072d923e5548979c91cec448280b915f3347b87a92a55148fe989235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a1768c9dd242f71992c84149218892bfac4918f392501b48a96292b71749105e92478648a0cd92ae824907c9923ef148983891cf604828a7915fcf47b91692c7984920df92add9490720923e4848978f
          else
            0x923f0b48985291cf7a4828c1915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18391d8ab4831f28c2e4e4287958683f13cdd3892c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d8024831498c2da54286ec92ae8f4907d6923efe4898458c94a142ede891cf6d4828b4915fdc47b9238060c536ba0c92c7a54920ec92bf10491857924f7f48a8c6
      else
        if p < 22 then
          if p < 21 then
            0x92c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c8c2e684287af86840b3cdd5292ca5649239d92c9ad4922f492c90449224b92c06f4919b69250de48aa258ca68142ffc892b7da49112192484948a1908c9dec42f73392c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e792ae9c4907e3
          else
            0x92517b48aac292c8f849223f92c0634919aa9250d248aa1992b7ce49111592483d48a18491d8ac4831f392c84f49219692bfba49190192502948a97092b72549106c92479448a0db91d80348314a92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a03292ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe9991c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b7
        else
          if p < 23 then
            0x8ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc92c91249225992c07d4919c49250ec48aa3392b7e849112f92485748a19e91d8c648320d92ca5749239e92c9ae4922f592c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a1918c9ded42f73492c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e892ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a53
          else
            0x92c07e4919c59250ed48aa348ca69042ffd792b7e949113092485848a19f8c9dfb42f74291d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae9
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x92ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a
          else
            0x3c59b036af537fe67b309565426b093cc0ac8ba23135c79c79c3f88c092d3cb81785ef3f8044e2362e987a2af4354f7642f3b0427b8a3cd12d420bf93c619c4272f5866f5142036485ffc07fe5d27a3b758c80aa426a6041facf3c5072418b3e3be0e1411bad85180935c6f3301c962a72393cb76e8b98f33c47dd362def30839240a387849fe32fa47029fa134259363caed941e9a53c3f488b20cd8576708ab13c3b602635b5c9300b6c7407c88a41ab2447218427bd7e7d6078d3032981ed
        else
          if p < 27 then
            0x8b33563be2407a343f8ca3b48c9b1f427c403cd1e3420caf3c62528c89f58c1a648baad34194898590e57fe6887a3c2b42daa7418bf48ac31c2a72ef42d21242628141f2f03bd902362ea53084488a4af68c2e258683c88c2d7c3cdc6680609c8ca4f942f5ab8c2cd38c243e8679e1420df43c63978c1ba93cca9342055f8601bb36b0a53641147a3d708681cd36b8918c126b3cc15541fc2185f87d3637d67a343242fcee8c2b81868124427c333cd1d68bb35b8608fe42739e866ffa8baac6
          else
            0x8c2cfa8c24653cd34f420e1b860a774300558ca6654287863cdd2942ff038c9d278c2d96427e48867aa48bb5703c645a36b9fd8ca51342f5c5427d9f3cd3428bb4c78c1bc34205797fe7e73096d18ca46a42f51c42858b8c23af3cd2998609c1805f648c128541fc3b7fdea98c9dc342fef642f661427e3b867a97420eaa860b068ca5068c9c718c93dc427d92420e013c63a442e48e8c1bb68bac258b3c943beb7e7fe7da7a3d7d8ca45d8c9bc83cd28c8bb4113c62fb42db508c12788ba2e7
      else
        if p < 30 then
          if p < 29 then
            0x8601c98b3c958592388ca45e8c9bc98c23a38679468bb4128609b58670b14204c48601207fe7327a3cd542db518c127986681c8ba2e885f88b8b33578588fa411d0d851969301df62a73998c1a658670088baad486007741948a3bea2d8ac31d42d2134262823cb82541f2f13c48948b2a19857fbc85102b7f65ce79bb712a6a5b8a4af784a09a8ca7354287ad86840943006f42ffc68c9dea4287a08ca5d642f6888c2db08c251b3cd405420ed1860b2d36ba174300623cdd368ca52042f5d2
          else
            0x3cdd518ca5d742f6898c2db18c251c867abf420ed23c64754300638c2e4d8683f086834736ba0b8ca52142f5d38c2cfb86829e8c2466867a09420e1c3c63bf4275188671748bac403c5b2a7fe7f53096df42ff048c2d9786833a427e493cd3ec8bb571860b148c1bc486716742057a8ca46b42f51d42858c3cdb2f8c23b0867953420d663c63094274628670be3c5a7436b0177fe73f3096298c128686682941fc3c3c51df35c86042f662427e3c3cd3df420eab3c644e42e48f8c1bb78bac26
        else
          if p < 31 then
            0x860b238060c68ca52342f5d5427daf3cd3528bb4d7860a7a42751a8bac4236413e42f7408ca5d88c9d438c94ae427e64420ed33c64768ca6748c9ddf8ca5cb8c9d363cd3fa8bb57f3c64698ca5228c9c8d8c93f8427dae3cd351420e1d3c63c08c8b634275194205884195f78592533096e08ca5be8c9d29427e4a3cd3ed420eb93c645c8c8b568b3ca342fdb342f51e8c93428c23b18679548bb4208609c38c8aad8c1b1c8bab8b85919d7fe7407a3ce38c82188b33658589088ac3d44287ae
          else
            0x8ca73a8ca69142f7438c2e6b8ca7468ca73986840d8ca72c8ca68342f7358c2e5d8684008ca5da42f68c8c2db48c251f3cd409420ed5860b318ca73842ffd68c2e6986840c8ca5d942f68b427e653cd4088bb58d4300658ca67542f7274287963cdd398ca5cc42f67e4286ed8c25113cd3fb

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62522 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62522 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1041

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1041 (table)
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

theorem cramer_checked : cramer.length = 247 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section WallGroup1041
-- Generated by generate.py from 1041 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1041

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1041
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1041 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4820 through 4823.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,5],true,4), ⟨60504,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,4,5]⟩]⟩

def rows0 : List Row :=
  [⟨42,[(875,false),(60504,false),(62106,true)]⟩,
   ⟨43,[(876,false),(60504,false),(62106,true)]⟩,
   ⟨45,[(878,false),(60504,false),(62106,true)]⟩,
   ⟨46,[(879,false),(60504,false),(62106,true)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4824 through 4827.
def bundle1 : Bundle :=
  ⟨(![0,1,2,5,11],false,4), ⟨60547,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨8,[(841,false),(60547,false),(62121,false)]⟩,
   ⟨13,[(846,false),(60547,false),(62121,false)]⟩,
   ⟨40,[(873,false),(60547,false),(62121,false)]⟩,
   ⟨42,[(875,false),(60547,false),(62121,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4828 through 4832.
def bundle2 : Bundle :=
  ⟨(![0,1,2,9,11],true,4), ⟨60590,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62136,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨41,[(874,false),(60590,false),(60580,true)]⟩,
   ⟨42,[(875,false),(60590,false),(60580,true)]⟩,
   ⟨43,[(876,false),(60590,false),(60580,true)]⟩,
   ⟨44,[(877,false),(60590,false),(60580,true)]⟩,
   ⟨45,[(878,false),(60590,false),(60580,true)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4833 through 4862.
def bundle3 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60594,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨1,[(834,false),(60594,false)]⟩,
   ⟨2,[(835,false),(60594,false)]⟩,
   ⟨3,[(836,false),(60594,false)]⟩,
   ⟨8,[(841,false),(60594,false)]⟩,
   ⟨9,[(842,false),(60594,false)]⟩,
   ⟨10,[(843,false),(60594,false)]⟩,
   ⟨11,[(844,false),(60594,false)]⟩,
   ⟨16,[(849,false),(60594,false)]⟩,
   ⟨17,[(850,false),(60594,false)]⟩,
   ⟨18,[(851,false),(60594,false)]⟩,
   ⟨19,[(852,false),(60594,false)]⟩,
   ⟨24,[(857,false),(60594,false)]⟩,
   ⟨25,[(858,false),(60594,false)]⟩,
   ⟨26,[(859,false),(60594,false)]⟩,
   ⟨32,[(865,false),(60594,false)]⟩,
   ⟨33,[(866,false),(60594,false)]⟩,
   ⟨34,[(867,false),(60594,false)]⟩,
   ⟨35,[(868,false),(60594,false)]⟩,
   ⟨40,[(873,false),(60594,false)]⟩,
   ⟨41,[(874,false),(60594,false)]⟩,
   ⟨42,[(875,false),(60594,false)]⟩,
   ⟨43,[(876,false),(60594,false)]⟩,
   ⟨48,[(881,false),(60594,false)]⟩,
   ⟨49,[(882,false),(60594,false)]⟩,
   ⟨50,[(883,false),(60594,false)]⟩,
   ⟨51,[(884,false),(60594,false)]⟩,
   ⟨56,[(889,false),(60594,false)]⟩,
   ⟨57,[(890,false),(60594,false)]⟩,
   ⟨58,[(891,false),(60594,false)]⟩,
   ⟨59,[(892,false),(60594,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4863 through 4864.
def bundle4 : Bundle :=
  ⟨(![0,1,3,4,11],true,2), ⟨60604,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨42,[(875,false),(60604,false)]⟩,
   ⟨50,[(883,false),(60604,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4865 through 4875.
def bundle5 : Bundle :=
  ⟨(![0,1,3,10,11],true,2), ⟨60644,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨17,[(850,false),(60644,false)]⟩,
   ⟨24,[(857,false),(60644,false)]⟩,
   ⟨34,[(867,false),(60644,false)]⟩,
   ⟨41,[(874,false),(60644,false)]⟩,
   ⟨42,[(875,false),(60644,false)]⟩,
   ⟨43,[(876,false),(60644,false)]⟩,
   ⟨49,[(882,false),(60644,false)]⟩,
   ⟨50,[(883,false),(60644,false)]⟩,
   ⟨56,[(889,false),(60644,false)]⟩,
   ⟨57,[(890,false),(60644,false)]⟩,
   ⟨58,[(891,false),(60644,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4876 through 4877.
def bundle6 : Bundle :=
  ⟨(![0,1,8,9,11],true,4), ⟨60768,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,3,4,5,2]⟩,⟨62173,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62194,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨44,[(877,false),(60768,false),(60579,true)]⟩,
   ⟨45,[(878,false),(60768,false),(60579,true)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4878 through 4908.
def bundle7 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60773,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨1,[(834,false),(60773,false)]⟩,
   ⟨4,[(837,false),(60773,false)]⟩,
   ⟨5,[(838,false),(60773,false)]⟩,
   ⟨8,[(841,false),(60773,false)]⟩,
   ⟨9,[(842,false),(60773,false)]⟩,
   ⟨12,[(845,false),(60773,false)]⟩,
   ⟨13,[(846,false),(60773,false)]⟩,
   ⟨16,[(849,false),(60773,false)]⟩,
   ⟨17,[(850,false),(60773,false)]⟩,
   ⟨20,[(853,false),(60773,false)]⟩,
   ⟨21,[(854,false),(60773,false)]⟩,
   ⟨24,[(857,false),(60773,false)]⟩,
   ⟨25,[(858,false),(60773,false)]⟩,
   ⟨28,[(861,false),(60773,false)]⟩,
   ⟨29,[(862,false),(60773,false)]⟩,
   ⟨32,[(865,false),(60773,false)]⟩,
   ⟨33,[(866,false),(60773,false)]⟩,
   ⟨36,[(869,false),(60773,false)]⟩,
   ⟨37,[(870,false),(60773,false)]⟩,
   ⟨40,[(873,false),(60773,false)]⟩,
   ⟨41,[(874,false),(60773,false)]⟩,
   ⟨44,[(877,false),(60773,false)]⟩,
   ⟨45,[(878,false),(60773,false)]⟩,
   ⟨48,[(881,false),(60773,false)]⟩,
   ⟨49,[(882,false),(60773,false)]⟩,
   ⟨52,[(885,false),(60773,false)]⟩,
   ⟨53,[(886,false),(60773,false)]⟩,
   ⟨56,[(889,false),(60773,false)]⟩,
   ⟨57,[(890,false),(60773,false)]⟩,
   ⟨60,[(893,false),(60773,false)]⟩,
   ⟨61,[(894,false),(60773,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4909 through 4913.
def bundle8 : Bundle :=
  ⟨(![0,2,3,4,7],true,5), ⟨60776,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨62101,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨14,[(847,false),(60776,false)]⟩,
   ⟨15,[(848,false),(60776,false)]⟩,
   ⟨18,[(851,false),(60776,false)]⟩,
   ⟨26,[(859,false),(60776,false)]⟩,
   ⟨30,[(863,false),(60776,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4914 through 4915.
def bundle9 : Bundle :=
  ⟨(![0,2,3,5,7],false,4), ⟨60787,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,3,4,5]⟩]⟩

def rows9 : List Row :=
  [⟨44,[(877,false),(60787,false),(62211,true)]⟩,
   ⟨45,[(878,false),(60787,false),(62211,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4916 through 4916.
def bundle10 : Bundle :=
  ⟨(![0,2,5,7,9],false,4), ⟨60869,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,3,4,5]⟩]⟩

def rows10 : List Row :=
  [⟨46,[(879,false),(60869,false),(62246,true)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4917 through 4917.
def bundle11 : Bundle :=
  ⟨(![0,3,4,5,7],false,2), ⟨60937,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨43,[(876,false),(60937,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4918 through 4920.
def bundle12 : Bundle :=
  ⟨(![0,3,4,7,9],true,5), ⟨60948,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨62151,![0,2,3,4,5,1]⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨14,[(847,false),(60948,false),(62257,false)]⟩,
   ⟨15,[(848,false),(60948,false),(62257,false)]⟩,
   ⟨30,[(863,false),(60948,false),(62257,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4921 through 4921.
def bundle13 : Bundle :=
  ⟨(![0,3,4,7,11],true,2), ⟨60952,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨43,[(876,false),(60952,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4922 through 4928.
def bundle14 : Bundle :=
  ⟨(![0,3,7,10,11],false,2), ⟨61021,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨17,[(850,false),(61021,false)]⟩,
   ⟨33,[(866,false),(61021,false)]⟩,
   ⟨40,[(873,false),(61021,false)]⟩,
   ⟨41,[(874,false),(61021,false)]⟩,
   ⟨42,[(875,false),(61021,false)]⟩,
   ⟨49,[(882,false),(61021,false)]⟩,
   ⟨57,[(890,false),(61021,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4929 through 4929.
def bundle15 : Bundle :=
  ⟨(![0,3,9,10,11],true,2), ⟨61030,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62225,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62174,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,3,4,5,2]⟩,⟨62275,![0,1,3,4,5,2]⟩],
   ![⟨62283,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨58,[(891,false),(61030,false),(62225,false),(62283,true)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4930 through 4945.
def bundle16 : Bundle :=
  ⟨(![0,5,8,9,10],true,1), ⟨61108,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨29,[(862,false),(61108,false)]⟩,
   ⟨32,[(865,false),(61108,false)]⟩,
   ⟨33,[(866,false),(61108,false)]⟩,
   ⟨36,[(869,false),(61108,false)]⟩,
   ⟨37,[(870,false),(61108,false)]⟩,
   ⟨40,[(873,false),(61108,false)]⟩,
   ⟨41,[(874,false),(61108,false)]⟩,
   ⟨44,[(877,false),(61108,false)]⟩,
   ⟨45,[(878,false),(61108,false)]⟩,
   ⟨48,[(881,false),(61108,false)]⟩,
   ⟨49,[(882,false),(61108,false)]⟩,
   ⟨52,[(885,false),(61108,false)]⟩,
   ⟨53,[(886,false),(61108,false)]⟩,
   ⟨56,[(889,false),(61108,false)]⟩,
   ⟨57,[(890,false),(61108,false)]⟩,
   ⟨60,[(893,false),(61108,false)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4946 through 4947.
def bundle17 : Bundle :=
  ⟨(![1,2,3,5,10],false,0), ⟨61167,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,2,3,4,5]⟩]⟩

def rows17 : List Row :=
  [⟨50,[(883,false),(61167,false),(61165,true)]⟩,
   ⟨58,[(891,false),(61167,false),(61165,true)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4948 through 4948.
def bundle18 : Bundle :=
  ⟨(![1,2,3,5,11],false,0), ⟨61169,![0,1,2,3,4,5]⟩,
   ![⟨62106,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨50,[(883,false),(61169,false),(62106,false),(61166,true)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4949 through 4949.
def bundle19 : Bundle :=
  ⟨(![1,2,3,5,11],true,4), ⟨61170,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨62106,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨41,[(874,false),(61170,false),(62313,false)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4950 through 4950.
def bundle20 : Bundle :=
  ⟨(![1,2,3,7,10],false,0), ⟨61183,![0,1,2,3,4,5]⟩,
   ![⟨62112,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61181,![0,1,2,3,4,5]⟩]⟩

def rows20 : List Row :=
  [⟨60,[(893,false),(61183,false),(62112,false),(61181,true)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4951 through 4951.
def bundle21 : Bundle :=
  ⟨(![1,2,5,9,10],true,0), ⟨61282,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61280,![0,1,2,3,4,5]⟩]⟩

def rows21 : List Row :=
  [⟨58,[(891,false),(61282,false),(61280,true)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

-- Optional core positions 4952 through 4952.
def bundle22 : Bundle :=
  ⟨(![1,2,8,9,10],true,0), ⟨61330,![0,1,2,3,4,5]⟩,
   ![⟨60577,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61241,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨60578,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61242,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61328,![0,1,2,3,4,5]⟩]⟩

def rows22 : List Row :=
  [⟨58,[(891,false),(61330,false),(60577,false),(61241,true),(61328,true)]⟩]

theorem verified22 : checked key table bundle22 = true := by decide +kernel

theorem accepts22 : rows22.all (accepts bundle22) = true := by decide +kernel

theorem decoded22 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows22, Satisfied v w :=
  group diag fit bound active verified22 accepts22

-- Optional core positions 4953 through 4953.
def bundle23 : Bundle :=
  ⟨(![1,2,9,10,11],true,0), ⟨61336,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61193,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61279,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61194,![0,1,3,4,5,2]⟩,⟨62353,![0,1,3,4,5,2]⟩,⟨61280,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨61319,![0,1,3,4,5,2]⟩,⟨61327,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows23 : List Row :=
  [⟨58,[(891,false),(61336,false),(61193,true),(61279,true),(61319,true),(61327,true)]⟩]

theorem verified23 : checked key table bundle23 = true := by decide +kernel

theorem accepts23 : rows23.all (accepts bundle23) = true := by decide +kernel

theorem decoded23 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows23, Satisfied v w :=
  group diag fit bound active verified23 accepts23

-- Optional core positions 4954 through 4954.
def bundle24 : Bundle :=
  ⟨(![1,3,4,6,11],false,2), ⟨61355,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows24 : List Row :=
  [⟨49,[(882,false),(61355,false)]⟩]

theorem verified24 : checked key table bundle24 = true := by decide +kernel

theorem accepts24 : rows24.all (accepts bundle24) = true := by decide +kernel

theorem decoded24 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows24, Satisfied v w :=
  group diag fit bound active verified24 accepts24

-- Optional core positions 4955 through 4962.
def bundle25 : Bundle :=
  ⟨(![1,3,6,10,11],true,2), ⟨61418,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows25 : List Row :=
  [⟨17,[(850,false),(61418,false)]⟩,
   ⟨24,[(857,false),(61418,false)]⟩,
   ⟨40,[(873,false),(61418,false)]⟩,
   ⟨41,[(874,false),(61418,false)]⟩,
   ⟨42,[(875,false),(61418,false)]⟩,
   ⟨43,[(876,false),(61418,false)]⟩,
   ⟨50,[(883,false),(61418,false)]⟩,
   ⟨57,[(890,false),(61418,false)]⟩]

theorem verified25 : checked key table bundle25 = true := by decide +kernel

theorem accepts25 : rows25.all (accepts bundle25) = true := by decide +kernel

theorem decoded25 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows25, Satisfied v w :=
  group diag fit bound active verified25 accepts25

-- Optional core positions 4963 through 4964.
def bundle26 : Bundle :=
  ⟨(![2,3,4,6,7],false,5), ⟨61617,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨62314,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows26 : List Row :=
  [⟨10,[(843,false),(61617,false)]⟩,
   ⟨11,[(844,false),(61617,false)]⟩]

theorem verified26 : checked key table bundle26 = true := by decide +kernel

theorem accepts26 : rows26.all (accepts bundle26) = true := by decide +kernel

theorem decoded26 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows26, Satisfied v w :=
  group diag fit bound active verified26 accepts26

-- Optional core positions 4965 through 4968.
def bundle27 : Bundle :=
  ⟨(![3,4,6,7,11],true,2), ⟨61882,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows27 : List Row :=
  [⟨11,[(844,false),(61882,false)]⟩,
   ⟨16,[(849,false),(61882,false)]⟩,
   ⟨19,[(852,false),(61882,false)]⟩,
   ⟨51,[(884,false),(61882,false)]⟩]

theorem verified27 : checked key table bundle27 = true := by decide +kernel

theorem accepts27 : rows27.all (accepts bundle27) = true := by decide +kernel

theorem decoded27 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows27, Satisfied v w :=
  group diag fit bound active verified27 accepts27

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17, ``decoded18, ``decoded19, ``decoded20, ``decoded21, ``decoded22, ``decoded23, ``decoded24, ``decoded25, ``decoded26, ``decoded27] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1041

-- cert31 section WallGroups1041
-- Generated by generate.py from 1041 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1041

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1041
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1041 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17) ++ rows18) ++ rows19) ++ rows20) ++ rows21) ++ rows22) ++ rows23) ++ rows24) ++ rows25) ++ rows26) ++ rows27)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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
    (decoded26 diag fit bound active))
    (decoded27 diag fit bound active))

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1041.free] at h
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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1041

-- cert31 section MinorProducts1041
-- Generated by generate.py from 1041 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,727 product atoms used by the optional
point-1041 core. A second packed table selects 1,737 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1041
open Maths.Counterexample
open MinorDictionary1041 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 92175 then
    if x < 75303 then
      if x < 67822 then
        if x < 64274 then
          0xf296ece90fb11f2a7ecb70fb0e0000ecb80fb0d0000ecb10f9dbf2a9ecb20f9d80000ecb10f9cff2a7ecb20f9ccf296ecb10f8430000ecb20f8400000ec780f81bf29aec770f818f2a9ec640f8160000ec840f812f298ec830f8110000ec640f80ef2a8ec630f80df29aec720f7b20000ec710f7b1f2a9ec600f7ae0000ec5f0f7adf29aec6e0f6da0000ec6d0f6d9f299ec6e0f6d70000ec6d0f6d40000ec580f582f2a8ec570f581f29aec550f4920000ec560f491f298ec570f48f0000ec570f48ef298ec580f48d0000ec580f48c
        else
          0xedac108edf29aedac108ecf2faeca4108eb0000eca4108eaf2faeca3108e90000eca3108e8f299edab108e70000edac108e4f2faeca2108e30000ec8c1066ef2faec8b1066df2faec6e1039b0000ec6d10398f2a6ed65102f20000ed66102f10000ed78102c6f298ed77102c50000ec5610196f2faec5510195f296ed27100f30000ed28100f00000ecdf100eff2a7ece0100ecf29aecff100420000ed0010041f2a9ecd91003e0000ecda1003df297ecee0fb670000eced0fb64f2c5ec770fb630000ec780fb600000ecea0fb12
      else
        if x < 72063 then
          0xf295eeb51197c0000ee621197bf2a6ee6111978f299ee7e117dff2a8ee3c1145f0000ee3b1145cf2a9ee14110060000ee13110050000ecfa11002f2faecf911001f295ee6910fe60000ee6a10fe5f2a6ee1410fe20000ee1310fe1f297ee3d10e3f0000ee3e10e3cf2c5ed9310e39f296ee3310d3f0000ee3410d3c0000000010c22f298f33e10c210000edd310a16f297edd410a150000edd1109f2f298edd2109f10000ed91109eef2a8ed92109ed0000edd1109dff295edd2109dc0000ed91109dbf2a6ed92109d8f29aedab108ee
        else
          0xefa112624f297ef9c1259f0000ef9b1259cf2c5eee41259b0000eee3125980000ecb1124fff369ecb2124fcf299ef47124b70000ef48124b4f295ef5f124360000ef6012435f2a6ef09124320000ef0a124310000eca112373f368eca212370f295f397122020000000012201f297eeee11ba30000eeed11ba00000f36811a6bf29a000011a68f296eedd11a4b0000eede11a480000eeba119e6f296eeb9119e5f2a7ee66119e20000ee65119e10000eeb611996f298eeb5119950000ee6211992f2a8ee61119910000eeb61197f
    else
      if x < 91503 then
        if x < 84124 then
          0xf2a8f0ea1489b0000f0e9148980000edeb14897f368edec14894f295f15e148860000f15d14885f2a6f0ea148820000f0e9148810000f12814767f29af12714764f2faef74147610000ede11475ff369ede21475c0000ede11475bf368ede2147580000f117142aff295f118142ac0000f0ca142abf2a6f0c9142a80000f0d113bfaf297f0d213bf9f297f0b013a370000f0af13a34f2a9efb612eae0000efb512eadf369ecff12eaa0000ed0012ea90000f00712c66f296f00812c65f2a7efa812c620000efa712c61f296efa212627
        else
          0xaf2971656e018a00001656d000a00001656c0183f296165530003000016550018200001654b0002f295165480000f263164a2f299f264164a1f2c5f172160cdf298f1fe15457f368ee65154520000ee6615451f297f1fe1544f0000f1fd1544cf2c5f0fe15449f295f17214af20000f17114af1f2a6f0fe14aee0000f0fd14aedf297f168149c7f297f167149c50000f167149c40000f168149bbf295f168149baf295f167149b80000f0f4149b7f2a6f0f3149b40000f160148c6f297f15f148c5f298f15e1489f0000f15d1489c
      else
        if x < 91759 then
          0xcaf2971666e024a00001666d00ca00001666c0244f2971666b00c400001666801cdf2981661b004d00001661801fcf29716617007c0000166140213f29616613009300001661001bbf298165f7003b0000165f401eaf297165f3006a0000165f001b5f298165ef00350000165ec01e4f297165eb00640000165e8018bf298165af000b0000165ac0185f298165ab00050000165a801a2f2971658f002200001658c01b9f2961658b0039000016588019cf29716587001c00001658401b3f296165830033000016580018af2971656f
        else
          0x8a00001680c01fef29a16803007e00001680001f2f29a167f700720000167f401e6f29a167eb00660000167e8004ef29a167d201ce0000167d101c2f29a167c700420000167c401b6f29a167bb00360000167b80192f29a1679700120000167940006f29a1678a0186000016789021d00001677f009df2991677c021100001677b0091f2991677801ed00001676f006df2991676c01e100001676b0061f299167680245f298166ab00c50000166a800d0f29716676025000001667500f20000166720272f29516671024af2971666f
  else
    if x < 98316 then
      if x < 96013 then
        if x < 95315 then
          0x4ef29a17450019cf2a51744f001c00001744c01b3f2a31744b003300001744802a4f2a41737b0124000017378012200001734e02a2f2a01734d02a1f29e1734b012100001734801fcf2a41725f007c00001725c0213f2a21725b0093000017258000500001714a0185f2981714900720000170c201f2f2a5170c100d10000170be0251f2a4170bd022ef29a1683300aef29a16832022e00001683100ae0000168300222f29a1682700a20000168240216f29a1681b0096f29a1681a02160000168190096000016818020af29a1680f
        else
          0xcf2a91770c01b5f2a8176cb00350000176c80185f2a81768b0005f2a81768a000500001768801890000176570009f2a71765401830000176530003f2a71765002bcf2a51761f013c00001761c02d3f2a31761b015300001761802a4f2a5175fb0124f2a5175fa02a40000175f901240000175f801220000175ce02a2f2a1175cd01210000175ca02a1f29f175c90244f2a51757b00c400001757800c1f29f17548022e00001751300aef29a1751001fcf2a51750f007c00001750c0213f2a31750b009300001750801ce000017453
      else
        if x < 96234 then
          0x2750000177e901e600001778f0066f2a91778c0245f2a81778b00c5000017788005a00001777a01daf2a91777900ff000017776027ff2a717775010a000017772028af2a617771005400001776e01d4f2a91776d00f900001776a0279f2a717769004e00001776601cef2a91776500f30000177620273f2a717761004800001775e01c8f2a91775d00f800001775a0278f2a617759004200001775601c2f2a91775500f20000177520272f2a61775101bc00001774f003cf2a91774c018c00001770f000c00001770e018cf2a91770d
        else
          0x27500001800b00f500001800a0275f2ae1800900f5f2ae1800800f9ec6d17f960279ec6e17f9500f9ec6e17f9400f3ec6e17f900278f2ab17f8f00f8000017f8c024af29717f4f00caf29717f4e024a000017f4d00ca000017f4c003b000017f0e01bbf2ae17f0d0035000017f0a01b5f2ae17f090039ec6e17e9401b2f2ab17e8b0032000017e8800ba000017836023af2a9178350119f2a8178320299000017831015f00001782e02dff2a71782d016a00001782a02eaf2a61782900960000177ee0216f2a9177ed00f5f2a8177ea
    else
      if x < 112650 then
        if x < 102199 then
          0x122000018f340066f2b918f2a01e6000018f2901c2f2b918ed70042000018ed40281f2a818ed30101000018ed00272f2b418ecf00f2000018ecc0219f2b618e330099000018e300229000018e2f00a9f2b218e2c0063f2b618dfa01e3000018df901e6000018ceb0066f2b818ce80275ec731850b00f5ec741850800cbec73184ce00f90000184b60279f2ad184b500f30000184b20273f2ad184b10054f2a9183ae01d40000183ad00390000183aa01b9f2ad183a90036f2a91838a01b6000018389027b00001800f00fbf2ae1800c
        else
          0x281f2ae1b80900f200001b8060272f2c21b8050213eca21b76b0093eca21b76a0093eca11b768003500001b6ba01b5f2ae1b6b900c5ec921a18c0124f29f1a18a02a400001a189024af29f1a10f00ca00001a10c00f5f2b9192dc0124f2b8192da02a40000192d900c5f2b91926c0124f29a1926a02a4000019269022ef2b918f9f00ae000018f9c02d3f2b618f9b0153000018f980222f2b918f8b00a2000018f8802d2f2b418f870152000018f840096f2b918f7a0216000018f7901f2f2b918f3b0072000018f3802a2f2b418f37
      else
        if x < 113433 then
          0x151f2bf1bb1802a400001bacb012400001baca02a4f2a51bac90124f2a51bac800f3eca41baaa00f800001baa60278f2c31baa500fd00001baa2027df2bf1baa1027200001ba9f00f200001ba9e0272f2c31ba9d00f2f2c31ba9c00f100001ba9a0271f2bf1ba99024400001ba4b00c400001ba4a0244f2a51ba4900c4f2a51ba48021600001b9fb009600001b9fa0216f2b81b9f90096f2b81b9f801b600001b93b003600001b93a01b6f2b81b9390036f2b81b9380153eca21b8aa02d1f2be1b89b015100001b898010100001b80a
        else
          0x1d00001c05001a2f2c81c017002200001c01402b600001be370136f2c51be3402a400001be2b0124f2c51be28026ef2c51be25025600001be1700d6f2c51be14024a00001be0f00caf2c51be0c024400001be0b00c4f2c51be0801e400001bdeb0064f2c51bde8015300001bdaa02d3f2c41bda90121ec921bd6a00aef2b91bc9e022e00001bc9d009300001bc9a0213f2c41bc990216f2b91bc7b009600001bc7802d3eca41bb2b0153eca31bb28015200001bb1e02d2f2c31bb1d02d100001bb1b015100001bb1a02d1f2bf1bb19

private def productPage1 (x : Nat) : Nat :=
  if x < 158118 then
    if x < 131026 then
      if x < 126700 then
        if x < 123027 then
          0xa200001e0900281f2dc1e08f010100001e08c02b600001c6b70136f2cb1c6b40054f2cb1c3ce01d400001c3cd00f900001c3ca0279f2c81c3c900f9f2c81c3c8004ef2cb1c3c601ce00001c3c500f300001c3c20273f2c81c3c10054f2c51c24e01d400001c24d003900001c24a01b9f2c81c249018cf2c51c1d7000cf2c51c1d6000c00001c1d4018900001c1d30009f2971c1d000e8f2c81c11e026800001c11d010a00001c11a028af2c61c1190262f2c81c11700e200001c11401a3f2c91c057002300001c054019df2c91c053
        else
          0x2b600001ed370136f2de1ed34010df2de1ec9e02d3f2dd1ec9b015300001ec980101f2cb1ebc6028100001ebc500fff2a51ebc2027f00001ebc100f200001ebbe0272f2db1ebbd00f5f2cb1ebae027500001ebad00f3f2a51ebaa027300001eba9007200001e8a601f2f2de1e8a5012ff2a41e8a202af00001e8a1012200001e89e02a2f2da1e89d006600001e6ce01e6f2cf1e6cd0063f2a41e6ca01e300001e6c902baf2d91e56f013a00001e56c02b9f2d51e56b013900001e568013900001e2ea02b9f2d41e2e90222f2dd1e093
      else
        if x < 127474 then
          0x1ce00001f1f1004e00001f1f001c8f2e41f1ef004800001f1ec0278f2e01f1eb00f800001f1e801c2f2e41f1e7004200001f1e40272f2e01f1e300f200001f1e001b6f2e41f1db003600001f1d8003500001f15a01b5f2e31f159000af2c51f0ce018a00001f0cd005a00001effe01daf2e21effd010a00001effa028af2df1eff901d400001eff7005400001eff601d4f2e21eff50054f2e21eff4004e00001eff201cef2e21eff101cdf2e11ef73004d00001ef70019df2e11ef33001d00001ef3001b9f2a71eeef003900001eeec
        else
          0x249ec6e1ffd101cdf2e61ffb3004df2e61ffb201cd00001ffb1004d00001ffb001ca00001ff23004af2e51ff200039ec6e1ff0c000400001fece0184f2c81fecd0003ec6d1feca0183ec6e1fec9023af2e41f2bb00ba00001f2b8029900001f2b70119f2e31f2b402eaf2e01f2b3016a00001f2b00216f2e41f27f009600001f27c027500001f27b00f5f2e31f27801daf2e41f1ff005a00001f1fc028af2e01f1fb010a00001f1f801d4f2e41f1f70054f2e41f1f601d400001f1f5005400001f1f401cef2e41f1f3004ef2e41f1f2
    else
      if x < 154681 then
        if x < 141076 then
          0x1b5f2e32252b00350000225280275ed0720a9b00f5ed0820a9800cbed0720a5602aa000020a53012af2cb20a50024a000020a0f00caf2cb20a0c01d4f2e4209370054f2e42093601d4000020935005400002093401cef2e420933004ef2e42093201ce000020931004e00002093001bcf2e42091f003c00002091c00f900002052e0279f2ad2052d00f300002052a0273f2ad2052901d4000020437005400002043601d4f2e2204350054f2e220434010a000020022028af2e52002100ca00001ffd6024af2c81ffd500c9ec6d1ffd2
        else
          0x2d3eca325c1b0153eca425c18013c000025bfa02bcf2dd25bf902a4000025bcf0124f2dd25bcc02a3eca325bcb0123eca425bc8022e000025b2b00aef2f225b28014800002598a02c8f2dc25989013a00002598602baf2f825985013c00002597a02bcf2dc25979010d00002592a028df2e625929022a00002587f00aaf2f82587c006400002580e01e4f2dc2580d0063eca12580a01e3eca225809004d0000257ea01cdf2e6257e900aef2f42272a022e0000227290222f2f42271b00a200002271802d2f2f0227170152000022714
      else
        if x < 156049 then
          0x1e6f2fa2618b0066f2fa2618a01e60000261890054f2fa2617e01d400002617d01cef2fa2617b004ef2fa2617a01ce000026179004e00002617801c2f2fa261730042f2fa2617201c2000026171003cf2fa2616e01bc00002616d0036f2fa2616a01b60000261690186f2fa2614b0006f2fa2614a0186000026149000600002614800ae00002602a022ef2f42602902d3f2c425e9b0153000025e980123f2c425e6a02a3000025e69022ef2f325dab00ae000025da8016a000025c3e02eaf2f925c3d0169000025c3a02e9f2f725c39
        else
          0x2560000269a500d0f2ff269a202500000269a1024af2ff2699f00caf2ff2699e024a00002699d00ca00002699c0244f2ff2699b00c4f2ff2699a024400002699900c400002699801ec0000268d7006cf2fa268d4018bf300268d3000b0000268d0018c00002684f000c00002684e018cf2fa2684d000cf2fa2684c00b4f2fa261be02340000261bd00aef2fa261ba022e0000261b90222f2fa261b3021cf2fa261af009c0000261ac0216f2fa261ab0096f2fa261aa02160000261a900960000261a80072f2fa2619201f2000026191
  else
    if x < 170637 then
      if x < 164620 then
        if x < 159490 then
          0x28a000026f0100a2000026ca60222f30326ca5008a000026c8e020af30326c8d01c2000026c470042f30326c440257f300269d700d70000269d40251f300269d300d10000269d00245f300269cb00c5f300269ca02450000269c900c50000269c8026ef2ff269c700ee0000269c40285f2fe269c301050000269c00268f2ff269bf00e80000269bc027ff2fe269bb00ff0000269b80262f2ff269b700e20000269b40279f2fe269b300f90000269b0025cf2ff269af00dc0000269ac0273f2fe269ab00f30000269a800d6f2ff269a6
        else
          0x268f30f282bb00e80000282b8027ff30d282b700ff0000282b400d0f30f2828e025000002828d00c2f2a12824a0242000028249007200002819e01f2f3032819d02c8f30e280bb01480000280b802dff30c280b7015f0000280b402b0f30e2808f013000002808c02adf30728057012d0000280540208f30e27f7b0088000027f78021ff30c27f77009f000027f7401f0f30e27f4f0070000027f4c0281f30426f930101000026f9002d2f30326f8f0152f30326f8e0152000026f8c010df2fa26f06028d000026f05010af29a26f02
      else
        if x < 167309 then
          0x2a4f31128d8b0124f31128d8a02a4000028d890124000028d88012df30b28d6e02ad000028d6d02a1f30b28d6b0121000028d680275000028d0f00f5f30028d0c0244f31128d0b00c4000028d0800d1000028cd60251f30028cd500c5000028cca0245f30028cc900d1000028ac20251f31128ac10122000028abe02a2f30f28abd0119000028a9a0299f2ff28a99010a000028a96028af30f28a9502bcf30f28323013c00002832002d3f30d2831f015300002831c02eaf2a12831b016a00002831802b0f30f2830f013000002830c
        else
          0xf2000029a8a0272f2ab29a890047000029a1e01c7f31a29a1d0041000029a1a01c1f31a29a190016f2fc2995e019600002995d01daf31428eff005a000028efc027ff31228efb00ff000028ef801c2f31428edb0042000028ed80011000028e1a0191f31328e190008000028dce0188f2a628dcd02c8f31128dbb0148000028db802dff31028db7015f000028db402bcf31128da7013c000028da402d3f31028da30153000028da002b0f31128d970130000028d94012af31128d9202aa000028d910151f30b28d8e02d1000028d8d
    else
      if x < 179220 then
        if x < 174356 then
          0x250f2ff2a91300d000002a910024af2ff2a90f00caf2ff2a90e024a00002a90d00ca00002a90c0244f2ff2a90b00c400002a908009cf3162a8c6021c00002a8c5003b00002a8c201bbf31c2a8c10096f3162a8be021600002a8bd003500002a8ba01b5f31c2a8b9003cf3162a81e01bc00002a81d0251eda529fdb00d1eda629fd800ff000029fc2027ff31929fc10255000029fa700d5f31929fa4024f000029fa300cff31929fa001c8f31429e9f0048000029e9c01c2f31429e9b0042000029e9800f8000029a8e0278f2ab29a8d
        else
          0x299f3132bc13011900002bc10027ff3242bc0f00ff00002bc0c006ff3242bb0e01ef00002bb0d00a200002ba260222f3262ba2501daf3262b9dd019200002b9970012f3262b994010700002a9a60287f31c2a9a5028100002a9a3010100002a9a20281f31c2a9a10101f31c2a9a0027500002a99b00f500002a99a0275f31c2a99900f5f31c2a9980105edac2a9460285edab2a9450105edab2a94400ffedac2a942027fedab2a9410279edac2a93f00f9edab2a93c0256f2ff2a91700d6f2ff2a916025600002a91500d600002a914
      else
        if x < 192780 then
          0x15d00002efa602ddf32c2efa500f9ede22e076029000002e0730110f2bf2e07000f800002e05e0278f2bf2e05d00f200002e05a0272f2bf2e05900d1eddc2d6240130f3082d62202b000002d6210268f32d2d5ff00e800002d5fc027ff32b2d5fb00ff00002d5f80256f3082d59f00d600002d59c0250f3082d59b00d000002d59800d100002c6c20251f3292c6c1012200002c6be02a2f3262c6bd011900002c69a0299f3162c699010a00002c696028af3262c69501f2f3272bc3f007200002bc3c01daf3272bc17005a00002bc14
        else
          0x216f3292fd8902e5f3302f4c7016500002f4c402f5eddb2f4c30175eddc2f4c0012ff3302f48e02af00002f48d023a00002f3bb00baf3272f3b8021ff3302f3b7009f00002f3b400a200002f38e0222f3272f38d007200002f33e01f2f3272f33d015fedf22f23e02ddf32d2f227015d00002f22402b0f30f2f1df013000002f1dc0124f30f2f1ce02a400002f1cd012200002f1ca02a2f2c32f1c9027df32d2f1a700fd00002f1a4027200002f19b00f200002f19a0272f2c32f19900f2f2c32f1980222f3262f10f00a200002f10c

private def productPage2 (x : Nat) : Nat :=
  if x < 258010 then
    if x < 222528 then
      if x < 201505 then
        if x < 198334 then
          0x2850000306bb0105f2fc306b80042f337306b6027f0000306b300fff2fc306b0026ef3343042700ee0000304240268f3343042300e800003042001d9f335303bf00590000303bc0208f334303bb00880000303b801a9f3353036300290000303600136f3312ff3602b600002ff350153edff2feb202ddf32f2feaf015d00002feac013000002fe7602b0f3112fe75012400002fe6a02a4f3112fe69028100002fe370101f31c2fe34027500002fe2b00f5f31c2fe28022e00002fda700aef3292fda40093edff2fda2009600002fd8a
        else
          0x15300003131e02d3f3383131d016af2cb3131a02ea00003131900ff00003127e027ff3383127d010af3373127a028a00003127900f300003126e0273f3383126d010af2cb3126a028a000031269027900003125700f9f2ff3125400f8f2cb31252025500003122700d5f2ff3122400c8f33731222024300003120f00c3f2ff3120c00c2f2cb3120a026ff33930e7700ef000030e74025df33930e6b00dd000030e6800e8f33830e420268000030e410262f33830e3f00e2000030e3c02b60000309b70136f337309b40048f337306be
      else
        if x < 216975 then
          0x152000034f8c0251f34f34f4300d1000034f4002a2f34d34f3f0122000034f3c0101000034b0a0281f34e34b09015f000034b0602dff30f34b050299000034a7b0119f33734a78027ff34d34a7502bcf34d3442f013c00003442c02eaf2d93442b016a00003442800e8f34d343be02680000343bd02c8f34c341bf01480000341bc02c5f34534177014500003417401830000326cb0003f304326c800d10000326420251f34332641012200003263e02a2f3413263d02a9000031f6f0129f30331f6c010d000031322028df33a31321
        else
          0x1daf35335903005a00003590001c2f353358eb00420000358e8004100003586a01c1f35235869005a00003570201daf3513570101a9f35035643002900003564002d3f34f355a701530000355a402ea0000355a3016af2de355a00123f3113552e02a300003552d012200003552a02a2f2de355290122f2de3552802c800003523f0148f34f3523c02bc000035233013cf34f35230014500003520602c5f34a35205010df339351c6028d0000351c500dc0000351c2025cf34f351c10281f34f34f930101000034f9002d2f34d34f8f
    else
      if x < 250893 then
        if x < 234601 then
          0x1da00003945f005af3613945c0299f358378c30119f358378c202990000378c101190000378c00113f358378be02930000378bd028df358378bb010d0000378b80279edac3783f00f9edab3783c00e80000378320268f33837831026200003782f00e200003782e0262f3383782d00e2f3383782c01d400003773f0054f3543773c00d6f3373731e025600003731d02990000369c30119f357369c00268f3343690300e800003690000590000368c201d9f357368c10285f3163654701050000365440278f3533654300f8000036540
        else
          0x2d3ee003d3ab0153edff3d3a8014800003d39e02c8f34f3d39d011900003d35e0299f3583d35d0119ee7e3ce5e0299ee7d3ce5d02d3f3293abff015300003abfc02d2f2f43abfb015200003abf80281f3643a513010100003a51002d2f3613a50f015200003a50c0251f3643a4c300d100003a4c002a2f3613a4bf012200003a4bc023a000039d3f00baf36339d3c00baf3623973e023a00003973d00a20000394a60222f361394a5021600003949b0096f36139498007200003947601f2f36139475006600003946a01e6f36139469
      else
        if x < 254576 then
          0x26ef3733e22700ee00003e2240285f3713e223010500003e220029000003e21f0110f36f3e21c0262f3733e20f00e200003e20c0279f3713e20b00f900003e20800caf3733e1ee024a00003e1ed024af36c3d5ef00ca00003d5ec01bbf36d3d577003b00003d57401eaf36c3d573006a00003d570018bf36d3d52f000b00003d52c0185f36d3d52b000500003d5280240f3693d4c700c000003d4c4029ff3683d4c3011f00003d4c00054f3693d43e01d400003d43d003cf3693d42e01bc00003d42d000cf3693d40e018c00003d40d
        else
          0x1b9f3793efd902a2f3763eed3012200003eed002adf29e3eecf012d00003eecc02a1f29e3eecb012100003eec8006a00003edc201eaf37a3edc10061f29e3ed8a01e100003ed89018bf36d3ecd3000b00003ecd00101eeed3e69e02dd00003e69b015df29a3e6980101f3693e61e028100003e61d00fdf29a3e61800f5f3693e60e027500003e60d00f1f29a3e6080240f3753e3c700c000003e3c4009cf3753e3a2021c00003e3a10054f3753e35a01d400003e359027bf3743e27700fb00003e27402aaf3733e273012a00003e270
  else
    if x < 290155 then
      if x < 275534 then
        if x < 258490 then
          0x2c8f37b3f1b9015f00003f1b602dff3793f1b5016af3773f1b202ea00003f1b1017500003f1ae02f5f29f3f1ad02aa00003f183012af37b3f180012400003f17e02a4f37b3f17d015100003f17a02d1f29f3f17902a100003f14b0121f29f3f14800ee00003f146026ef37b3f145010500003f1420285f3793f1410110f3773f13e029000003f13d00e200003f12a0262f37b3f12900f900003f1260279f3793f125024900003f0e300c9f3793f0e00054f3753efe201d400003efe1002200003efde01a2f37b3efdd003900003efda
        else
          0x24a00004344d00c9f38a41a960249000041a9500c3f38a41a920243000041a9101bc00004198f003cf37f4198c018c00004194f000cf37f4194c018600004194b0006f37f4194800f5f38b4160a027500004160900f800004158e0278f3884158d01bbf38b4150f003b00004150c01b800004148f0038f3884148c003c00004014e01bcf37f4014d0185f37e4008b0005000040088003900004007601b9f37d400750122eefd3ffe800cb00003ff4e024bf3743ff4d00a9f2a03f2780091f2a03f2680061f2a03f248014800003f1ba
      else
        if x < 288530 then
          0x1eaf37a4671100470000466d601c7f38b466d500380000466d201b8f39a466d100410000466ce01c1f38b466cd00320000466ca01b2f39a466c9003d0000466c601bdf2be466c5003b0000466c201bbf38b466c100c00000440460240f39744045016500004404202e5f39444041017000004403e02f0f3924403d021c000044003009cf3974400001ec000043fb3006cf39743fb001e1000043e6b0061f2b243e6800cb0000434b6024bf391434b5012af373434b202aa0000434b10272f38f4348b00f200004348800caf3734344e
        else
          0x121ec9246d680158000046b2602d8f39b46b250151f2bf46b1a02d1000046b1902aa000046ad3012a000046ad202aaf37b46ad1012af37b46ad000f8000046aa60278f39b46aa50271f2bf46a9b00f1f2bf46a9a0271000046a9900f1000046a98024a000046a5300caf37b46a50018c0000468db000cf396468d8018a0000468d7000af37b468d401520000468a202d2f39a468a1015d00004689e02ddf2be4689d013600004686602b6f37a46865012800004686202a8f39a46861021100004675b0091f2be46758006a000046712
    else
      if x < 339317 then
        if x < 311593 then
          0x1a3f3a54c083002300004c08000fb00004a7ee027bf3af4a7ed015900004a7ea02d9f3734a7e9015100004a7e602d1f3a74a7e50279f3ad4a74d028900004a74b0109f3a74a74800e2f3ad4a096026200004a0950136f3a74923602b60000492350006000048d4e0186f39d48d4d0003f36c48d4a0183000048d490158ef874832e02d8ef884832d0152ef884832800a9eca1479fa0165000046dc602e5f39c46dc50170ef6c46dc202f0ef6b46dc10151ec9146d9a02d1ec9246d9902a9000046d830129f39c46d8002a1ec9146d6b
        else
          0x278f02a514bf00f8f029514bc024400005148b0244f3a75148900c4f3a751488010df3c950b32028d000050b3100dc000050a72025cf3a450a7101cdf3c950a33004df3c950a3201cd000050a31004d000050a3001d00000509a70050f3c8509a401ca0000509a3004af3c8509a0001c000050972019cf3a450971001cf3a450970003600004e4da01b6f3bf4e4d9013c00004c52e02bcf3b84c52d016900004c52a02e9f2d54c52902baf3b34c273013a00004c27002c5f2d44c26f014500004c26c0079f2d44c12a01f900004c129
      else
        if x < 357379 then
          0xe200005740002f0f3d457247017000005724400a9f2f6570fa02290000570f9024bf08d56da300cbf08e56da002aa000056d9f012af3b656d9c02a9000056d9b0129f39b56d9800fbf02956d4800f9000056d460279f39b56d450041f3c45547201c10000554710240f3d3545c700c00000545c402f0f3cf545c301700000545c00091f2ec5442a021100005442900c0000053fc60240f3d253fc50170000053fc202f0f3cd53fc10204000053f630084f3d253f6001f9000053e0b0079f2ea53e0800e2000052d760262f3ad52d75
        else
          0xd6f3e359e7c0248000059e4f00c8f36f59e4c01070000595160287f3df59515013600005951202b6f3de5951100d70000594d60257f3df594d500c50000594ca0245f3df594c9024400005949b00c4f3de594980010f3db58cfa0190000058cf9011f000058cc6029ff3d958cc50170000058cc202f0f3d858cc10175000058cbe02f5f3d658cbd0175f3d658cbc0272000058bcf00f2f36958bcc0271000058bcb00f1f2fa58bc800b4f3d6587be02340000587bd010d0000586d2028df3cc586d10109f2f7574380262f3b857403

private def productPage3 (x : Nat) : Nat :=
  if x < 419497 then
    if x < 378732 then
      0x2a100005c76b012100005c76a02a1f30b5c7690121f30b5c76800d700005c6de0257f3df5c6dd02cef3ec5bd47014e00005bd4402e5f3ea5bd43016500005bd4000c8f3775bc52024800005bc51012d00005ba5602adf3075ba5501f6f3eb5b957007600005b954011f00005aec6029ff3e85aec5011ff3e85aec4017000005aec202f0f3e75aec1027b00005adeb00fbf3d65ade8027800005ade700f8f3755ade4011f000059f46029ff3e459f45014e000059f4202cef3e359f410165000059f3e02e5f3e159f3d0256000059e7f
    else
      if x < 408602 then
        0x2aa000063c190128f39763c1602a8000063c150240f40662ec700c0000062ec402e5f40362ec30165000062ec0006df31f62cf601ed000062cf500fb000061a96027bf40261a950158000061a9202d8f38f61a91009cf3f3607c6021c0000607c5003b0000607c201bbf400607c1025500005fea700d5f3fd5fea4024f00005fea300cff3fd5fea0004700005f91e01c7f3fe5f91d004100005f91a01c1f3fe5f9190136f0f45d21e02b6f0f35d21d0136f0f35d21c02b6f3ee5c79f013600005c79c02ad00005c76f012df30b5c76c
      else
        0x2b6f3ee6667f013600006667c02b0f3ee6667b013000006667802adf32f66677012d00006667400fbf40066632027b0000666310165000065cc602e5f40965cc502d9f17665a3b0159f17565a3802f0f39b65a370170000065a3402d8f39b65a230158000065a2000fdf32d659a6027d0000659a50278f39b659a300f80000659a0021d000065667009df32c65664007600006562601f6f3eb6562502cef40863cc7014ef40863cc6014e000063cc402e5f40763cc30165000063cc002f0f40663cbf0170000063cbc012af3e863c1a
  else
    if x < 448070 then
      0x2cef4256d645026000006d57300e0f3b46d5700159f41e6b42e02d900006b42d017000006b42a02f0f3af6b429016900006b42602e9f4196b425011f00006a7c6029ff41d6a7c5016500006a7c202e5f41b6a7c10175f4166a7bc028500006a6bf0105f3e36a6bc027d00006a6bb00fdf4166a6b8029ff41c6a0c7011f00006a0c402cef41b6a0c3014e00006a0c0025df4186926b00dd00006926801ea000068d6f006af41668d6c01aff41468767002f000068764015df32f666ae02dd0000666ad0151f32f666aa02d10000666a9
    else
      if x < 477972 then
        0x11f000073ec6029ff43673ec50290000073e270110f3cb73e24028a000073e23010af3cb73e2002990000732c30119f435732c0028d0000732bb010df435732b800caf41773216024a00007321500c9f127732120249f128732110268000072d3300e8f41672d300250000072d1b00d0f41672d18011f00006e3e6029ff4186e3e500eef4276e3e2026e00006e3e101ea00006dd6f006af4266dd6c011ff4266dd4602e5f4256dd43016500006dd400107f4166dc56028700006dc550105f3ec6dc52028500006dc51014e00006d646
      else
        0xfffff02e9000077ac30169f36777ac002e5f18377abf0165f18477abc02c2000077a9b0142f42777a980293000077a5b0113f43577a58028d000077a57010df43577a540289000077a530109f36777a50012af426777fa02aa0000777f90128f08e777f4011ff24f777e6029ff250777e50287f24f777c70175eebd775c60110f3d5772c202900000772c10235000076f8700b5f36576f840240f439752c700c00000752c4009df35c75136021d00007513500c0000074cc60240f43874cc50205000074b170085f35a74b14

private def productPage (x : Nat) : Nat :=
  if x < 195978 then
    if x < 114771 then
      productPage0 x
    else
      productPage1 x
  else
    if x < 368255 then
      productPage2 x
    else
      productPage3 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1d86984278ec1cc130c76086097e3afe302d91d7d981688ebe0c0b3875ea605883aef300c61d76180620eba4c02e875cc601703ae02f2351d6e979168eb68bc8a475ae5e4423ad12f1371d67178998eb2cbc4a875905e2503ac22ed921d5f976c40ead8bb5b875665dac83aaa2e8c91d53974608ea84ba148753c5d0903a9b2e8441d4a9741b8ea48ba0cc751e5d0563a8c2e8271d431738b0ea0cb9c5075005ce143a7d2e7081d3b972470e9d0b923074d65c90a3a682e47d1d2f970438e970b820c74ac5bb6c3a532ddb41d2516ed68e91cb76ac74885bb4e3a412dda5
        else
          0x1df11a3cf8ef70cf47477b267a2a3bd3330121de8198080ef34cc01c7794660063bc432fb21de0997d80eef8cbe98777665f483bb532abd1dd91955a8eebccaab4775264f7a3ba6327b51dd0192330ee74c9190772863c863b9131e401dc598eeb8ee20c774c770a63b963b8231dc71dbe18ecf0ede4c765076ec63b243b7331d881db398d660ed90c6b2876c2635903b5e31ac61dad98d618ed60c6b0476aa6357e3b5231abb1da798d5c8ed00c6ad4767a6355a3b3731aab1d98989a58ecb8c4d1c764a615a63b2230ad11d8f985648ec64c2358762c611a83b1030853
      else
        if x < 3 then
          0x1e589d9f78f2b8ecfac794a75d4a3ca23ae9d1e4c9c6050f258e30207926717fc3c9038bfc1e451c2998f21ce14bc790870a4c3c81385241e3d9b93a8f1e0dc9b478e46e1ba3c6f370d51e361b8688f1a4dc32478c66ddfc3c6036ef41e2b9b7130f150db874789c6d9443c4b36ca01e241b64b0f114db250787e6d4b43c3c36a501e1b1b3038f0ccd980c78546a5d23c27352e11e109a7a10f078d3ce0783069dc23c1534ed91e079a6d98f030d36bc781269b4c3c0634da41e001a6618eff4d32fc77f46996e3bf734cb31df89a63f0efb8d31d077d6698e43be834c68
        else
          0x1ec9217fd0f63d0bfc07b1285fc23d8642fd91ebd216f38f5dd0b7907ae2844d23d6b3fd071eb41fe7b0f594ff3d07abe7f9da3d5c3fce51eac9fe6e8f54cf83587aa07c1a83d4d3e0ca1ea51f0640f504f75547a7c7baa23d3b3dd4d1e991ee990f4bcf74c07a587ba503d293dd261e931ee8e0f480f694c7a3a7b49e3d143d9dd1e889ecea8f438f67447a167b3923d083d9c61e829ecde0f3f0f664879f27b3203cf63d9861e799ecc20f3b4f58d879d47ac583ce73d6251e721eb0f0f384f585079b67ac243cd83d6081e649e4070f318f20107986790043cc03c7f8
    else
      if x < 6 then
        if x < 5 then
          0x1f4721b388fa2d0d9a47d0a86c9a3e82436451f3e21b208f9e50d8e47c74868043e37433f81f18a19b18f8b90cd7c7c56866ac3e28433541f0fa19a70f8710cd2c7c328668e3e16433441f08219a10f8350cce07c0e864a43e04432481f00a19230f7f90c8f07bf6864743df8432301ef9218f30f7bd0c7707bd8863b43de9431d01ef1a18e70f7810c7107bba863843dda431b81eea218870f7450c4107b96862043dc8430f81ee1218570f6fd0c2907b78861443db9430981ed9a184b0f6c10c2307b5a861143daa430801ed0a18270f6790c12c7b368608e3d9843044
        else
          0x1fb7a2e710fdb1173607ecc8b4e43f6345a681faea2cf50fd69167a07ea88b3c43f51459d81fa5a2b8f0fd2115c507e8a8ae243f42457081f9e229ef0fce514f707e668a48c3f30452441f96a291d0fca9148e07e42871343f1e438971f8da1c498fc610e2407e1e870ec3f0c4386c1f8021c290fbf50e13c7df4870963ef7438481f78a1c170fbb90e0907dca870143ee2438001f6e21bf30fb650df707da686f843ed0437b81f6521bbb8fb1d0ddcc7d8286eac3ebe4374c1f5aa1b990fac90dca07d5886d8c3ea9436bc1f5021b4f8fa750da6c7d2e86cfa3e9443675
      else
        if x < 7 then
          0x2023a330c101111983880828cc18403b46602201c23300100d5197d880648cbe8402c465ed2014a32f290081194b4803a8ca54401a46528200ba32921004519188801c8c8b04005463a22001231d08fffd18e807ff88c7303ff3463051ff82317e8ffa918be47fce8c5e23fd54625e1fe92312a0ff3d189487f988c4903fc3461f21fe0230f78fef5187ac7f748c3d03fb44616a1fd8a30b40fead185787f508c2b83f9f460721fce230340fe5917f687f208be723f8d45f311fc522f970fe1d17c907f088be443f8145f181fbda2e7c8fde1173c47eea8b9dc3f7245ce4
        else
          0x2089a3f61904411fafc821a8fd7c410747eb22080a3f57103f91fa9081ea8fbdc40f247deb2077a3ef3903b11f79081cc8fa5440e347d28206ea3e8f103691f47081a88f77c40ce47ba22065a3dcc102e51a288816c8d14040b346897205823449902b51a22881548d11040a74687e20522343e1027919f2881368cf904098467bf204aa33dd9023d19ab481188cd484089466a220432334c10201199b880fa8ccd8407a46662203ba3330101d11995880e28cca8406b4664a20342332410195198f880c48cc78405c46632202ca3318101591989880a68cc48404a4661a
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x20fd2576a107dd2bb4883e895d9041eb4aea220f42574c107952ba5883c495d1841dc4ae6f20eca57359074d2b6c883a095b5041cd4ada620e5256ce107112b5f8838295af641bb4ac8620dc2563e106d52b1e88364958e041af4ac6e20d625632106992aa6883469552041a04aa8d20cea5542906512a7bc8322953d6418b4a6c120c42535c905d923c8482e691e32416d48e6c20b224711105852388082b691c2c415848e1420a4a45859051922c1c8286915fc414048afc209d2454f904dd22a6c82629005a412e480252092a40109048920078823e90038411c48019
        else
          0x21662982c90b194c0008580a5fe442bd52ff0215d297f310add4bf90855ca5fba42ab52fda2154297ec10a954bf54853ea5f9c429c52fcc2149a977090a414bb78851aa5db8428a52ed92140a96f8909f94b7b884f6a5bd8427852de92137a95d8909b14aeb884d2a5758426652ba9213029500109694a74884aea539042515281e21272940e1092d4a0488490a5020423f52642211e29320108e5498e08466a485c42305242c2115272531089d3927c84489c936421e4e32e210da7192108552e25884249711e420f4b88b2104a5ba3108192dcfc840696e7641fd4aede
      else
        if x < 11 then
          0x21ebaa2be10f51515e487a2a8ae243cb5435b21e42a1ab90f1550d388784a869843bc5434621dcaa19e10ecd504188760a81f843aa540fa21d3aa07810e8550118873ca8078439253aa521c7a9d4e10e254ea04870ca74f2437453a7121b729d2290dad4e8f486caa745a436253a2521ae29d1090d654e864868ea73824344539b92191a9c7f10c814e3f08634a70804314535db2188a9aeb90c394d7388616a6b98430553572218129ab410bf14c60485f2a62f242f35315a2178298ac10b9d4c54485c8a629c42e15314c216f298a490b554c18485a4a60bc42cf5305c
        else
          0x224a2e2e41123970d4c8916b869e44885c3472242ae1a19120970ce888feb867044795c30b223b2e183911cd70bfc88e0b85f6446a5b9f22233adcf8111916e79c88c2b73c6445e5b9da222dadcec111556d1a888a4b68d0444f5b45f22262da2d911196c1388886b6088443d5b042221d2d81c110d16a2f88862b5178442b5a1ba22142d0d811095686b88844b4348441c55425220caaa0e1104152dac881aa96ce440a54b5e2203aa5ae1101152d6887fca96a643fb54b4f21fc2a5a310fd552d1087dea8dd643ec546e721f4aa36f10f9951b6c87baa8b0c43da54584
    else
      if x < 14 then
        if x < 13 then
          0x22bdaebb8915e175da48ae4babfc456f5d5f422b62eaf9115a5757a08abababcc455a5d5e322abaeaef91551757708a96babb445485d5d722a2aeae991509757408a72bab9c45365d5c42299aeae1114c1756e08a4ebab6c45245d5ac2290aead511479756808a30bab2445155d58822862ea07114257503089f4ba4d644f75d2672278ae7fd113b973fe089d6b9fdc44e85cfec226e2e7f29136573f8889acb9fc044d35cfdd2266ae7eb1132973f508988b9cb444c15ce50225dae6cd112e1736408964b999c44af5ccc42251ae3d29128171e708934b8bb844975c5d2
        else
          0x2332b0f821198987be48cbec3de2464d61e2d232530f129190586e988c7cc3746463b61b9f231c30dce118bd86e688c58c372e462961b93231330dc81188186d788c3ac36a8461460f8a2308b07c41182d83df88c10c1ef845f660ca522f9b0651117c1832808bdac193a45e76006622f230032117797fe088bb6bff0045d85ff7722eaaffb9917317fc688b92bfe2e45c65ff1322e1aff88116f57f5a48b74bfac245ab5fd2622d2afe35116897f1a08b3ebf8be459c5fc5b22cb2ec191164d760a08b20bb04a458d5d81d22c52ec0d1161d760408b02baefc457e5d774
      else
        if x < 15 then
          0x23a1b903e11ce9c6f488e6ee3790473171b3f239738d9d91ca1c64088e4ae31f0471f714ba238e38a5c11c59c52b88e26e29584710714ab238538a2891c1dc51248e02e27dc46fe713ec237c389b691bd5c4d948de4e26c246ef713592374b88c091b99c45e48dc0e193c46dd70c9c236d3864911b5dc32408da2e18dc46ce70c6c2364385bf11b15c2df08d7ee12fa46bc70975235b3841511acdc20a08d60e103e46ad7081b2353b83df11a91c1ef08d3cceafe469b6757b234ab3aa911a499d5208d1ecea8c468c6753c2343337c111a0d9bde08cdcc3fa2466b61fc9
        else
          0x244539e6a12205cf34890fce799e487b73ccb243c39e64121b1cea1490d2e74fa486673a7a2431b9d3812169ce3b490aee71d44854738e82428b9c7292121c94e8908ae4a6e483f7252f241e39295920d9c946c9060e4a1c482d725042410b928192079c94089036e49fe4818724fb240ab927c1203dc92dc9018e49664803724a324003924f91ff5c926c8feee48f647f47247723f5b923911fa1c91bc8fcae48d647e27246823ecb922d91f59c915c8fa6e48a647cd7244b23e53922391f11c90fc8f82e487647b8723e223dab91ef91ec9c8f6c8f5ee47b047467207e

private def refPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x24a9bbef712541df790928ee9d74494474eb024a0ba757124f9d3ab09276e9d48493574d1324993a687924bdd341c9258e9a064926745f22491ba2f812475d16a89234e8b504914744d52488ba26692421cf618920ae7af848ff73d7a247e39eb8123cdcf58891e0e7abe48ed73d5b247539eac12391cf55891c2e7a9848de73d4a246db9ea012355cf4f891a4e7a6848cf73d32246639e9412319cf4989186e7a3848c073d1a245eb9e88122ddcf4389168e7a0848b173d02245739e7c122a1cf3cc914ae79de489f73ce7244e39e719224dcf3789120e79b6488d73cd7
        else
          0x250b3d4211284dea0e0941af4e5a4a0a7a7252503bd39112811e9c6093fcf4d0449fb7a68024fabd32f127c9e997093d8f408c49e97a04424f33d01d1278de80e093baf3f9c49da79fcc24ebbcfe112751e7f00939cf12d449cb7896024e43c4af12715e25509384f12a449bf7894824dcbc497126d9e24909360f106449ad7882824d53c4131269de20709342f0f56499e787a724cc3c36f92655e1b6c931ef09b4498c784d824c1bc11912601e08a092faf044c497a7821c24ba3c0d7125c5e069092d6f020c4968780fc24b13bf391257ddf9a092b8efccc495977e5c
      else
        if x < 19 then
          0x25803ef7692bddf7ba495e8fbdc24ae87dbde2572bedea12b7df6f4895b8fb7904ad37cfaa25683e7d412b29f3e78958ef9f384ac17ce5a255f3e72c12ae1f3938956af9c984aa67cc1b2551be60b92a75eb3f89534f59e84a977acf2254a3d67412a39eb2489516f59104a857aa4e25413d526129d9ea5a894e6f52d04a6a7a9322533bd49412991ea49894c2f52384a5b7a8f6252c3d47612955ea3a894a4f51c04a4c7a8c62524bd45e1290dea2dc9480f51664a3d7a8ab251d3d453928c5ea288945cf513e4a2b7a89e25143d44d92895ea260943ef50964a1c7a847
        else
          0x25f2416cc92f7a0b31497b70597a4bd27fcf225e7bfe7812f19ff3a49786ff9cc4bc07fce425debfe7092ed1ff3449762ff99c4bae7fccc25d5bfe6492e89fef4c973eff79e4b9c7fbce25c9bfde412e41fef18971aff7884b877fbbd25c23fdda92dbdfed1896d8ff6864b697fb3f25b33fd9e12d81fece896baff6604b547fb2e25a8bfd9592d39fec9c9696ff6484b457fb2225a13fd8c12cf1fe94c9672ff49e4b367fa462599bfd2212cb5fe8ec9654ff46e4b277fa2e25923fd1612c79fe16c9636ff0ae4b157df9225893efc492c31f7d189612fbe884b037def5
    else
      if x < 22 then
        if x < 21 then
          0x2656c6a7b132aa353b099431a9a24c9e8d4ce264dc6a661326235324991f1a65c4c8c8d3242643467791320e33bc098fb142c84c7a8a159263bc50a8931c62846898dd142304c688a10e2632c50861317e209b898b9104ce4c59882632629c40ff13142207d0989b103e44c4a881e826224406f13106203509877101a44c38880c8261942a23130be1511098590a8744c29854382611c29e71308214f30983b0a7844c1a853c0260a41a5f130460d2d098170688c4c088343c2602c1a1d1300a0d0c097ff0685c4bfc8342425fb4189592fce0c49c97db05ce44bea82e70
        else
          0x26c4486301360a42cf89aff216684d7c90b3226bcc8594135ce428a89ae1214404d648fda226b0c7ecf9356e3f0609aab1f81c4d528fc0426a647db1135263ed809a871f67c4d408fb3c269d47d52934de3ea749a631f5024d2e8fa79269447c7a934963e3b49a451f1d04d1c8f89e268cc7c4e1344e379589a211bc984d0d8de4a268546f2013406376ac99fd1bb4e4cf88db31267ac6d94933ca36c9899df1b6384ce98daaa267346d5413382366e899bb1b3704cd78d6bc2668c6b3b1333a359b0998b1ab3c4cc28d594265e46ab5932e63559c996d1aabc4cb38d55c
      else
        if x < 23 then
          0x2728cb9631393a5cb109c972e5744e48972b827214af26938fe579149c73272cc4e36939642719c9cad138c24e5609c5b2729e4e2a9394b271249bbd138864dde09c3d26ede4e1b9376b270ac9ba51384a4dd209c1f26e7e4e0c9373b270349b829380e4dbf49c0126df04dfa9367526fbc9b36937d24d9a09bdd26c5a4deb9362526f449b101378a4ad989bbf256b84dd992b4226eb4959c137424ab1c9b9b255864dc792abe26e24955a136e2474949b6b23a384dac9143c26d4c8a189369a450a49b41228484d9d9141926cd48a0893652431d89b23218d84d8b90c6a
        else
          0x278bd016013c3a803d89e17401d84f08a00e92782d007093bf27fe2c9df33ff0e4ef69ff7e2779cffbe13bc27fde89dd53ed7a4ee79f6b52770cfb4c93b7a7da449db13ec244ed59f6102767cfaa993b327d53c9d933ea8c4ec69f54427604f75d13af67bac09d753dd5c4eb79eea42758cf6e513aba7b7009d573db7c4ea89edb427514f08f13a7e784709d393c2244e999e1102749cefb893a4277da49d1b3bec24e879cc8e27424e64213a06732089cfd398f04e789cb3b273ace59d139ca72cdc9cd938a7c4e699c5342731ce23313982711709cb52e8c24e5797459
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x2809d5ef814036af744a01557b925004abd622800d5eb013feeaf4f89ff157a784ff2abd1d27f7d5e8a93f6a9a9289faf4d48e4fd4a6a4327e8d352013f2e9a8ec9f914d46e4fc2a6a3227dfd351413ece9a2f49f614d16a4faaa689627d3d344a13e7a9a2349f374d1144f98a688827cad344293e3e996f49f194cb6a4f83a595b27c052cab93dde8f5249ee947a824f6ea3b0a27b5d1d8013d968e9189ec5474884f56a2fd627a9d17e613d428bf289e9b45f804f47a0b0a27a25058013cfa82b089e77415704f35a093e27995049e13c8e814189e4140a084f1aa02ca
        else
          0x287d5d30c143d2e972ca1e374b8e50ebb81ce28745c0e21438ae0198a1bf700b850dcb805a286cdc0281434edfe38a1a16ff0850cab7f822863dbfbc142eedf958a1716fc9850b5b7e4a28595bf20142b2df2eca1536f96e50a3b7c8b28505be439426adf0aca12f6f84e5079b7b01283b5bd7c941c2deb68a0db6f5b05067b7a1a28325bd0c1417adac68a0b76d6305055b03fe2829581fa1413ec0fc8a099607d05046aef3a2821d779814102bbcb8a07b5de485037aee4a281a57720140c6bb8f8a05d5dc685028ad7bd2812d6bda9407eb16eca03958b6e5016abdf2
      else
        if x < 27 then
          0x28ef5e9549476ef4a84a3ab79f4e51d2bcfa328e7de7cd14732f3e60a39379f1c51c6bcf8c28e05e63d146f6f31c0a375798dc51b7bcc6428d8de631146baf3160a3517928c51a5bc94428cfde44f94672f226ca32d78cf45193bc67028c6dd9ee1462aecf44a30f767925181bb25b28bf5d92b945eeec928a2eb764565172bb22728b7dd90d1458eead58a2c175698515abaae728abdd57194546ea83ca29d754165127ba76628925d3ae14486e9d68a23d74ea05118ba676288add3361444ae99a8a21f74cc0510cba65d2884dd32a9440ee98b8a20174c4850fdba622
        else
          0x2959e25f094ac312f64a5558843e52a7c421b2950e205514a7b102a0a53187e5c5295c3f242947e1ed694a330f694a4fb807d4527ac03e8293a600d1149c700660a4d7802c45268c0160292fdffdd14966ff7a8a4ad7fbd05250bd76a29255eb9d14912f5b68a47d7aa5c523bbd52c291c5ea91148d6f5480a4657aa2e522fbd51329165ea85148a6f5420a4477a9125220bd481290d5ea3d1485ef51e0a4297a8dc5211bd46c2905de9f094822f4f64a4057a7a451ffbd3d028fe5e9e3147e6f4f10a3ed7a77651f3bd3b728f6de9bf147aaf4df0a3cf7a6e451e4bd370
    else
      if x < 30 then
        if x < 29 then
          0x29c5e9c9914e234e4c0a70ba724c5382d392429be69b0894de74d824a6e7a6a6c5370d353429b569a4114d9f4d200a6c9a68ec5361d347429ade9a3514d634d1a0a6aba68bc5352d345c29a7e9a2914d334d140a68da688c5343d34442998e606914cbb30340a6579818c5328cc0c42992e605d14c8b302e0a639980125319cc0012989e5f8c94c432fc44a615976825307cbb392980e4f1114bfb27880a5f793c2e52f8c9e13297964ed114bbf27660a5d3939d652e6c9ce72970627e194b7713efca5af89f6e52d4c4fb32962e265694b0b13294a579897da52b9c4be5
        else
          0x2a2eefaec9515f7870ca8a9bc3845451de1bf2a25edb51151236da7ca87fb4fd4543cda7e82a1ced3ef950db69f6ca861b1314542dd89882a13ec4bd150875b7c0a837a92a45418d49502a0aea4a31504b52510a819a919e5409d48cb2a01ea4449500352204a7f5a908453f7d483829f8ea0b914fbb505c0a7d1a829e53e5d414b29ee6a03c94f67501d8a7ada80e853d3d407129e6e9ff914f2b4ffc0a783a7fa453bed3fcf29dde9fe594ee34ff20a765a7df253afd3ef129d4e9d4894e9b4ea24a747a750a53a0d3a7d29cd69cf314e5f4e790a729a73b45391d39d8
      else
        if x < 31 then
          0x2aa0fdf14954fbef884aa71f74425535fba192a97fc431154b3e2180aa4de7c7c5523f3e342a88f9ed09543bcf674aa17e7b3254fff21972a7e790c9953dbc7d58a9e7e3ea854eaf1e9a2a73f8f4b95393c7a4ca9c3e3d2054dbf1cf52a6c78e769534bc73a4a99fe39c254bdf1c562a5d78e29952dfc7148a963d5d1c54aeeae8c2a54727c51529793e20a945c9efc549fe4f7c2a4cf23ad1525b91d40a927c8e9c5490e47442a45721bf9521f90deca903c8314547ee41802a3c6fbe5151d77df20a8e5bef7c546fdf7bc2a366fbd9151a77dec0a8c7bebd25460df5e1
        else
          0x2b1305f2e158802f744ac3a17b9256110a6ef2b07053759580829948abfe14ca055fc0a6462afc85322157d8298e8abe614c7055f00a6362af5051b69579c28d94abc8146c255e10a3592aed84b9d1576025cdcaba4128ec55cf094742ae482e551570c17028ab800b80055ba056d62adb82b66156c414bbcab5c0a5d655a8048ea2ad2824701568812374ab3e091aa559c048d12acc824649564c11f68ab2008fa4558d047d02ab8ffeab955bbff54caad1fa2ac5565fd14c2ab17e8a51557ff4500aab3f98fe5556fcc7b2aa87dfa915537efd40aa95f7e8c5547fbf44

private def refPage2 (x : Nat) : Nat :=
  if x < 34 then
    if x < 33 then
      0x2b790bb2c15bbc5d958adcc2adbc56e3156d42b6e8ab2695b6855914ad9c2ac8256cb1563e2b640ab1e15b14558e4ad7e2a93456bc154982b5b09beb15acc4df30ad6026f9456ad137c02b5389a7b95a904d3ccad3c25e04569b12f002b4a8960315a484aff0ad12218a4568610c502b418862715a0043118acfa218885677109c12b3a084dc959c4426d4acdc2135a56680ddd22b3286ee81598837718acbe1bb88565c0ddba2b2c86edc1594c36df4aca01b6ea564a0daed2b2386d72959042fd08ac7c17e80563b0bf362b1c05f9a158c82fa08ac5e17d0056290be5e
    else
      0x2beb1875895f4cc3aa4afa061d4c57cd30e9c2be21873515f04c3980af76619e657b830cef2bd91867515ebcc3380af526066a57a63032d2bd01813915e74c09c0af2856cac57912b6542bc715b2615e2cad928af1056c8057852b63e2bc115b1a15df0ad13caef25689657762b4432bb995a1f95db4a3158aed451898576728c4a2bb21462015d78a1b8caeb650dbe575524fc22ba9127e015d3c93ed8ae9849f68573d217532b9d10ba795cdc85d18ae6842e88572b1fbf52b940fdf695c7c7efa4ae383f7c257101eb5a2b868f5ac15c1c7ad38ae083d69856f51765a
  else
    if x < 35 then
      0x2c4fa4be0162652540cb12c929fe5893494f72c4824a799622920b48b10e905a05881480592c3f24028961e10722cb0ea8390e587241c7e2c37a0e3e161b1071c8b0d2838e058633f7522c301fba816174fdd18b0b47ee8858573f7362c289fa1e96138fd0d4b0967e86258483f4292c211f12b160fcf8930b0787c49458393e2402c199dba1160c0edce0b0547509a58273a8442c0f1cb1b1606ce58b0b02466816580f334072c04999ff96018ccfecb000666fc57fd333742bfb999b915fd0ccda0afe2666cc57ee3335c2bf41994b95f94cca4cafbe62ca457dc31650
    else
      if x < 36 then
        0x2cc1b377e966019bbe4b2facdde25977667ef2cba333f5965c599f78b2d6ccf645968667b02cb1333ab9657198550b2accb08e5953658432ca6b274a9652993a34b288bf0ac59415f84c2c9daf9d1964e17ce7cb264bcca4592f5e6502c94af0a296499784f4b240b78a4591d5bc502c8badd3a964516e9b4b21cb74d2590b5ba612c82acc249640966104b1f8b306258f9598292c76acb21963a9658fcb1ceb2c6e58e4596332c6c2c3cc9635561e44b19eb0ea258cc587492c60255d9162f52aec0b1749574e58b74aba32c58a4c26962b926110b14a92fa858a2497ca
      else
        0x59aa670492cd3b3820966859c0f8b33cce068599866fd12ccab37e49663d9bc44b318cde12598666f05

private def refPage (x : Nat) : Nat :=
  if x < 16 then
    refPage0 x
  else
    if x < 32 then
      refPage1 x
    else
      refPage2 x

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

def db : Database := MinorProducts.database 62524 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1737).map item

theorem count : rows.length = 1737 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 2,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4971,[(62604,false)]) ∧
    item 1 = (4972,[(62605,false),(60504,true)]) ∧
    item 20 = (5001,[(63510,true),(60516,false),(62121,false)]) ∧
    item 76 = (5083,[(68117,false),(62103,true)]) ∧
    item 188 = (5250,[(91464,false),(2,true)]) ∧
    item 1736 = (7651,[(490179,false)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62524 by omega),
    MinorLinks.extend,MinorDictionary1041.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62524 := by
    by_contra! h
    rw [MinorDictionary1041.outside _ (Or.inr (show 62522 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1041

-- cert31 section ProductTrace1041
-- Generated by generate.py from 1041 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1041

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4969. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1041
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1041 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1bcc054014c0521bc805101406f1013c04e1bc06ef013404c1bb804b012804901206ed011c04601140441bb06eb1ba80430108041010003f00f803d00f003b1ba46e81b9c6e600e80391b940381b9003700d86e31b8803500d00331b8403200c46e000c002f1b7c02e00b46de00b002b00a80291b74028009c02600946dc009002300880211b6c020007c01e00746da007001b1b646d800680191b5c6d600600171b5401600540141b50013004801100406d3003c00e003400c1b4800b00286d11b4000900206cf1b3800700186cd00140041b306cb000c00200040001b286c9
        else
          0x1c7071b02ac0aa02a40a8029c71a02980a51c6471802900a302880a1028009f1c5c716027809d027009b1c5409a0264098025c0961c5009502507131c487111c400930248091024070f1c3870d1c3008f023870b1c2808d02307091c2008b02280890220707021c08602140841c180830208705020408001fc07e1c1007d01f07031c0807b01e870101e407801dc0761c0007501d06ff01cc0721bf86fd01c40701bf006f01b86fb01b406c1be806b01a806901a06f9019c06601940641be0063018806101806f7017c6f6017805d1bd405c016c05a01646f401600570158055
      else
        if x < 3 then
          0x1d400f703d874f03d40f41d3874d03cc0f21d300f103c074b03bc0ee1d280ed03b074903ac0ea1d207471d187451d107431d087411d0073f1cf873d1cf073b1ce87391ce07371cd873503a40e81cd00e703980e503907331cc80e303880e10380731037c0de1cc00dd03700db03680d9036072f035c0d603540d41cb80d303480d1034072d033c0ce1cb00cd033072b032c0ca03240c81ca80c703180c503107291ca00c303080c1030072702fc0be1c980bd02f07251c9072302ec0ba1c880b91c840b802dc0b61c800b502d00b31c7c0b202c40b002bc71e1c740ae02b40ac
        else
          0x52c14a052477c05201471dec77a051814505101431de414205047781ddc14004fc13e04f47761dd413c04ec77404e81391dcc7721dc47701dbc13804dc13604d476e1db413404cc13204c476c04c012f1dac12e04b476a1da412c04ac76804a876704a4128049c12604941241d981230488121048011f0478765047411c1d9011b046876304641181d8811704581150450761044c1121d80111044010f043875f1d7810d043010b042875d1d70109042075b1d68759041c10604141041d6010304087571d58101040075503fc0fe1d500fd03f075303ec0fa1d480f903e0751
    else
      if x < 6 then
        if x < 5 then
          0x67c19e067419c066c7a8066819906601971e9c7a606581951e94194064c7a41e8c7a21e847a006481911e7c1901e7879d063c18e1e7018d063079b1e687991e6018b06281890620797061c1861e5818506107951e50183060818106007931e4817f05f817d1e4417c1e4017b05e878f1e3817905e017705d878d05d41741e3017305c878b05c478a05c016f1e247881e1c7861e1416e05b416c05ac16a05a4168059c784059816505901631e0c1620584160057c782057815d057015b05681591e04158055c1560554780055015305481511dfc77e054014f053814d1df414c
        else
          0x1f507d31f487d11f407cf1f381f307c87cd07c47cc07c01ef07b81ed1f2c1ec07ac7ca07a81e91f241e8079c7c81f1c1e607941e4078c7c61f141e207841e0077c7c407787c307741dc076c1da1f087c107641d8075c1d61f001d507507bf1ef81d307481d107407bd1ef01cf07381cd07307bb1ee81cb07281c907207b9071c7b807181c51edc1c4070c1c207047b61ed41c006fc1be1ed01bd06f07b306ec1ba06e47b206e01b71ec41b606d41b41ec01b306c81b11ebc1b006bc1ae06b47ae1eb41ac06ac1aa06a47ac06a01a71eac1a606941a4068c7aa06881a11ea41a0
      else
        if x < 7 then
          0x918801091424420007ff1ff824309087fd090424008fc7fc08f823d08f023b08e82391fec23808dc23608d47fa08d023308c823108c022f1fe422e08b422c08ac7f808a82291fdc228089c7f608982251fd4224088c22208847f4088021f1fcc7f2087821d087021b08687f10864218085c2161fc0215085021308487ef1fb8211084020f083820d1fb420c082c20a08247ec08202071fac20608147ea08102031fa420208047e81f9c7e608001ff1f941fe07f47e41f8c7e21f847e007f07df07ec1fa1f781f907e07dd07dc1f61f707db1f687d91f601f507d07d71f587d5
        else
          0xa5c83020bc2960a542940a4c82e0a4829120b482c0a4028f20ac28e0a3482a20a4828209c8260a3028b0a2828920942880a1c8240a182850a10283208c8220a082810a0027f208427e09f4820207c81e207427c207027b09e827909e081b09dc27609d427409cc272206827109c026f09b881909b426c09ac26a2060817205826909a026709988152050265099026309888132048261098025f0978811204025d097025b096880f0964258203880d095c256203080b202880909542542020253094825109408072018805093c24e093424c201024b092880309242482008247
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb502d30b482d121cc87221c487021bc86e21b486c21ac86a21a4868219c8662194864218c8622184860217c85e217485c216c85a2164858215c8562154854214c8520b402cf21448500b382cd213c2cc0b2c84e0b282c921342c80b1c84c0b182c50b1084b0b0c2c221282c10b008490afc2be0af42bc21202bb0ae88470ae42b80adc2b621182b50ad08450acc2b221102b10ac08430abc2ae0ab42ac21082ab0aa88410aa42a821002a70a982a50a9083f0a8c2a220f883d20f083b20e88390a842a020e029f0a7829d20dc83620d483420cc29c0a6c83220c429a0a64298
        else
          0x227c3280c9c3260c9489e0c9032322743220c8489c0c8031f226c89a0c7831d226431c0c6c898225c31a0c643180c5c8960c583150c5031322543120c443100c3c8940c3830d0c3030b224c30a0c243080c1c8920c1830522443040c0c890223c3020c043000bfc88e22342fe0bf42fc0bec88c222c88a0be82f90be02f722248880bd82f50bd02f3221c8860bc82f122142f00bbc8840bb88830bb42ec220888122002eb0ba82e90ba02e721fc2e60b9487e21f42e40b8c2e221f02e10b8087b21e82df0b782dd0b7087921e02db0b682d921dc2d80b5c8760b582d521d4874
      else
        if x < 11 then
          0xe0838123148c4230c8c20e0037f230437e0df437c0dec8c00de837922fc3780ddc8be22f48bc0dd837522ec8ba0dd03730dc837122e43700dbc36e0db48b80db036b22dc36a0da43680d9c8b622d43660d943640d8c36222d03610d808b30d7c35e22c835d0d7035b0d688b10d6435822c03570d588af0d543540d4c35222b83510d4034f0d388ad0d3434c0d2c34a0d2434822b03470d188ab0d143440d0c34222a83410d008a90cfc33e22a033d0cf08a7229833b0ce83390ce08a50cdc33622903350cd08a30ccc3320cc4330228832f0cb88a1228032d0cb032b0ca8329
        else
          0xf508f30f4c3d20f443d023c83cf0f383cd0f308f10f2c3ca23c03c90f203c70f183c50f108ef0f0c3c223b83c10f008ed0efc8ec0ef83bd23ac8ea0ef03bb23a48e80ee83b90ee03b7239c8e60ed83b50ed03b323948e40ec83b10ec08e323883af0eb83ad23843ac0eac8e0237c8de23748dc236c3aa0ea43a80e9c8da0e983a523648d80e903a30e883a1235c3a00e7c8d60e7839d0e7039b235439a0e643980e5c8d40e58395234c3940e4c8d20e4839123443900e3c8d0233c38e0e348ce23348cc0e3038b232c38a0e248ca23243880e1c8c80e18385231c3840e0c8c6
    else
      if x < 14 then
        if x < 13 then
          0x10a8429247491c10a0427109891b1094424108c91a10884212464420107c918107841d107041b245c41a106491624549141060417244c41624484151050911104c4122440411104090f103c40e243840d103090d102c40a102490c1020407242c4061014404100c90a2424402100490810003ff0ff83fd241c3fc0fec9060fe83f924143f824103f70fd890324083f50fd09010fcc3f20fc43f024003ef0fb88ff23f83ed0fb03eb0fa88fd23f03e90fa08fb0f9c3e623e83e50f903e323e43e20f848f80f803df23dc3de0f743dc23d83db0f683d90f608f50f5c3d623d03d5
        else
          0x250c484120c942250494024fc482120493e120047f24f493c11f847d11f047b24ec93a11e847911e047711d893911d447424e047311c893711c447024d846f11b846d11b093511ac46a11a446824d046711984651190933118c462118446024c845f117845d24c445c116c45a11649301160457115892f115445424b8453114892d114445024b044f113844d113092b112c44a24a8449112044711184451110929110c442110444024a043f10f843d10f092710ec43a10e492610e043710d892510d443410cc92410c8431248c43010bc92210b842d248442c10ac920247c91e
      else
        if x < 15 then
          0x13444d0133c97613384cd25d44cc132c97413284c925cc97225c497025bc96e25b496c25ac4c8131c96a13184c525a44c4130c96813084c1259c4c012fc4be12f496612f04bb12e84b925944b812dc4b612d496412d04b3258c4b212c496212c04af25844ae12b496012b04ab257c4aa12a495e12a04a7257495c256c95a256495812984a512904a3255c4a21284956128049f2554954254c49e1274952127049b254495012684991260497253c496125494e2534494124c94c252c492124494a124048f252448e1234948251c946123048b12284892514488121c9441218485
        else
          0x149c5261494524148c5222680521148099f147c51e147451c267851b146899d1464518145c516145451426705131448511144099b143c50e266850d143050b14285091420999141c506141450426605031408997140450026584ff13f899513f44fc26504fb13e84f9264c4f813dc4f626484f513d04f32644990263c4f213c498e13c04ef26344ee13b498c262c98a2624988261c9862614984260c98226044ec13ac4ea13a498013a04e713984e513904e325fc4e213844e0137c97e13784dd25f44dc136c97c13684d913604d725ec4d6135497a13504d325e497825dc4d2

private def selectorPage1 (x : Nat) : Nat :=
  if x < 18 then
    if x < 17 then
      0x15e89cd15e4578273057715d857515d09cb15cc57215c4570272856f15b856d15b09c915ac56a272056915a09c7159c566159456427185631588561158055f15789c5157455c27109c327089c1270055b1568559156055715589bf155455426f855315489bd154455026f054f153854d15309bb152c54a26e854915209b9151c54626e054515109b726d89b526d054315089b3150454026c853f14f89b114f453c26c053b14e89af14e453826b853714d89ad26b09ab26a853514d09a914cc53226a053114c09a7269852f269452e14b49a414b09a314ac9a214a89a114a4528
    else
      0x17345cc27e85cb17289f917245c827e09f727d89f527d05c717185c527cc9f227c45c4170c9f017085c127bc9ee17005bf16f85bd27b45bc16ec9ec16e85b927ac9ea27a49e8279c5b816dc5b627985b516d09e516cc5b216c45b027905af16b85ad16b09e316ac5aa27885a916a09e1169c5a616945a4168c5a227805a1168059f277c59e167459c277859b16689dd2770599166059716589db1654594276859327645922760591164058f16389d7163458c275858b16289d51624588275058716189d3161458427489d1160c5821604580274057f15f89cf273857d15f057b
  else
    if x < 19 then
      0x289062318886211880a23187c61e288861d1870a21186c61a2880a1f1864618185c6161854a1e185061318486112874610183c60e183460c182ca1c1828609286c608181ca1a1818605181060328646021804a1818005ff285c5fe17f4a162854a1417f05fb284ca1228445fa17e45f817dc5f617d45f428405f317c85f117c0a0f17bc5ee28385ed17b0a0d17aca0c17a85e9282c5e8179ca0a17985e528245e4178c5e217845e0177ca0817785dd1770a072818a052810a032808a0128005db17689ff17645d8175c5d627f85d517509fd174c5d217445d027f05cf17389fb
    else
      if x < 20 then
        0x19d0a5319cc672294867119c0a51294066f19b8a4f293866d19b0a4d19ac66a293066919a0a4b199c666199466429286631988a491984660292065f197865d1970a47291865b1968a45196465829106571958a43195465429086531948a412900651194064f193864d193064b28fc64a1924648191ca3e1918645191064328f46421904a3c190063f18f863d28eca3a28e4a3818f063b18e863928dca3618e063728d4a3418d863528cca3228c463418cca3018c863128bca2e28b4a2c18c062f18b8a2b28a862d18b0a2918ac62a28a0a27289862918a06271898a251894624
      else
        0x29ec6c81b1ca7a1b186c529e46c41b0ca781b086c129dc6c01afc6be1af4a761af06bb1ae8a751ae46b829d06b729cc6b629c86b51ad0a711acc6b229c06b11ac0a6f1abc6ae29b86ad1ab0a6d1aac6aa29b06a91aa0a6b1a9c6a629a86a51a90a691a8c6a229a06a11a80a672998a651a7c69e1a7469c2990a63298869b1a68a611a646982980a5f29786971a586951a50a5d1a4c6922970a5b1a446901a3ca5a1a3868d1a3068b296468a1a24a581a20687295c6861a146841a0c6821a04a561a0067f19f867d19f0a5519ec67a19e4678295067719d8675

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 5 then
    if x < 2 then
      if x < 1 then
        0x5a1016440581015e2057081584055881524053cc1496051c814430501013b504dd012f8049e01216046d811650449011020438810c204198104204088100203f4c0fb203e0c0f6203c180ea6039900e150378c0dc2036100d350340c0cd3032c80c83031100c1302ed80b5602bd80ad202a500a360279409a40259009330244808d4021d8081601f8c07b301e0c076201d08072201bcc06d201a8c0673019480614017500594014d804d6011d8041600f8c03a400d90034200c1002c40099802060074c01b20060c01440041000c4002100044000880002
      else
        0xbac82e920b9c82dda0b5d82d160b2602c360af582b760ac582ab60a9d02a340a7d029b40a5d029430a41028c40a21028620a108282209f18276609c9026e409a9026640989025e4096cc2538092e02474090d023f408e58235408c1422c408a1022440881021c40861021440841020c4082102044080101fc407e101f4407c101ec407a101e44078101dc4076101d44074881d02073881cc2072881c82071881c42070881c0206f881bc206e881b8206d881b4206c881b0206b881aa4069181a040671019840642018a606118180405f10176605c1816c4
    else
      if x < 3 then
        0x110c8441210f50439410dc8435210cc8431210b8c42a41099042241080841e21070841a21059041421048841021038840c21028840821018840240ff903fb30fd583f140fb503e940f9503e140f7503d940f58c3d060f3103c840f1103c040ef103b840ed103b040eb103a930e95039f60e6d039830e51039040e34c38940e15037f60de5837360dbd036960d95035d80d5d835340d3d034b40d24834720d14834320cfd033c30ce1033440cc1032e20cb0832a20c91832040c71031840c51031040c34c30a30c19030240bf902fa40bd902f330bbd02ed2
      else
        if x < 4 then
          0x171105be616e905b6416c905ac616a105a441679859a41660859621650859221640858c4161d45852160c8581215fc857b415dd0573415bd056b4159d05634157d055b4156485572155485514153505494150d853f414ed0537414d48533214c4852e314a1852081469851461441050c4142105044140104fa613d184ee613a184e44138104dc4136884d82135884d24133184c84131104c0412f104b8412d104b0412b884ac212a104a441275c49851245c48c51221048441201047b511dd0472511b9046951191445f5116d045561145044d4112504454
        else
          0x1c29070461bf986fa41bd906f061bb106e751b8d06de51b6906d641b4906d021b3106c841b1106c041ae986b461ab986a861a9106a041a71069841a51069041a38868c21a198682419f9067c219e10674419c4c66d419a5066631989065e4196cc6574194d064f4192d0648319110640418f10638418d10632218c0862e218b0862a218a0862621890862221880861e21870861a21860861621850861221840860e21830860a2182086062181086022180085fe217f085fa217e085f6217d085f2217b905ea4179905e24177905da4175905d24173905c86
  else
    if x < 7 then
      if x < 6 then
        0x222d88874220d0880321f10878421d1086e621a9086642189085e42169085642149084f32130c8484210d4840320f4c838520cd482f4209e08234207d081c32061081622049080e4202908064200907fe41fecc7f741fd0c7f041fb887ec21fa887e821f9107e041f7107d841f5107d041f2987c461f0107bc41ee107b441ec107ac41ea887a821e9107a041e71079841e51079041e31078a21e20878621e09077c61de1077441dc8877021db1076661d81875a61d59075061d31074841d11074041ce9873641cc9072d51ca1472081c71071661c49070e4
      else
        0x27f109f7527c949ed527a509e54278509dd4276509d54274509cf2273489cb2272489c54270509bd426e509b7226d489b1426b509a94269509a14267c899b42664899542645098d4262c8989226114980425f10978425d88974225c8896e425a909682258d495e52569095642549094e425218943524f94939524d5092f624ad09274248d09203246d491832445c90c5241d4903423fd08fb423dd08f3423bd08eb423a488e72238d08e12237508d94235508d14232d88c74231488c3222fd08bc322e108b4422c108ac422a108a35227d08996225508914
    else
      if x < 8 then
        0x2d750b5762d3e0b4b42d248b4722d148b4322cee0b3742ccd0b2f42ca58b2542c850b1d42c650b1722c548b1322c3d0b0b42c1d0b0342bfd0afb42bdd0af522bcc8af122bb50ae942b950ae322b80cadc42b688ad822b588acca2b210ac262af90ab682ac18aac42a920a9e62a690a9642a490a8e42a290a8642a090a80229f88a7a429d90a72429c08a6e229b08a6a229a08a66229908a62229808a5e229708a566293a0a48629110a40428e98a36428c90a30228b88a28628910a20428710a1a228608a16228508a12228408a0e228308a08428110a004
      else
        if x < 9 then
          0x33610cd4433410ccc433198cc2432f90cba432d54cb1432b14ca4832810c9c432598c92432390c8a432208c86232090c80231e5cc73631b94c6a431990c633317d0c5b4315d0c50731310c4a231208c46231108c42231008c3e230e90c34630c10c2a630990c22430790c1a430608c16230508c1043034cc0b230248c05430050bfd42fe50bf542fc50bef22fb48beb22f9d0be432f810bda62f518bd042f310bc572f050bbd42ee50bb722ec94bae42eaccba922e8d8b9f42e6d0b9742e4d0b8f42e2d0b8742e0d0b7f42ded0b7742dc58b6b62d958b614
        else
          0xe1f4386d0e174384d0e0d638214e0443804cdfe337e90df6437c90dee437a90de6437890dde437690dd6437490dd0237388dc8637188dc4237010dbc436e88db8236c98dae436b08da84368d4d9f4366d0d94736398d895360d8d7f435ed0d79235d50d73235bd0d6b4359d0d61635750d594354d8d51235350d49435150d41434f50d36734c18d2b534958d214346d8d192345c8d152343d8d0b4341d0d03433fd0cfd233ec8cf7433cd0cf1233bc8ceb433a0cce4433810cdc4

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1003e8801ec3b4881f6cf0fb648765e43ed8e1f6c10ed0b0767fc3ec4a1f6230fb0e87d86c3b1c81f3b70f9d88767703e73e1f3990ec668767403b39e1f39f0f9cc8763283b2ca1d9780ecb587c21c3e1021d8aa0ec8387c0dc3e0621f02c0ecaf87c0943e0461f01d0f80d8763b83b2ba1ef650f7b187bd743deb61d8fe0f6da87b6cc3b2901d9450ec6e07b6bc3db521d9160ec6687ac143d6061d9020ec8287ac143d6061d8ca0ec6487a4943d2461d8b00f48e87a46c3b1561d8c20ec6187a47c3d2321d8aa0f2a08794a83ca7e1e532
        else
          0x10fe18767c83b99621c7f10e3c8871c83b96221a7f10d3c876c504308a218430f34b07998c3cb142142d10a15876c9c3b81c1dc0f109f2884f8c427ba213db0edb6076fdc4277e213b9109db884ec43b2b8211d7108e8884770423aa211d3108ec084774423b6211d60edac8770003b7fe1db560edf28765184239e211c90ede2076ffc4238c20cdd1066d876f1040e6e207310edab076d5c40e6c1db2d102f288178c3b1941db27102c688162c3b5bc1dacb10196880cac3b5bc1dabb100f3880784403be201d90ecab076b044010a20083
      else
        if x < 3 then
          0xf0318963344b196258c512c618779383beea24c4f126248777504967e24b391259b892cc43bed8249ff124fc877d103bb761df380ef7f8925bc492d21d95e124368921ac490ca248630ef87091b9c48dc21de721220289100c3bdb01d8cb0ef1108dd1c46e821de1211a6b88d3443cda61ddda11a4b88d2443bb901ddb7119e688cf2c4678a233c30ee070776dc4665a2332b1199288cc8c3ba341ddad1197f88cbe4465ee232f10ed600775ec45f7c1dcef1145f88a2e43bae41dd111100688802c4400a220030ee6a087f3443f9621fc5
        else
          0x149bb8a4dc4526de293690ef87078c645231a2918b0f0eb0a44fc522721e2631489b8a44c45225e291290f18b078c645227e291391489b8a44c45225e291290f1320a4434522162910514881877bec3c5fc1e301148868a442c5220a291030ef7e0a3b3c51d9228ebf1475c8a3b083c49e28eb714758878c203bdd21e2ec0f0d2878af03d0221e5f40f1418a157c50ab228557142a8877a283b6b21e2500edab8789383c2c21e23013bfa89dfcc3c3a81e7d10f2fa09d1bc4e8d21e1920ed658785483c15225d5d12ead8975544baa61e02c
    else
      if x < 6 then
        if x < 5 then
          0x9c8b2fbc597d22cbe7165f08762a80025a2cbdf165ec8b2f5c597a21d8aa0006c8b2d7c596b21d8aa000668b2d5c596a21d8aa000548b2c7c596322cb17165888762a80013a2cb0f165848b2c1c596021d8aa0003c8b2b7c595b21d8aa0ec558b2b74595b6000780001e8b2a9c595421d8aa0ec568b2a5c59522003240000c8762a83b15600018164a28b250c3bb5e1e51a0f1fe8b06683c76a2a8a5154518aa2b85513e2a89915449078cac52bca295e314aee8a576c3be601e1e7149c50a4e3c527121e1e8149b78a4da43be2229374
        else
          0xec588b3bdc59de2000760ec588b3b7c59db20002e0ec588b3b5c59da200016000598762c03b162000b20ec57800ec8007361d8ae0004d8762c03b1620009a0ec57800e68001061d8b00ec588002083b15e00382000358762c03b1620006a0ec57800da83b15e003520001d8762c03b15e0033a000118762c03b162000220ec57800c880019a2cd57166a88762a83b1562cced166758b3394599c6000840003c8b337c599b21d8aa0ec558b3374599b600078000368b335c599a21d8aa000ae8b30dc598622cc2f166148b309c598421d8aa
      else
        if x < 7 then
          0x168328b418c004361d8b00ec588b419c5a0c20021a168278b412400a061d8ae0ec588b413c5a092002021681b8b40c4009d61d8ae1681a8b40cc003d61d8b00ec588b40dc5a062001ea1680f8b4064009a61d8ae168038b4004009761d8ae0ec588b401c5a002001ba167f78b3fa4009461d8ae167eb8b3f44009161d8ae167d28b3e8c004361d8b0167c78b3e2400a061d8ae167bb8b3dc4009d61d8ae0ec588b3ddc59ee2001ea0ec588b3cbc59e52001a21678a8b3c4c003161d8b00ec578b3c5459e260048a0ec588b3bfc59df20008e
        else
          0x1761c8bb0dc5d8621d8c60ec648bb0fc5d8722ec3717618800868003d62ebf5175f98763203b1922ebf7175f88007a8003462eb9d175cd8763200032e2eb95175c9876320009d62eaf7175788763183b1922eaf7175788007a83b18e00197175480763245d44e2ea211750f8ba8645d42e2ea110004d0763245d14e2e8a11744f8ba2645d12e2e8910004d0004b45cdee2e6f10ec6107630c5cd3a2e69b000720003645cd2e2e6910ec610005745c97e2e4b91725b8b92c43b1841d8c31714a8b8a4c000182e185170c18b85f45c2f61d8c0
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1777a8bbbcc5ddda2eeeb177728bbb8c003a01d8cb1776e8bbb6c5ddaa2eed3000e207632c5dd9a2eecb177628bbb0c003702eebd1775d8012b45dd6a2eeb30ec6607632c5dd7a2eebb1775a8bbacc003581d8cb177568bbaac5dd4a2eea3000d00bba7c5dd32001950ec650bb87c5dc32001950ec6507632c5dc3a2ee1b000ca0bb65c5db22000c90ec650bb45c5da22000c90ec65076334001922ed14000228bb2bc5d9521d8ca0ec668bb2bc5d952003440ec668bb29c5d942003380000a8763283b19a003140ec6580005000a362ec3f
        else
          0xec728c007c6003200138000968c0054600261d8e40ec728c005c600220012c000548bfcb45fe561d8e40ec718002a45fe501d8e30004e8bfc803b1ca2ff1f17f8c800240000322fe9d17f4d8763903b1ca2fe9f17f4c800060002722fe1d17f0d8763900025a2fe1517f098763903b1c6000a917e940763945fa2e2fd1100042000de43b1c4000790ec72076394000f01d8e3001bc07632c5e0da2f06b178328bc18c5e0ba2f05b1782a8bc14c005201d8cb177ee8bbf6c5dfaa2efd3001240bbc7c5de322ef17177888009243b1941d8cb
      else
        if x < 11 then
          0xec8207641463cee31e7118f378c79a4004c031e5518f298009243b2081d90518ed78c76a463b4e31da118ecf8c7664003401d90518e338c7184638be31c59000820003e4637ea31bf30ec8207640c637ea31bf3001fc0c675c633a20018b0ec7f0002cc3b1fc0009b0ec7f0763fc001341d8ff000050c285c61422002490ec770763c4004aa3099c002628c25b4612d61d8f00ec778c25b4612d6001c40ec778c2594612c6001b8000ca8763b80092a1d8f00ec778006503b1de3075d183ad8c1d5460ea6000440ec778c1c5460e2600008
        else
          0xecae8dd25c6e9220018a1b9fa8dcfcc000d61d95c0ecae8dcfdc6e7e20006a1b93a8dc9cc000d61d95c0ecae8dc9dc6e4e20006a0ecac8005746e2a8001391b89b8dc4c43b2ac1d9571b80a8dc04c6e01a3700b000420005746ddae36ed10ecab076564002ba36ed40ecab8db5d46dae60006c0ec958d0c5468626343181a10f8d08643b2541d907192da8c96cc64b701d9071926a8c934c649b01d90518f9f8c7ce463e6e31f310013c0c7c5c63e220056118f878c7c243b2041d90518f8b8c7c4463e1e31f09001300c7bd463de600249
    else
      if x < 14 then
        if x < 13 then
          0xecb28003183b2ca0002a0ecb2800078000261d9640ecb280004800af237b551bda98765803b2be37b551bda98009e03b2c2002551bd6a07657c6f27a3793b1bc9a8de4cc001f0378f71bc788003243b2bc1d95d1bb2b8dd94400434002031bb1e8dd8ec3b2b8001f71bb1a8dd8cc3b2b81d95d1bb1b8dd8c4003ec0018b1baca8dd64c3b2b81d95d1bacb8dd644003141d95d0028d8dd5500041e3754d1baa58dd5146ea861d95c001018dd4f46ea761d95c0ecae8dd4fc6ea7200202000fb8dd4d46ea661d95c000c58dd2546e9261d95c
        else
          0xecb70765c47074e383a11c1d60765ac7047a3823b1c11a8e08cc00168000a91c1178e08a43b2d4001091c0578e02a43b2d4000fd1c0538e02843b2d4000a91c0178e00a43b2d4000490ecb50765ac000901d9651be378df1a4005941d9651be2b8df1440054c1d96500135076594004bc1d965001290765940048c1d965002858df1283b2ca37c2f1be148008283b2ca37c1f1be0c8007c83b2ca37c171be088007983b2ca001aa0ecb28006783b2ca001920ecb28006183b2ca37bd71bde88004983b2ca000ea0ecb28003783b2ca000d2
      else
        if x < 15 then
          0x228767383b39e000440ece48f69bc7b4d2002ca0ece28f64dc7b2623d93c1ebc68f5e2c7af0a3d7831ebbe8f5dec3b3883d75d1ebad8f5d547aea61d9c41e8a68f452c7a28a3d1431e89e8f44ec3b3803cd9d1e6cd8f365479b261d9c0000e98f2b7c795b21d9ba000e38f2b5c795a21d9ba000848f175478ba61d9b81e0938f04847823e3c1190ecd90765e471ade38d69001650e1e7470f36387951c3c98765c03b2de3879d1c3cd8e1e4070f1a3878b1c3c28e1e0c3b2e03849d1c24d8e1254709261d9701c1d78e0ea47074e383a1
        else
          0x1f1ef8f8f6400a163e3d71f1e88767483b3aa3e3df1f1ec8f8f5c7c7a20020a1f1e78f8f24009fe3e3c71f1e08767483b3aa3e3cf1f1e48f8f1c7c782001fe0ecea8f8edc7c762001e61f15a8f8acc0024e1d9d40ece98f8ad47c56600426000398767503b3aa000720ece9800dc87c33a3e19b000098767503b39e3dffd1effd8f7fd47bfe6001d01eff78f7fa40038a1d9ce0ece88f7fbc7bfd2004c40ece78f7fb47bfd6001c40ece78f7f947bfc6001b81ef738f7b84001f21d9ce1ef338f7984001f21d9ce0000a8f777c7bbb21d9ce

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x204379021a4000881d9ff2002290010c001681d9ff1ffd68ffeac7ff4a3ffa30000c0005747fece3ff610ecff0767fc7feca3ff63000ae0002d47fc8e3fe410ecff0002a43b3fc1da01001d40767fc001501d9ff001bc8ff8603b3fe3fd9d1fecd8ff6547fb260000c0ecea8f95dc7cae23e56f1f2b48f959c7cac2002be0ecea8f93fc7c9f23e4f71f278800a983b3aa3e3ff1f1fc8f8fdc7c7e2001fe1f1f68f8fac003e61d9d40ecea8f8fbc7c7d2001f20ece98f8fb47c7d6004f21f1f28f8f8c003ce1d9d40ecea8f8f9c7c7c2001e6
        else
          0x227148769383b4a244a57225288001983b48a0006a0ed228001483b48a0003a0ed21800ce8000161da4420a9b9054c40054e1da160ed0c90529c829420025320a560007cc3b42c004f30ed0c076864009e41da17000f910507c82832001930ed0b1049bc824d2000730ed0b07685c824da4126b0003910499c824c2000670ed0b07685c824ca41263000331048fc82472000730ed0b000654814ba40a5b0ed0607682c814ba40a5b0024a07682c814aa40a53002440013143b414001c50ed06076834003884086d204358001143b4181da0d
      else
        if x < 19 then
          0x93876b20004924bd3725e98876b083b58a4bd3725e988015203b5864bcd525e69800920976ae4bb510007c876b083b57e4b87d25c3d8014c80044e4b87525c39876b003b5824b83725c188007a8003764b7f525bf9876b003b5824b79f25bcc92de5c96f220018a0ed6092d95c96ca20009a0ed5d92cc54966264b30d259858004503b5764b2f5259798003f03b5764b25525929800270002ea4b0ff2587c876ae83b5764b01d2580d92c05496026000cc0ed5d92bf5495fa60009c2272a91394c0054e1da502271b9138c400b7e44e2f
        else
          0xed65930b54985a6001e42614b930a440030a1daca0ed65930a549852600184000b0876b283b59600160000aa876b283b5960015400098876b283b5960013000092876b283b5960012400080876b283b596001000007a876b283b596000f400068876b283b596000d000062876b283b596000c400050876b283b596000a00004a876b283b5960009400038876b283b59a003700ed658001c0000ca1daca0ed66800d903b5960006400020876b283b596000400001a876b283b5960003400008876b283b59a003100ed65800040980aa4c053
    else
      if x < 22 then
        if x < 21 then
          0xc8876b783b5be00190268d79346a49a34e4d1a100068876b789a13e4d09900008876b783b5be4d09d2684d8000403b5a2000300ed65930df4986f6002e00ed65930dd4986e6002d40ed65801694986cc4c35f261ac800ac43b5944c357261a8800a943b5941dacb002d2930d583b5964c355261a9800a903b5964c325261918009103b596005452618b076b2c9862a4c31300122076b2c985fa4c2fb00110130bdc985e2002150ed65076b2c985ea4c2f30010a076b2c009ca4c2e60ed65930b94985c6001e40ed65930b74985b6001f0
        else
          0x26f01876bc03b5ce4d94d26ca58008083b5ce4d91d26c8d8007489b11e4d88900101876b98000a61dae6269d7934ea4004a21dade269d3934e840048a1dade269cb934e440048a1dade0ed6f934e549a72600244269c7934e249a70e4d38100110876b789a6fe4d379269bb934dc40042a1dade269b7934da49a6ce4d36100110876b789a6be4d359269ab934d440042a1dade0ed6f934d349a696001f00ed6f934d149a686001e42699f934ce4003e21dade0ed6f934cf49a676001f02699b934cc4003ca1dade0ed6f934cd49a666001e4
      else
        if x < 23 then
          0x28abe9455ec3b6485153528a999454b4a2a561db240ed8a94191ca0c825063f2831c9418dca0c620021a0ed8a94187ca0c3200202002999415dca0ae25056f282b4876c48004065051d2828d876c50003165049528249876c50a067a5033b00011876c50002ea50177280b89405bca02d21db0e0ed889405dca02e25016f280b48011d00028a5011f2808c876c38001e2500af28054876c38002ea4fef727f7893fbbc9fdd21db0e000a293fa7c9fd321db0e26f93937c849be3e4df190ed77076bc49be4e4df2126f8e1378349bc164de05
        else
          0x28efc9477dca3be2001d00ed969476dca3b62001a028e1a9470cc001c21db2c00016876cb03b65a0002c0000a946e74a37361db2c28dbb946dc4a36de51b690016a876c983b65251b7728db8946dbca36d2005d428da7946d24a368e51b410016a876c98a365e51b2900152876c983b64e51b2528d91946c74a3636002b028d8b946c440054a1db260ed93946c54a3626002a40ed93946b74a35b60025000128946b5ca35a21db2628d0f946864a342e51a11000f2876c983b64e519ad28cd58006103b64e5199528cc9800610a2b0a51583
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x2a8c695462caa30a5518300098876db0aa2fa5517b2a8ba9545cc0024a1db6c2a81e9540ec000e21db6c29fdb94fec4004c21db520eda994fe14a7f06001d00edaa94fd3ca7e92004dc000e894fd1ca7e821db520edaa94fd1ca7e82004d0000d6876d483b6a6001ac29e9f94f4e40005a1db5229e9b94f4c4000421db520003c94d474a6a361db480eda394d474a6a36003780eda394d454a6a260036c000a894d0f4a68761db48000a294d0d4a68661db48001c8876d18001221db480eda480024000062532bd2995d876d203b65a51dff
        else
          0x101076e3400466573ba2b99795cca4003461db8a0edc5800088aa69a5534b00158876db0aa68a5534300152876db03b6da553472a9a0800a90aa66a5533300152876db03b6da553372a998800a90aa51a5528b00110876db03b6d6002212a944154a14aa506002150edb6076db400a2a552840edb69549fcaa4f20022000278876da8003e21db6c0edb68007c03b6d6004f02a9169548ac003221db6c0edb69548bcaa452001900edb695489caa442001842a90e95486c003221db6c0edb695487caa432001900edb695485caa42200184
      else
        if x < 27 then
          0x2f1c98006280041e5e34f2f1a4876fd8003d65e3372f198876fd83b7ee5e3352f1998007a8bc43e5e21900041876fd83b7f25e21f2f10c800e08002a25df4d2efa5876fd03b7b25c0e72e0709703b0b817a5c0bb0edec1702d4b81661dbd80eddf96b114b58865ac482d5ff96afe4b57ee5abf10eddf16acfcb56721dbbe2d59b96acc43b77c58d852c6c19635f4b1af61dba42c69a9634ccb1a5a58d2b0edd215e1fcaf0f2005610edc7076e44af05e578292bc1395e084af03e57819000e8076e3caec3a5761b00208076e2cae89a5744b
        else
          0x165077044005aa5fd640015897f57cbfab21dc0e0ee0797f3b4bf9d6002440ee0797f354bf9a6002442fe3797f1a4003ca1dc0e2fe2b97f144003ca1dc0e0ee0897ed3cbf692001552fda207703cbf62a5fb1300092076ff4bd31e5e9892f4c397a60400538002912f48e97a46c3b7f81dbfb2f48e97a46c00b201dbfd2f3bb979dc4bcede5e76900088179c74bce36000e10edfe1799f4bccf6000e10edfe076fe4004665e47c0010797913cbc8921dbf6000d1978efcbc7721dbf60edfc978efcbc772004a20edfb978e74bc7365e395
    else
      if x < 30 then
        if x < 29 then
          0x3127d9893d4c49e61dc443126e98936cc49aa624d30ee22077114c495e624a931252077114c489e6244931222077114c483e624193120a1873bcc39d2002810ee1d18735cc39a2002750ee1d0770ecc390a61c830010a1871fcc38f2002210ee1d0007043b8741dc3b000e00770c4c26de61369001650006ac3b8601dc29306bb9835c4c1af81dc29306b3983584c1ad8000c1304279821243b844000b5304239821043b84400175303bf981de4c0eee607710ee11000454c0d8e606c10ee110001843b8441dc230003007704cbfcda5fe6b
        else
          0x355298773303b9966aa5d3552d9aa9403b9926a47f3523c800b503b9926a46735230800b50005026a40d35205877320d471a6a38b351c29a8e0c0042a1dcc834f939a7c84d3e3e69f190ee611a7a1cd3d0269e7f34f3c877308d2c2a6961334b069a582c3b9701dcb934a7b9a53c4d29d41dcb13442f9a2164d10ae688510010d0008ccd0efa6877b0ee580005d4d06fe683790ee55000484d05de682e90ee5519365cc9b221dc7a3264299320cc98fa64c7b0ee3c18fb7cc7db21dc663132298990cc4c7a6263b3131a9898cc3b888624fd
      else
        if x < 31 then
          0x378329bc18c003686f05f3782c8007043ba341dd1b3782e9bc16c003806ee7f3773c8002843ba340020b0ee881b98f4dcc76001ab0ee880007743ba041dcf9369c39b4e04002e81dcf9369039b4804000a800175368c29b460c3b9f0000c10ee7c0773e4001806ca8f365449b2a1cd95021dcee0ee6a9ac81cd6402001fe0ee6a9ac75cd63a2001fe3586a9ac34c0027e1dcd4001c5877348001161dcd40ee6a8002283b99e6ae0535701800740d590e6ac8100088877338000ba1dcce355a79aad24d568e6ab410ee651aa974d54b66aa55
        else
          0xeed79e72f4f3976001d03abff9d5fe4eafee757f10eeb91d289ce944274a1f3a50c8775a8e930e749813a4bf9d25e43bad473a7f39d3c800afc3bab472e7d3973d800a443baa81dd4f394a69ca52c0040472937394988007ac3ba9c1dd4f394769ca3ac003441dd4f3946a9ca34c00314728bf3945c8008cc3ba9c0009b0eea7077544007040006b0eea707753c000146f187378c0800b543ba341dd1b378c29bc60c005a81dd1b378be9bc5ec005c06f177378b8800b543ba34002210ee8d07746c004406f07f3783c8007c43ba341dd1b

private def payloadPage2 (x : Nat) : Nat :=
  if x < 39 then
    if x < 35 then
      if x < 33 then
        0x3e21c8008a83bbaa7c41f3e20c9f105cf8822002123e1ee9f0f6c003c61ddd40003c9eaf7cf57b21ddbe0009c9eabbcf55d27aae73d5708776f8001b27aa5f3d52c8776f80019a7aa573d5288776f80001a1ddbe0eedf8000303bb7a7a98f3d4c49ea61cf5302002ea3d43e9ea1ec004261ddbc3d42e9ea16c003c61ddbc3d40e9ea06c003061ddbc000558776f0001261ddbc0003d8776f03bb760037a000318776f0000961ddbc000198776f0000361ddbc3d3ab9e9d440054a1ddb60eedb9e9cf4f4e76002740eedb9e9af4f4d7600214
      else
        if x < 34 then
          0x3eecc8003903bbea7dd973eec8800330002727db853edc18777d00019a7db153ed898777d03bbea7d9a73ecd08000603bbca7cd373e6989f34f03bbc67cc3d3e61d9f30c03bbc67cc1d3e60d9f30403bbbe001520eeef8004883bbb27c78f3e3c48008f8f8e8a7c743000fb877760f8d6a7c6b3001138777600017e1ddd8000538777600011e1ddd80eeeb800e38000ee1ddd80eeeb800dd8000be1ddd80eeeb800d780008e1ddd80eeeb800d180005e1ddd80eeea9f13bcf89d27c4e73e270800a883bbaa7c44f3e2249f111cf88827c43f
        else
          0x4014ea00a6c003281de254008ba00444007901de2340076a003ac00088000090ef1107787c004b67ffd03ff4e9ffa6c003061de200eeff9f93c03bbfe7e4d00eeff9f92403bbee7e3753f1b99f8db4fc6d67e3653f1b19f8d74fc6b600232000fb9f8c1cfc6021ddf60eefb9f8bf4fc5f67e2f53f1798007a8003167e2973f1488777d83bbee7e28d3f1459f8a14fc5067e27d3f13d8008f83bbee7e2553f1299f8934fc49600226000e39f871cfc3821ddf60eefb9f7f14fbf867dfbd3efdd9f7ed4fbf66000a60eefa9f769cfbb427dd9f
    else
      if x < 37 then
        if x < 36 then
          0x44042a2020d100fa8807b0014e22001d10002002550ef4f21fd9d0fec2002550ef4f0003250f9ae87cd10ef4f077a2d0d2da8696b434b2a1a58c0048486917434888007ec3bd141de8b4344ea1a26c00304001c541a96a0d4ac3bcb8001b941a92a0d48c3bcb8001890ef2e077974003101de5b002440779750663e833190000a0779750653e832990000a0779750652e832910000407793d0582a82c1300096000e450563a82b1b0ef280004e50543e82a190ef270002450523e829190ef270001b43bc9c1de51001b607793c000d81de23
        else
          0xef7e00065d1ab4a8d5a30ef7e077bf51ab4e8d5a1000cb00083d1aa9a8d54b0ef7e0007ad1aa6a8d5330ef7e077bf51aa6e8d531000f5077bf51a94e8d4a1000cb077bf51a36e8d1b1468d7a346a40002c1def7468a2a3450d1a27a8d13b000a2077bdd1a19a8d0cb46862a3430c001e00012d4675ba33ac43bdec1def746712a3388c001b01def7466d6a336ad19b4a8cda300048077bdd19b3a8cd9b466caa3364d19b1a8cd8b00042077bdd19b0a8cd830003c0005ac3bd88001530ef62077b14002a41dec500061077a7d1011a8808b
      else
        if x < 38 then
          0xefe3a62975314b698a554c5298008683bf8a984e74c270a6137d309b2001140007ea60955304a61dfc40efe2a6041d30202000484a7eea53f6d29faa94fd34a7e6a53f2c3bef81df7d4a74ba53a4529d349412d4a09580084c3bee81df5749236a491ac00594001870efab246a752353691a9548d49877d4120cba9065b0015d877cc03be5e002bb48328077c951e7e81deff46dc6a36e2d1b70a8db830014e077bfd1b66a8db3300124000a151b60e8db010ef7f0009251b5ae8dad10ef7f00083d1ac9a8d64b0ef7e0007ad1ac6a8d633
        else
          0xf063a9fe354ff16a7f8553fc1800a714fd8ea7ec100142878318001f2a7c1753e088783194b5daa5aeb000d98782a000416a297f514bc8781e8003ce1e07a0f03e8013983c0f6001e65148ba8a4440030e1e07a0f03e80061d45224001b90f0380781bc009701e06350b32a8598c002b81e06350a72a8538c000780015d50a33a851843c0c41e06350a32a8518c002b8000c1509a7a84d243c0c4000b5509a3a84d043c0c40009d0f031078194007381e0630004e07818d425caa12e30001e07818c0067aa12e04e4daa726cc009ce1e010
  else
    if x < 42 then
      if x < 40 then
        0x58cc6ac662d6330ab198358cbeac65ec3c2c01e15f58cc6ac662d6330ab198358cbc2c5e7d62f32b179758bc88785783c2a6b0f7d587bd800b8161b4ab0da3001098785403c25e0051b5743800071d5d00eae8010f0970784b55c91eae489000c00005755c3eaae1f30f0962b6d1d5b682adb3f56d9cab6cdd5b6621e1220f091ab6a355b516ada90000b58783e8002761e0fa000918783e83c1f600122000798783e8001b61e0fa000618783e83c1f6aa8e5554718001e83c1a2a8b8f545c4aa2e1d51702002ca00093aa2155510a61e0d0
      else
        if x < 41 then
          0xf0ebae36f571b76001900f0e2adea3d6f512b7a875bd408008f80032eb78a55bc518787103c37eb74ad5ba55800390002a2b72af5b9548786f96bb1ab5d8b5aec2ad760c3c3481e1a35aec2ad760d6bb10b5bd75ade8ad6f3d6b7921e1a20f0c1acfa3567d16b3e8559f41acf9f567cf6002ea59e7facf3e4003f61e18259e4facf264003061e18259516aca8ad6544ab2a23001588785d16535ab29ab001288785d16532ab2993001228785d03c2eab2937594988007900030a1e1740f0ba8006103c2c6b19f558cf98002103c2c600024
        else
          0x61a96b0d4ad86a4ac3523001510007943c4c81e265000f207898c009c8c0f8d607c5b03e1581f06001310f1320007757fa9ebfd490f1250789357fa9ebfd490026e0007457fa8ebfd410f1250789357fa8ebfd41002680006843c4941e24b000d00005457e47abf23b0f1200005157e46abf2330f1200002143c4801e23f001c22e90f574876002bb0f0fa0787cc00576ba4385c79fae3ce4005621e1d60f0ecae3cfd71e72005b000122ae3b7d71db21e1d600122ae3b5d71da21e1d6002a2ae3b5571da61e1d80f0ebae3b5571da600244
    else
      if x < 44 then
        if x < 43 then
          0xf18c000a9599aaaccd530f18c078c65999fecccf900128078c65999eecccf166677b333a400488ccc65666318007c43c6301e30365cc6b2e62c005381e30165a3bb2d1c5968decb4690011300083c3c6001e30165a23b2d104003ec00203659a6b2cd2c3c6001e301659a3b2cd04003ec0014565667b2b3243c5f41e2fb65626b2b12c001e0c798f63cc4b1e61d8f302c797f63cbc878af83c582c798763cc0b1e5fd8f2f2c798c63c1ab1e0cd8f05ac782b0f160078aa58bb1ec5d8962ec3b1760400538000e162cf6b167ac3c5501e283
        else
          0x72d1bb968c40033e1e4a60f24e800740005021e41e0f20fb71f35b8f96dc7c56e3e18008803c82adbadf6dd6c8004c8001be1e4140f208b6ea1db7502dba8c6dc56b6e2adb714adb8a30f20807901db591adac8b0011f00071db55cedaae10f20335a175ad0b6d68556b429b5a135ad0961e3b40f1cfb53e35a9f16d4f856a7c1b53de1a9afed4d796a6bbb535c43c73c1e3996a0c7b50625a830ed41810017534935da49a2002750f1bf078dd5a35bed1ad90009900001c3c6e80012168767b43b243c6cc002b10f18c000a9599abaccd5b
      else
        if x < 45 then
          0x77a53bbd28400a281e51f777fabbbfcc004a6eefe8777e6bbbf2c004161e5200f28f80082dddf1c1e51d00148bbae300044eee585772c1879460002eaedf0f76f848794483c9c2ea58f752c4800b280027eea26d751358793803c9aee998d74cc5800a7000222e962f74b148793583c986e7d8d73ec5800ba9cf89ee7c4900109879309cf88ee7c41001098793083c96ae6587732c0800b503c96ae6577732b8800b500042a1e4b40f25a800851cc85ae642b73212b9908c003221e4b4000ff8792983c952004fe72d33b969840033e1e4a6
        else
          0xb55deb0eef5810f2913bd5fddeaf2002b10f2913bd4dddea62002810f2913bd2ddde962002210f291079495de95eef4a9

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

def leftover : Clauses := (List.range 947).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1737 then (item (selector i)).2
  else remaining ((selector i - 1737) % 947)

def suffix : Clauses := (List.range 2684).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 947 ∧ suffix.length = 2684 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1737) % 947,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 947)),rfl⟩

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
    [[(62105,false),(62111,true)],
     [(62101,false),(62112,true)],
     [(62604,false)],
     [(62605,false),(60504,true)],
     [(62606,false)],
     [(62607,false),(60503,true)],
     [(60501,false),(62604,true),(62607,true),(60513,true)],
     [(60513,false),(60501,true),(62605,true),(62606,true)],
     [(62609,false)],
     [(62610,false),(60501,true)],
     [(60504,false),(62609,true),(62610,true),(60516,true)],
     [(62849,false),(60503,true)],
     [(62850,false)],
     [(60517,false),(62849,true),(62850,true),(60546,true)],
     [(60545,false),(62849,true),(62850,true),(60518,true)],
     [(63188,false)],
     [(63191,false),(60526,true)],
     [(60555,false),(63188,true),(63191,true)],
     [(60526,false),(60578,true)],
     [(63193,false)],
     [(63194,false),(60526,true)],
     [(60580,false),(63193,true),(63194,true)],
     [(63405,false)],
     [(63406,false),(60512,true)],
     [(63409,false)],
     [(63410,false),(60530,true)],
     [(60543,false),(63405,true),(63406,true),(63409,true),(63410,true),(60590,true)],
     [(63501,false),(60515,true)],
     [(63502,false)],
     [(63505,false),(60547,true)],
     [(63506,false)],
     [(60535,false),(63501,true),(63502,true),(63505,true),(63506,true),(60591,true)],
     [(63510,true),(60516,false),(62121,false)],
     [(63512,false),(60535,true)],
     [(63515,false)],
     [(63510,false),(63512,true),(63515,true),(60547,true)],
     [(63552,false)],
     [(63555,false),(60593,true)],
     [(60501,false),(63552,true),(63555,true),(60597,true)],
     [(60604,false),(60594,true)],
     [(63948,false),(60594,true)],
     [(63951,false)],
     [(60517,false),(63948,true),(63951,true),(60647,true)],
     [(60648,false),(60518,true),(63948,true),(63951,true)],
     [(63960,false),(60594,true)],
     [(63963,false)],
     [(60654,false),(63960,true),(63963,true)],
     [(64269,false)],
     [(64270,false),(60599,true)],
     [(64273,false),(60649,true)],
     [(64274,false)],
     [(60530,false),(64269,true),(64270,true),(64273,true),(64274,true),(60671,true)],
     [(64352,false)],
     [(64355,false),(60535,true)],
     [(64356,false)],
     [(64359,false),(60654,true)],
     [(60683,false),(64352,true),(64355,true),(60604,true),(64356,true),(64359,true)],
     [(65597,false)],
     [(65598,false),(60633,true)],
     [(65601,false)],
     [(65602,false),(60671,true)],
     [(60706,false),(65597,true),(65598,true),(65601,true),(65602,true),(60768,true)],
     [(65772,false),(60640,true)],
     [(65775,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1041

-- cert31 section SumBatch1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1041 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
open Maths.Counterexample
open MinorDictionary1041 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1041 (db)
open ProductTrace1041 (selector remaining)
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
  4969 ≤ q.core ∧ q.core ≤ 7652 ∧ q.index < 947 ∧
    selector (q.core - 4969) = 1737 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4969 ≤ n ∧ n ≤ 7652 ∧ selector (n - 4969) = 1737 + k ∧
    ProductTrace1041.row (n - 4969) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1041.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 947))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1041.truth base B r) ProductTrace1041.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1041.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1041.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumOrder1041
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1041

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 3)) ++ (List.range' 5 2 ++ (List.range' 7 3 ++ List.range' 10 1))) ++ ((List.range' 11 2 ++ (List.range' 13 2 ++ List.range' 15 3)) ++ (List.range' 18 1 ++ (List.range' 19 1 ++ List.range' 20 1)))) ++ (((List.range' 21 1 ++ (List.range' 22 1 ++ List.range' 23 1)) ++ (List.range' 24 1 ++ (List.range' 25 2 ++ List.range' 27 1))) ++ ((List.range' 28 1 ++ (List.range' 29 7 ++ List.range' 36 2)) ++ (List.range' 38 1 ++ (List.range' 39 1 ++ List.range' 40 1)))))

def packet1 : List Nat :=
  ((((List.range' 41 1 ++ (List.range' 42 1 ++ List.range' 43 2)) ++ (List.range' 45 1 ++ (List.range' 46 1 ++ List.range' 47 2))) ++ ((List.range' 49 1 ++ (List.range' 50 1 ++ List.range' 51 1)) ++ (List.range' 52 1 ++ (List.range' 53 1 ++ List.range' 54 1)))) ++ (((List.range' 55 1 ++ (List.range' 56 1 ++ List.range' 57 1)) ++ (List.range' 58 2 ++ (List.range' 60 1 ++ List.range' 61 1))) ++ ((List.range' 62 1 ++ (List.range' 63 1 ++ List.range' 64 1)) ++ (List.range' 65 1 ++ (List.range' 66 1 ++ List.range' 67 1)))))

def packet2 : List Nat :=
  ((((List.range' 68 1 ++ (List.range' 69 2 ++ List.range' 71 1)) ++ (List.range' 72 1 ++ (List.range' 73 1 ++ List.range' 74 3))) ++ ((List.range' 77 4 ++ (List.range' 81 1 ++ List.range' 82 4)) ++ (List.range' 86 1 ++ (List.range' 87 2 ++ List.range' 89 1)))) ++ (((List.range' 90 1 ++ (List.range' 91 18 ++ List.range' 109 42)) ++ (List.range' 151 1 ++ (List.range' 152 5 ++ List.range' 157 11))) ++ ((List.range' 168 21 ++ (List.range' 189 17 ++ List.range' 206 10)) ++ (List.range' 216 5 ++ (List.range' 221 10 ++ List.range' 231 2)))))

def packet3 : List Nat :=
  ((((List.range' 233 2 ++ (List.range' 235 6 ++ List.range' 241 17)) ++ (List.range' 258 5 ++ (List.range' 263 23 ++ List.range' 286 7))) ++ ((List.range' 293 6 ++ (List.range' 299 1 ++ List.range' 300 1)) ++ (List.range' 301 1 ++ (List.range' 302 2 ++ List.range' 304 2)))) ++ (((List.range' 306 3 ++ (List.range' 309 1 ++ List.range' 310 10)) ++ (List.range' 320 19 ++ (List.range' 339 10 ++ List.range' 349 8))) ++ ((List.range' 357 12 ++ (List.range' 369 5 ++ List.range' 374 3)) ++ (List.range' 377 6 ++ (List.range' 383 6 ++ List.range' 389 4)))))

def packet4 : List Nat :=
  ((((List.range' 393 1 ++ (List.range' 394 52 ++ List.range' 446 1)) ++ (List.range' 447 19 ++ (List.range' 466 4 ++ List.range' 470 3))) ++ ((List.range' 473 6 ++ (List.range' 479 6 ++ List.range' 485 2)) ++ (List.range' 487 12 ++ (List.range' 499 6 ++ List.range' 505 9)))) ++ (((List.range' 514 9 ++ (List.range' 523 23 ++ List.range' 546 4)) ++ (List.range' 550 3 ++ (List.range' 553 2 ++ List.range' 555 4))) ++ ((List.range' 559 3 ++ (List.range' 562 1 ++ List.range' 563 10)) ++ (List.range' 573 6 ++ (List.range' 579 8 ++ List.range' 587 1)))))

def packet5 : List Nat :=
  ((((List.range' 588 6 ++ (List.range' 594 2 ++ List.range' 596 2)) ++ (List.range' 598 6 ++ (List.range' 604 6 ++ List.range' 610 1))) ++ ((List.range' 611 1 ++ (List.range' 612 1 ++ List.range' 613 2)) ++ (List.range' 615 2 ++ (List.range' 617 2 ++ List.range' 619 2)))) ++ (((List.range' 621 4 ++ (List.range' 625 3 ++ List.range' 628 3)) ++ (List.range' 631 6 ++ (List.range' 637 1 ++ List.range' 638 5))) ++ ((List.range' 643 1 ++ (List.range' 644 2 ++ List.range' 646 11)) ++ (List.range' 657 9 ++ (List.range' 666 1 ++ List.range' 667 1)))))

def packet6 : List Nat :=
  ((((List.range' 668 2 ++ (List.range' 670 1 ++ List.range' 671 1)) ++ (List.range' 672 3 ++ (List.range' 675 12 ++ List.range' 687 6))) ++ ((List.range' 693 4 ++ (List.range' 697 14 ++ List.range' 711 2)) ++ (List.range' 713 3 ++ (List.range' 716 5 ++ List.range' 721 8)))) ++ (((List.range' 729 3 ++ (List.range' 732 2 ++ List.range' 734 4)) ++ (List.range' 738 7 ++ (List.range' 745 8 ++ List.range' 753 3))) ++ ((List.range' 756 4 ++ (List.range' 760 4 ++ List.range' 764 7)) ++ (List.range' 771 9 ++ (List.range' 780 4 ++ List.range' 784 1)))))

def packet7 : List Nat :=
  ((((List.range' 785 2 ++ (List.range' 787 1 ++ List.range' 788 2)) ++ (List.range' 790 1 ++ (List.range' 791 2 ++ List.range' 793 3))) ++ ((List.range' 796 1 ++ (List.range' 797 1 ++ List.range' 798 11)) ++ (List.range' 809 2 ++ (List.range' 811 6 ++ List.range' 817 1)))) ++ (((List.range' 818 3 ++ (List.range' 821 2 ++ List.range' 823 8)) ++ (List.range' 831 2 ++ (List.range' 833 2 ++ List.range' 835 2))) ++ ((List.range' 837 1 ++ (List.range' 838 1 ++ List.range' 839 3)) ++ (List.range' 842 2 ++ (List.range' 844 6 ++ List.range' 850 3)))))

def packet8 : List Nat :=
  ((((List.range' 853 3 ++ (List.range' 856 2 ++ List.range' 858 2)) ++ (List.range' 860 7 ++ (List.range' 867 2 ++ List.range' 869 4))) ++ ((List.range' 873 6 ++ (List.range' 879 4 ++ List.range' 883 1)) ++ (List.range' 884 2 ++ (List.range' 886 3 ++ List.range' 889 2)))) ++ (((List.range' 891 5 ++ (List.range' 896 1 ++ List.range' 897 6)) ++ (List.range' 903 1 ++ (List.range' 904 2 ++ List.range' 906 1))) ++ ((List.range' 907 1 ++ (List.range' 908 2 ++ List.range' 910 1)) ++ (List.range' 911 2 ++ (List.range' 913 2 ++ List.range' 915 2)))))

def packet9 : List Nat :=
  (((List.range' 917 2 ++ (List.range' 919 1 ++ List.range' 920 4)) ++ (List.range' 924 5 ++ (List.range' 929 3 ++ List.range' 932 2))) ++ ((List.range' 934 2 ++ (List.range' 936 1 ++ List.range' 937 1)) ++ (List.range' 938 1 ++ (List.range' 939 3 ++ List.range' 942 5))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ (packet3 ++ packet4))) ++ ((packet5 ++ packet6) ++ (packet7 ++ (packet8 ++ packet9))))

theorem partition : ordered = List.range 947 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumColumns1041
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1041

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62118,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62101,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62119,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62104,![0,1,2,3,4,5]⟩]
        else ![⟨62312,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62202,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62313,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,5,3,4]⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumPilot1041
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1041

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62107,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,2,3,4,5]⟩,⟨60506,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,3,4,5]⟩,⟨62109,![0,1,2,3,4,5]⟩,⟨62110,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60505,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 5,[⟨0,4969,5,true,true,62105⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,3,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62101,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,4,5]⟩,⟨62113,![0,1,2,3,4,5]⟩,⟨60508,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60507,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 4,[⟨1,4970,4,true,true,62101⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 4,[⟨2,4975,4,true,true,60501⟩,⟨3,4976,6,false,false,60513⟩]⟩,
   ⟨.column 5,[⟨4,4979,5,false,false,60504⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 3) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨60539,![0,1,2,3,5,4]⟩,⟨60541,![0,1,2,3,5,4]⟩,⟨60543,![0,1,2,3,5,4]⟩,⟨60545,![0,1,2,3,5,4]⟩,⟨60547,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨60540,![0,1,2,3,5,4]⟩,⟨60542,![0,1,2,3,5,4]⟩,⟨60544,![0,1,2,3,5,4]⟩,⟨60546,![0,1,2,3,5,4]⟩,⟨60548,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 4,[⟨5,4982,4,false,false,60517⟩,⟨6,4983,6,false,false,60545⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 5 2) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,4,5]⟩,⟨62103,![0,1,2,3,4,5]⟩,⟨62104,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62101,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 1,[⟨91,5248,5,false,false,12⟩,⟨92,5249,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨93,5252,5,true,false,402⟩]⟩,
   ⟨.face 4,[⟨94,5255,6,true,true,60501⟩]⟩,
   ⟨.face 9,[⟨95,5260,5,false,false,60⟩,⟨96,5261,6,true,true,60501⟩]⟩,
   ⟨.face 12,[⟨97,5266,6,true,true,60501⟩]⟩,
   ⟨.face 13,[⟨98,5271,6,true,true,60501⟩]⟩,
   ⟨.face 16,[⟨99,5274,6,true,true,60501⟩]⟩,
   ⟨.face 17,[⟨100,5277,6,true,true,60501⟩]⟩,
   ⟨.face 24,[⟨101,5282,6,true,true,60501⟩]⟩,
   ⟨.face 25,[⟨102,5287,6,true,true,60501⟩]⟩,
   ⟨.face 28,[⟨103,5294,6,true,true,60501⟩]⟩,
   ⟨.face 40,[⟨104,5297,6,true,true,60501⟩]⟩,
   ⟨.face 41,[⟨105,5302,5,false,false,60⟩,⟨106,5303,6,true,true,60501⟩]⟩,
   ⟨.face 42,[⟨107,5308,5,false,false,66⟩]⟩,
   ⟨.face 48,[⟨108,5311,6,true,true,60501⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 91 18) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover3, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumStress1041
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1041

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame97 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,4,5]⟩,⟨60774,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60773,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 1,[⟨394,6084,1,false,false,8⟩,⟨395,6085,1,true,false,392⟩,⟨396,6086,6,true,true,60773⟩]⟩,
   ⟨.face 4,[⟨397,6087,1,false,false,26⟩,⟨398,6088,6,true,true,60773⟩]⟩,
   ⟨.face 5,[⟨399,6089,1,false,false,32⟩,⟨400,6090,6,true,true,60773⟩]⟩,
   ⟨.face 8,[⟨401,6091,1,false,false,50⟩,⟨402,6092,1,true,false,434⟩,⟨403,6093,6,true,true,60773⟩]⟩,
   ⟨.face 9,[⟨404,6094,1,false,false,56⟩,⟨405,6095,1,true,false,440⟩,⟨406,6096,6,true,true,60773⟩]⟩,
   ⟨.face 12,[⟨407,6097,1,false,false,74⟩,⟨408,6098,6,true,true,60773⟩]⟩,
   ⟨.face 13,[⟨409,6099,1,false,false,80⟩,⟨410,6100,6,true,true,60773⟩]⟩,
   ⟨.face 16,[⟨411,6101,1,false,false,98⟩,⟨412,6102,6,true,true,60773⟩]⟩,
   ⟨.face 17,[⟨413,6103,1,false,false,104⟩,⟨414,6104,6,true,true,60773⟩]⟩,
   ⟨.face 20,[⟨415,6105,1,false,false,122⟩,⟨416,6106,6,true,true,60773⟩]⟩,
   ⟨.face 21,[⟨417,6107,1,false,false,128⟩,⟨418,6108,6,true,true,60773⟩]⟩,
   ⟨.face 24,[⟨419,6109,1,false,false,146⟩,⟨420,6110,6,true,true,60773⟩]⟩,
   ⟨.face 25,[⟨421,6111,1,false,false,152⟩,⟨422,6112,6,true,true,60773⟩]⟩,
   ⟨.face 28,[⟨423,6113,1,false,false,170⟩,⟨424,6114,6,true,true,60773⟩]⟩,
   ⟨.face 29,[⟨425,6115,1,false,false,176⟩,⟨426,6116,6,true,true,60773⟩]⟩,
   ⟨.face 32,[⟨427,6121,1,false,false,194⟩,⟨428,6122,6,true,true,60773⟩]⟩,
   ⟨.face 40,[⟨429,6125,1,false,false,242⟩]⟩,
   ⟨.face 41,[⟨430,6128,1,false,false,248⟩]⟩,
   ⟨.face 42,[⟨431,6132,1,false,false,242⟩,⟨432,6133,5,false,true,156019⟩]⟩,
   ⟨.face 44,[⟨433,6138,1,false,false,266⟩,⟨434,6139,6,true,true,60773⟩]⟩,
   ⟨.face 45,[⟨435,6142,1,false,false,272⟩]⟩,
   ⟨.face 48,[⟨436,6146,1,false,false,290⟩,⟨437,6147,5,false,true,156043⟩]⟩,
   ⟨.face 50,[⟨438,6150,1,false,false,290⟩]⟩,
   ⟨.face 56,[⟨439,6156,1,false,false,338⟩,⟨440,6157,5,false,true,156075⟩,⟨441,6158,6,true,true,60773⟩]⟩,
   ⟨.face 57,[⟨442,6161,6,true,true,60773⟩]⟩,
   ⟨.face 58,[⟨443,6163,5,false,true,156083⟩]⟩,
   ⟨.face 60,[⟨444,6166,1,false,false,362⟩]⟩,
   ⟨.face 61,[⟨445,6169,1,false,false,368⟩]⟩]

theorem match97 : passed cols frame97 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 394 52) :=
  (batch columns_checked frame97_checked match97).transport (by decide +kernel)

def frame220 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61827,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,4,5]⟩]
        else ![⟨62311,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61828,![1,2,3,4,5,0]⟩,⟨62503,![1,2,3,4,5,0]⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨62522,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame220_checked : validFrame frame220 = true := by decide +kernel

def groups227 : List Group :=
  [⟨.face 44,[⟨942,7640,1,true,false,650⟩]⟩,
   ⟨.face 45,[⟨943,7643,6,true,true,62097⟩]⟩,
   ⟨.face 53,[⟨944,7646,6,true,true,62097⟩]⟩,
   ⟨.face 59,[⟨945,7649,6,true,true,62097⟩]⟩,
   ⟨.face 60,[⟨946,7652,6,true,true,62097⟩]⟩]

theorem match227 : passed cols frame220 groups227 = true := by decide +kernel

theorem cover227 : Covers (List.range' 942 5) :=
  (batch columns_checked frame220_checked match227).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover97, ``cover227] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumPacked1041_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1041

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,2,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60526,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60556,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩,⟨60580,![0,1,2,3,4,5]⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60555,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩,⟨60579,![0,1,2,3,4,5]⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 0,[⟨7,4986,6,true,true,60555⟩]⟩,
   ⟨.column 4,[⟨8,4987,4,true,true,60526⟩]⟩,
   ⟨.column 5,[⟨9,4990,6,false,false,60580⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 7 3) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,2,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,4,5,3]⟩,⟨60530,![0,1,2,4,5,3]⟩,⟨60544,![0,1,2,4,5,3]⟩,⟨60560,![0,1,2,4,5,3]⟩,⟨60570,![0,1,2,4,5,3]⟩,⟨60582,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60587,![0,1,2,3,5,4]⟩,⟨60589,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,2,4,5,3]⟩,⟨60529,![0,1,2,4,5,3]⟩,⟨60543,![0,1,2,4,5,3]⟩,⟨60559,![0,1,2,4,5,3]⟩,⟨60569,![0,1,2,4,5,3]⟩,⟨60581,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60588,![0,1,2,3,5,4]⟩,⟨60590,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 5,[⟨10,4995,5,false,false,60543⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 10 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,2,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,4,5,3]⟩,⟨60536,![0,1,2,4,5,3]⟩,⟨60548,![0,1,2,4,5,3]⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨60586,![0,1,2,4,5,3]⟩,⟨60590,![0,1,2,4,5,3]⟩,⟨60592,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,4,5,3]⟩,⟨60535,![0,1,2,4,5,3]⟩,⟨60547,![0,1,2,4,5,3]⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨60585,![0,1,2,4,5,3]⟩,⟨60589,![0,1,2,4,5,3]⟩,⟨60591,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 4,[⟨11,5000,4,false,false,60535⟩]⟩,
   ⟨.column 5,[⟨12,5004,3,true,true,63510⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 11 2) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60593,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60595,![0,1,2,3,5,4]⟩,⟨60597,![0,1,2,3,5,4]⟩,⟨60599,![0,1,2,3,5,4]⟩,⟨60601,![0,1,2,3,5,4]⟩,⟨60603,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60594,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60596,![0,1,2,3,5,4]⟩,⟨60598,![0,1,2,3,5,4]⟩,⟨60600,![0,1,2,3,5,4]⟩,⟨60602,![0,1,2,3,5,4]⟩,⟨60604,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 2,[⟨13,5007,2,true,true,60501⟩]⟩,
   ⟨.column 5,[⟨14,5008,6,true,true,60604⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 13 2) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,3,4,5,2]⟩,⟨60593,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60645,![0,1,2,3,5,4]⟩,⟨60647,![0,1,2,3,5,4]⟩,⟨60649,![0,1,2,3,5,4]⟩,⟨60651,![0,1,2,3,5,4]⟩,⟨60653,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,3,4,5,2]⟩,⟨60594,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60646,![0,1,2,3,5,4]⟩,⟨60648,![0,1,2,3,5,4]⟩,⟨60650,![0,1,2,3,5,4]⟩,⟨60652,![0,1,2,3,5,4]⟩,⟨60654,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 2,[⟨15,5011,2,true,true,60517⟩,⟨16,5012,6,true,true,60648⟩]⟩,
   ⟨.column 5,[⟨17,5015,6,true,true,60654⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 15 3) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,4,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,3,4,5,2]⟩,⟨60599,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60650,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60666,![0,1,2,4,5,3]⟩,⟨60672,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60681,![0,1,2,3,5,4]⟩,⟨60683,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,3,4,5,2]⟩,⟨60600,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60649,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60665,![0,1,2,4,5,3]⟩,⟨60671,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60682,![0,1,2,3,5,4]⟩,⟨60684,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 2,[⟨18,5020,2,false,false,60530⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 18 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60535,![0,1,3,4,5,2]⟩,⟨60603,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60654,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60670,![0,1,2,4,5,3]⟩,⟨60678,![0,1,2,4,5,3]⟩,⟨60684,![0,1,2,4,5,3]⟩,⟨60686,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60536,![0,1,3,4,5,2]⟩,⟨60604,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60653,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60669,![0,1,2,4,5,3]⟩,⟨60677,![0,1,2,4,5,3]⟩,⟨60683,![0,1,2,4,5,3]⟩,⟨60685,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 3,[⟨19,5025,6,true,true,60683⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 19 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,8,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,3,4,5,2]⟩,⟨60633,![0,1,3,4,5,2]⟩,⟨60671,![0,1,3,4,5,2]⟩,⟨60705,![0,1,3,4,5,2]⟩,⟨60733,![0,1,3,4,5,2]⟩,⟨60749,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60765,![0,1,2,3,5,4]⟩,⟨60767,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60582,![0,1,3,4,5,2]⟩,⟨60634,![0,1,3,4,5,2]⟩,⟨60672,![0,1,3,4,5,2]⟩,⟨60706,![0,1,3,4,5,2]⟩,⟨60734,![0,1,3,4,5,2]⟩,⟨60750,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60766,![0,1,2,3,5,4]⟩,⟨60768,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 5,[⟨20,5030,5,false,false,60706⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 20 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,1,9,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,3,4,5,2]⟩,⟨60639,![0,1,3,4,5,2]⟩,⟨60681,![0,1,3,4,5,2]⟩,⟨60711,![0,1,3,4,5,2]⟩,⟨60743,![0,1,3,4,5,2]⟩,⟨60759,![0,1,3,4,5,2]⟩,⟨60765,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60771,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,3,4,5,2]⟩,⟨60640,![0,1,3,4,5,2]⟩,⟨60682,![0,1,3,4,5,2]⟩,⟨60712,![0,1,3,4,5,2]⟩,⟨60744,![0,1,3,4,5,2]⟩,⟨60760,![0,1,3,4,5,2]⟩,⟨60766,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60772,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 2,[⟨21,5035,2,true,true,60587⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 21 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60773,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60775,![0,1,2,3,5,4]⟩,⟨60777,![0,1,2,3,5,4]⟩,⟨60779,![0,1,2,3,5,4]⟩,⟨60781,![0,1,2,3,5,4]⟩,⟨60783,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60774,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60776,![0,1,2,3,5,4]⟩,⟨60778,![0,1,2,3,5,4]⟩,⟨60780,![0,1,2,3,5,4]⟩,⟨60782,![0,1,2,3,5,4]⟩,⟨60784,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 5,[⟨22,5038,6,false,false,60783⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 22 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60784,![0,1,2,4,5,3]⟩,⟨60792,![0,1,2,4,5,3]⟩,⟨60802,![0,1,2,4,5,3]⟩,⟨60810,![0,1,2,4,5,3]⟩,⟨60814,![0,1,2,4,5,3]⟩,⟨60818,![0,1,2,4,5,3]⟩,⟨60820,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60783,![0,1,2,4,5,3]⟩,⟨60791,![0,1,2,4,5,3]⟩,⟨60801,![0,1,2,4,5,3]⟩,⟨60809,![0,1,2,4,5,3]⟩,⟨60813,![0,1,2,4,5,3]⟩,⟨60817,![0,1,2,4,5,3]⟩,⟨60819,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 4,[⟨23,5041,4,false,false,60783⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 23 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60518,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60773,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60821,![0,1,2,3,5,4]⟩,⟨60823,![0,1,2,3,5,4]⟩,⟨60825,![0,1,2,3,5,4]⟩,⟨60827,![0,1,2,3,5,4]⟩,⟨60829,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60774,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60822,![0,1,2,3,5,4]⟩,⟨60824,![0,1,2,3,5,4]⟩,⟨60826,![0,1,2,3,5,4]⟩,⟨60828,![0,1,2,3,5,4]⟩,⟨60830,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 1,[⟨24,5044,1,false,false,60517⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 24 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨60526,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60832,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60844,![0,1,2,3,4,5]⟩,⟨60846,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60525,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60831,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,3,4,5]⟩,⟨60845,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 5,[⟨25,5048,1,false,true,66459⟩,⟨26,5049,6,true,true,60843⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 25 2) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,2,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨60556,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60886,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60898,![0,1,2,3,4,5]⟩,⟨60900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60555,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60885,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60897,![0,1,2,3,4,5]⟩,⟨60899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 5,[⟨27,5052,6,false,false,60898⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 27 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,2,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨60578,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60911,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60928,![0,1,2,3,4,5]⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60577,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60912,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60927,![0,1,2,3,4,5]⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 5,[⟨28,5054,1,false,true,67811⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 28 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,2,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60580,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60897,![0,1,3,4,5,2]⟩,⟨60913,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60927,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60932,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60579,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60844,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60898,![0,1,3,4,5,2]⟩,⟨60914,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60928,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 0,[⟨29,5057,6,true,true,60898⟩]⟩,
   ⟨.column 1,[⟨30,5058,1,false,false,60579⟩]⟩,
   ⟨.column 4,[⟨31,5059,4,true,true,60843⟩,⟨32,5060,6,true,true,60928⟩]⟩,
   ⟨.column 5,[⟨33,5070,1,false,true,67819⟩,⟨34,5071,4,false,false,67820⟩,⟨35,5072,4,true,true,67822⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 29 7) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,2,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60590,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60817,![0,1,3,4,5,2]⟩,⟨60853,![0,1,3,4,5,2]⟩,⟨60881,![0,1,3,4,5,2]⟩,⟨60907,![0,1,3,4,5,2]⟩,⟨60923,![0,1,3,4,5,2]⟩,⟨60931,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60936,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60589,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60818,![0,1,3,4,5,2]⟩,⟨60854,![0,1,3,4,5,2]⟩,⟨60882,![0,1,3,4,5,2]⟩,⟨60908,![0,1,3,4,5,2]⟩,⟨60924,![0,1,3,4,5,2]⟩,⟨60932,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60935,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 1,[⟨36,5077,1,true,true,60590⟩]⟩,
   ⟨.column 4,[⟨37,5082,4,false,false,60854⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 36 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,2,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60592,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60819,![0,1,3,4,5,2]⟩,⟨60855,![0,1,3,4,5,2]⟩,⟨60883,![0,1,3,4,5,2]⟩,⟨60909,![0,1,3,4,5,2]⟩,⟨60925,![0,1,3,4,5,2]⟩,⟨60933,![0,1,3,4,5,2]⟩,⟨60935,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60591,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60820,![0,1,3,4,5,2]⟩,⟨60856,![0,1,3,4,5,2]⟩,⟨60884,![0,1,3,4,5,2]⟩,⟨60910,![0,1,3,4,5,2]⟩,⟨60926,![0,1,3,4,5,2]⟩,⟨60934,![0,1,3,4,5,2]⟩,⟨60936,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 3,[⟨38,5085,6,false,false,60935⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 38 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60938,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60937,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 3,[⟨39,5086,2,true,false,62149⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 39 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def groups119 : List Group :=
  [⟨.face 59,[⟨587,6605,2,false,false,357⟩]⟩]

theorem match119 : passed cols frame22 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 587 1) :=
  (batch columns_checked frame22_checked match119).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,3,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62218,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62283,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61008,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62167,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62280,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61007,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 4,[⟨40,5089,6,false,false,62283⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 40 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,3,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60632,![0,2,3,4,5,1]⟩,⟨60810,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60951,![0,1,3,4,5,2]⟩,⟨60979,![0,1,3,4,5,2]⟩,⟨60997,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61016,![0,1,2,4,5,3]⟩,⟨61020,![0,1,2,4,5,3]⟩,⟨61022,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60631,![0,2,3,4,5,1]⟩,⟨60809,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60952,![0,1,3,4,5,2]⟩,⟨60980,![0,1,3,4,5,2]⟩,⟨60998,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61015,![0,1,2,4,5,3]⟩,⟨61019,![0,1,2,4,5,3]⟩,⟨61021,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 2,[⟨41,5092,2,true,true,60810⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 41 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![0,3,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60644,![0,2,3,4,5,1]⟩,⟨60820,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60963,![0,1,3,4,5,2]⟩,⟨60989,![0,1,3,4,5,2]⟩,⟨61009,![0,1,3,4,5,2]⟩,⟨61021,![0,1,3,4,5,2]⟩,⟨61027,![0,1,3,4,5,2]⟩,⟨61029,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60643,![0,2,3,4,5,1]⟩,⟨60819,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60964,![0,1,3,4,5,2]⟩,⟨60990,![0,1,3,4,5,2]⟩,⟨61010,![0,1,3,4,5,2]⟩,⟨61022,![0,1,3,4,5,2]⟩,⟨61028,![0,1,3,4,5,2]⟩,⟨61030,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 3,[⟨42,5096,2,true,false,69177⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 42 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![0,4,7,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60666,![0,2,3,4,5,1]⟩,⟨60836,![0,2,3,4,5,1]⟩,⟨60948,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61033,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61052,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61061,![0,1,2,3,5,4]⟩,⟨61063,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60665,![0,2,3,4,5,1]⟩,⟨60835,![0,2,3,4,5,1]⟩,⟨60947,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61034,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61051,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61062,![0,1,2,3,5,4]⟩,⟨61064,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 1,[⟨43,5101,1,false,false,60665⟩]⟩,
   ⟨.column 5,[⟨44,5106,5,false,false,61034⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 43 2) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![0,5,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60714,![0,2,3,4,5,1]⟩,⟨60882,![0,2,3,4,5,1]⟩,⟨60988,![0,2,3,4,5,1]⟩,⟨61048,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61091,![0,1,3,4,5,2]⟩,⟨61103,![0,1,3,4,5,2]⟩,⟨61109,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61114,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60713,![0,2,3,4,5,1]⟩,⟨60881,![0,2,3,4,5,1]⟩,⟨60987,![0,2,3,4,5,1]⟩,⟨61047,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61092,![0,1,3,4,5,2]⟩,⟨61104,![0,1,3,4,5,2]⟩,⟨61110,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61113,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 4,[⟨45,5109,6,true,true,61113⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 45 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60752,![0,2,3,4,5,1]⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61054,![0,2,3,4,5,1]⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨61118,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61144,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60751,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61053,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61117,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61143,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨46,5111,4,false,true,71647⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 46 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def groups146 : List Group :=
  [⟨.face 46,[⟨671,6859,3,false,false,232⟩]⟩]

theorem match146 : passed cols frame28 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 671 1) :=
  (batch columns_checked frame28_checked match146).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![0,8,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60768,![0,2,3,4,5,1]⟩,⟨60932,![0,2,3,4,5,1]⟩,⟨61026,![0,2,3,4,5,1]⟩,⟨61070,![0,2,3,4,5,1]⟩,⟨61110,![0,2,3,4,5,1]⟩,⟨61134,![0,2,3,4,5,1]⟩,⟨61142,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60767,![0,2,3,4,5,1]⟩,⟨60931,![0,2,3,4,5,1]⟩,⟨61025,![0,2,3,4,5,1]⟩,⟨61069,![0,2,3,4,5,1]⟩,⟨61109,![0,2,3,4,5,1]⟩,⟨61133,![0,2,3,4,5,1]⟩,⟨61141,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61147,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 1,[⟨47,5116,1,true,true,60768⟩]⟩,
   ⟨.column 4,[⟨48,5121,4,false,false,61069⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 47 2) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![0,9,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60772,![0,2,3,4,5,1]⟩,⟨60936,![0,2,3,4,5,1]⟩,⟨61030,![0,2,3,4,5,1]⟩,⟨61074,![0,2,3,4,5,1]⟩,⟨61114,![0,2,3,4,5,1]⟩,⟨61138,![0,2,3,4,5,1]⟩,⟨61146,![0,2,3,4,5,1]⟩,⟨61148,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60771,![0,2,3,4,5,1]⟩,⟨60935,![0,2,3,4,5,1]⟩,⟨61029,![0,2,3,4,5,1]⟩,⟨61073,![0,2,3,4,5,1]⟩,⟨61113,![0,2,3,4,5,1]⟩,⟨61137,![0,2,3,4,5,1]⟩,⟨61145,![0,2,3,4,5,1]⟩,⟨61147,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 2,[⟨49,5126,2,false,false,60935⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 49 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,2,3,4,12],
   fun i b => (if b then ![⟨60501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨61151,![0,1,2,3,5,4]⟩,⟨61153,![0,1,2,3,5,4]⟩,⟨61155,![0,1,2,3,5,4]⟩,⟨61157,![0,1,2,3,5,4]⟩,⟨61159,![0,1,2,3,5,4]⟩,⟨61161,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨61152,![0,1,2,3,5,4]⟩,⟨61154,![0,1,2,3,5,4]⟩,⟨61156,![0,1,2,3,5,4]⟩,⟨61158,![0,1,2,3,5,4]⟩,⟨61160,![0,1,2,3,5,4]⟩,⟨61162,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 2,[⟨50,5129,6,true,true,61156⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 50 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,3,4,5]⟩,⟨61168,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,2,3,4,5]⟩,⟨61167,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 5,[⟨51,5132,6,true,true,61165⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 51 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def groups152 : List Group :=
  [⟨.face 24,[⟨711,6947,0,false,false,145⟩]⟩,
   ⟨.face 28,[⟨712,6948,0,false,false,169⟩]⟩]

theorem match152 : passed cols frame32 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 711 2) :=
  (batch columns_checked frame32_checked match152).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨61182,![0,1,2,4,5,3]⟩,⟨61188,![0,1,2,4,5,3]⟩,⟨61194,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61200,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,2,4,5,3]⟩,⟨61165,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61181,![0,1,2,4,5,3]⟩,⟨61187,![0,1,2,4,5,3]⟩,⟨61193,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61199,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 3,[⟨52,5135,6,true,true,61193⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 52 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def groups157 : List Group :=
  [⟨.face 33,[⟨732,7028,6,false,false,61200⟩]⟩,
   ⟨.face 50,[⟨733,7030,1,false,false,262120⟩]⟩]

theorem match157 : passed cols frame33 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 732 2) :=
  (batch columns_checked frame33_checked match157).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![1,2,4,5,12],
   fun i b => (if b then ![⟨60517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61201,![0,1,2,3,5,4]⟩,⟨61203,![0,1,2,3,5,4]⟩,⟨61205,![0,1,2,3,5,4]⟩,⟨61207,![0,1,2,3,5,4]⟩,⟨61209,![0,1,2,3,5,4]⟩,⟨61211,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60518,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61202,![0,1,2,3,5,4]⟩,⟨61204,![0,1,2,3,5,4]⟩,⟨61206,![0,1,2,3,5,4]⟩,⟨61208,![0,1,2,3,5,4]⟩,⟨61210,![0,1,2,3,5,4]⟩,⟨61212,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 0,[⟨53,5136,6,false,false,61201⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 53 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨60561,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61225,![0,1,3,4,5,2]⟩,⟨62359,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61312,![0,1,2,3,4,5]⟩]
        else ![⟨60562,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61226,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61291,![0,1,2,4,5,3]⟩,⟨62364,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61311,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 1,[⟨54,5139,6,false,false,61292⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 54 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def groups166 : List Group :=
  [⟨.face 48,[⟨780,7167,6,true,true,61311⟩]⟩,
   ⟨.face 53,[⟨781,7170,6,true,true,61311⟩]⟩,
   ⟨.face 56,[⟨782,7173,3,false,false,292⟩]⟩,
   ⟨.face 63,[⟨783,7178,3,false,false,334⟩]⟩]

theorem match166 : passed cols frame35 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 780 4) :=
  (batch columns_checked frame35_checked match166).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,2,8,9,10],
   fun i b => (if b then ![⟨60577,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61241,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61297,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61328,![0,1,2,3,4,5]⟩,⟨61330,![0,1,2,3,4,5]⟩]
        else ![⟨60578,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61242,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61327,![0,1,2,3,4,5]⟩,⟨61329,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 4,[⟨55,5142,4,true,true,61241⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 55 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def groups167 : List Group :=
  [⟨.face 28,[⟨784,7180,0,true,true,293370⟩]⟩]

theorem match167 : passed cols frame36 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 784 1) :=
  (batch columns_checked frame36_checked match167).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61193,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61279,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨61319,![0,1,3,4,5,2]⟩,⟨61327,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61336,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61194,![0,1,3,4,5,2]⟩,⟨62353,![0,1,3,4,5,2]⟩,⟨61280,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61320,![0,1,3,4,5,2]⟩,⟨61328,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61335,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 1,[⟨56,5147,6,false,false,61319⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 56 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def groups168 : List Group :=
  [⟨.face 58,[⟨785,7182,1,false,false,295720⟩]⟩,
   ⟨.face 59,[⟨786,7185,6,false,false,61336⟩]⟩]

theorem match168 : passed cols frame37 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 785 2) :=
  (batch columns_checked frame37_checked match168).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![1,2,10,11,12],
   fun i b => (if b then ![⟨60591,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61199,![0,1,3,4,5,2]⟩,⟨61255,![0,1,3,4,5,2]⟩,⟨61285,![0,1,3,4,5,2]⟩,⟨61311,![0,1,3,4,5,2]⟩,⟨61325,![0,1,3,4,5,2]⟩,⟨61333,![0,1,3,4,5,2]⟩,⟨61335,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60592,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61200,![0,1,3,4,5,2]⟩,⟨61256,![0,1,3,4,5,2]⟩,⟨61286,![0,1,3,4,5,2]⟩,⟨61312,![0,1,3,4,5,2]⟩,⟨61326,![0,1,3,4,5,2]⟩,⟨61334,![0,1,3,4,5,2]⟩,⟨61336,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 0,[⟨57,5150,0,true,true,60591⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 57 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![1,3,4,5,12],
   fun i b => (if b then ![⟨60593,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61150,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61337,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61339,![0,1,2,3,5,4]⟩,⟨61341,![0,1,2,3,5,4]⟩,⟨61343,![0,1,2,3,5,4]⟩,⟨61345,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60594,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61338,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61340,![0,1,2,3,5,4]⟩,⟨61342,![0,1,2,3,5,4]⟩,⟨61344,![0,1,2,3,5,4]⟩,⟨61346,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 2,[⟨58,5151,6,true,true,61340⟩]⟩,
   ⟨.column 5,[⟨59,5154,6,true,true,61346⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 58 2) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![1,3,4,8,12],
   fun i b => (if b then ![⟨60597,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61156,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61340,![0,1,2,4,5,3]⟩,⟨61350,![0,1,2,4,5,3]⟩,⟨61358,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61365,![0,1,2,3,5,4]⟩,⟨61367,![0,1,2,3,5,4]⟩,⟨61369,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60598,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61155,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61339,![0,1,2,4,5,3]⟩,⟨61349,![0,1,2,4,5,3]⟩,⟨61357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61366,![0,1,2,3,5,4]⟩,⟨61368,![0,1,2,3,5,4]⟩,⟨61370,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 3,[⟨60,5159,6,true,true,61366⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 60 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![1,3,4,11,12],
   fun i b => (if b then ![⟨60603,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61346,![0,1,2,4,5,3]⟩,⟨61356,![0,1,2,4,5,3]⟩,⟨61364,![0,1,2,4,5,3]⟩,⟨61370,![0,1,2,4,5,3]⟩,⟨61374,![0,1,2,4,5,3]⟩,⟨61376,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60604,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61161,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61345,![0,1,2,4,5,3]⟩,⟨61355,![0,1,2,4,5,3]⟩,⟨61363,![0,1,2,4,5,3]⟩,⟨61369,![0,1,2,4,5,3]⟩,⟨61373,![0,1,2,4,5,3]⟩,⟨61375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 2,[⟨61,5162,2,true,true,61162⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 61 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover7, ``cover8, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover20, ``cover21, ``cover22, ``cover119, ``cover23, ``cover24, ``cover25, ``cover26, ``cover27, ``cover28, ``cover146, ``cover29, ``cover30, ``cover31, ``cover32, ``cover152, ``cover33, ``cover157, ``cover34, ``cover35, ``cover166, ``cover36, ``cover167, ``cover37, ``cover168, ``cover38, ``cover39, ``cover40, ``cover41] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame42 : Frame :=
  ⟨![1,4,6,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61224,![0,2,3,4,5,1]⟩,⟨61352,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61447,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61484,![0,1,2,4,5,3]⟩,⟨61490,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61499,![0,1,2,3,5,4]⟩,⟨61501,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61223,![0,2,3,4,5,1]⟩,⟨61351,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61448,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61483,![0,1,2,4,5,3]⟩,⟨61489,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61500,![0,1,2,3,5,4]⟩,⟨61502,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 2,[⟨62,5167,2,false,false,61223⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 62 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![1,4,8,9,12],
   fun i b => (if b then ![⟨60671,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61246,![0,2,3,4,5,1]⟩,⟨61366,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61461,![0,1,3,4,5,2]⟩,⟨61489,![0,1,3,4,5,2]⟩,⟨61505,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61521,![0,1,2,3,5,4]⟩,⟨61523,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60672,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61245,![0,2,3,4,5,1]⟩,⟨61365,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61462,![0,1,3,4,5,2]⟩,⟨61490,![0,1,3,4,5,2]⟩,⟨61506,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61522,![0,1,2,3,5,4]⟩,⟨61524,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 5,[⟨63,5172,5,false,false,61462⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 63 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![2,3,4,5,12],
   fun i b => (if b then ![⟨60773,![1,2,3,4,5,0]⟩,⟨61149,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61609,![0,1,2,3,5,4]⟩,⟨61611,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61613,![0,1,2,3,5,4]⟩,⟨61615,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60774,![1,2,3,4,5,0]⟩,⟨61150,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61610,![0,1,2,3,5,4]⟩,⟨61612,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61614,![0,1,2,3,5,4]⟩,⟨61616,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 0,[⟨64,5173,6,false,false,61609⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 64 1) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![2,3,4,11,12],
   fun i b => (if b then ![⟨60783,![1,2,3,4,5,0]⟩,⟨61161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61616,![0,1,2,4,5,3]⟩,⟨61626,![0,1,2,4,5,3]⟩,⟨61634,![0,1,2,4,5,3]⟩,⟨61638,![0,1,2,4,5,3]⟩,⟨61642,![0,1,2,4,5,3]⟩,⟨61644,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60784,![1,2,3,4,5,0]⟩,⟨61162,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61615,![0,1,2,4,5,3]⟩,⟨61625,![0,1,2,4,5,3]⟩,⟨61633,![0,1,2,4,5,3]⟩,⟨61637,![0,1,2,4,5,3]⟩,⟨61641,![0,1,2,4,5,3]⟩,⟨61643,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 3,[⟨65,5176,6,true,true,61641⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 65 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,3,4,5]⟩,⟨61648,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 5,[⟨66,5177,1,true,false,62202⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 66 1) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![2,3,6,11,12],
   fun i b => (if b then ![⟨60801,![1,2,3,4,5,0]⟩,⟨61179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61625,![0,1,3,4,5,2]⟩,⟨61649,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61666,![0,1,2,4,5,3]⟩,⟨61670,![0,1,2,4,5,3]⟩,⟨61674,![0,1,2,4,5,3]⟩,⟨61676,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60802,![1,2,3,4,5,0]⟩,⟨61180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61626,![0,1,3,4,5,2]⟩,⟨61650,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61665,![0,1,2,4,5,3]⟩,⟨61669,![0,1,2,4,5,3]⟩,⟨61673,![0,1,2,4,5,3]⟩,⟨61675,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.column 3,[⟨67,5180,6,false,false,61674⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 67 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![2,4,5,11,12],
   fun i b => (if b then ![⟨60829,![1,2,3,4,5,0]⟩,⟨61211,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61616,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61704,![0,1,2,4,5,3]⟩,⟨61712,![0,1,2,4,5,3]⟩,⟨61716,![0,1,2,4,5,3]⟩,⟨61720,![0,1,2,4,5,3]⟩,⟨61722,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60830,![1,2,3,4,5,0]⟩,⟨61212,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61615,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61703,![0,1,2,4,5,3]⟩,⟨61711,![0,1,2,4,5,3]⟩,⟨61715,![0,1,2,4,5,3]⟩,⟨61719,![0,1,2,4,5,3]⟩,⟨61721,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.column 3,[⟨68,5181,6,false,false,61720⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 68 1) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![2,4,8,9,11],
   fun i b => (if b then ![⟨60843,![1,2,3,4,5,0]⟩,⟨61243,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61735,![0,1,3,4,5,2]⟩,⟨61751,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61765,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61770,![0,1,2,3,4,5]⟩]
        else ![⟨60844,![1,2,3,4,5,0]⟩,⟨61244,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61736,![0,1,3,4,5,2]⟩,⟨61752,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61766,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.column 0,[⟨69,5182,6,false,false,61735⟩,⟨70,5183,6,true,true,61736⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 69 2) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![2,4,9,11,12],
   fun i b => (if b then ![⟨60853,![1,2,3,4,5,0]⟩,⟨61253,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61642,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61719,![0,1,3,4,5,2]⟩,⟨61745,![0,1,3,4,5,2]⟩,⟨61761,![0,1,3,4,5,2]⟩,⟨61769,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61774,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60854,![1,2,3,4,5,0]⟩,⟨61254,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61641,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61720,![0,1,3,4,5,2]⟩,⟨61746,![0,1,3,4,5,2]⟩,⟨61762,![0,1,3,4,5,2]⟩,⟨61770,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61773,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.column 1,[⟨71,5188,1,true,true,61253⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 71 1) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,2,3,4,5]⟩,⟨61788,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61787,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.column 5,[⟨72,5189,1,true,false,62202⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 72 1) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![2,5,6,11,12],
   fun i b => (if b then ![⟨60865,![1,2,3,4,5,0]⟩,⟨61265,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61650,![0,2,3,4,5,1]⟩,⟨61704,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61782,![0,1,2,4,5,3]⟩,⟨61786,![0,1,2,4,5,3]⟩,⟨61790,![0,1,2,4,5,3]⟩,⟨61792,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60866,![1,2,3,4,5,0]⟩,⟨61266,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61649,![0,2,3,4,5,1]⟩,⟨61703,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61781,![0,1,2,4,5,3]⟩,⟨61785,![0,1,2,4,5,3]⟩,⟨61789,![0,1,2,4,5,3]⟩,⟨61791,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.column 3,[⟨73,5190,6,false,false,61790⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 73 1) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![2,6,8,9,11],
   fun i b => (if b then ![⟨60897,![1,2,3,4,5,0]⟩,⟨61299,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61736,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61813,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61827,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61832,![0,1,2,3,4,5]⟩]
        else ![⟨60898,![1,2,3,4,5,0]⟩,⟨61300,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61735,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61814,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61828,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61831,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.column 1,[⟨74,5191,6,true,true,61814⟩]⟩,
   ⟨.column 4,[⟨75,5194,6,true,true,61828⟩]⟩,
   ⟨.column 5,[⟨76,5200,1,true,false,83809⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 74 3) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![2,6,9,11,12],
   fun i b => (if b then ![⟨60907,![1,2,3,4,5,0]⟩,⟨61309,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61674,![0,2,3,4,5,1]⟩,⟨61746,![0,2,3,4,5,1]⟩,⟨61790,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61823,![0,1,3,4,5,2]⟩,⟨61831,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61836,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60908,![1,2,3,4,5,0]⟩,⟨61310,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61673,![0,2,3,4,5,1]⟩,⟨61745,![0,2,3,4,5,1]⟩,⟨61789,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61824,![0,1,3,4,5,2]⟩,⟨61832,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61835,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.column 1,[⟨77,5205,1,false,false,61310⟩,⟨78,5206,6,false,false,61823⟩]⟩,
   ⟨.column 4,[⟨79,5213,4,true,true,61746⟩,⟨80,5214,6,true,true,61835⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 77 4) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![2,6,10,11,12],
   fun i b => (if b then ![⟨60909,![1,2,3,4,5,0]⟩,⟨61311,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61676,![0,2,3,4,5,1]⟩,⟨61748,![0,2,3,4,5,1]⟩,⟨61792,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61825,![0,1,3,4,5,2]⟩,⟨61833,![0,1,3,4,5,2]⟩,⟨61835,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60910,![1,2,3,4,5,0]⟩,⟨61312,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61675,![0,2,3,4,5,1]⟩,⟨61747,![0,2,3,4,5,1]⟩,⟨61791,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61826,![0,1,3,4,5,2]⟩,⟨61834,![0,1,3,4,5,2]⟩,⟨61836,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.column 3,[⟨81,5217,3,false,false,61675⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 81 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![2,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61319,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61684,![0,2,3,4,5,1]⟩,⟨62466,![0,2,3,4,5,1]⟩,⟨61800,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61837,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61846,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨61320,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61683,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61799,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨61838,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61845,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.column 1,[⟨82,5223,1,true,true,61319⟩,⟨83,5224,5,true,true,84410⟩]⟩,
   ⟨.column 3,[⟨84,5228,3,true,true,61684⟩,⟨85,5229,5,true,false,84421⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 82 4) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![2,9,10,11,12],
   fun i b => (if b then ![⟨60935,![1,2,3,4,5,0]⟩,⟨61335,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61694,![0,2,3,4,5,1]⟩,⟨61774,![0,2,3,4,5,1]⟩,⟨61810,![0,2,3,4,5,1]⟩,⟨61836,![0,2,3,4,5,1]⟩,⟨61846,![0,2,3,4,5,1]⟩,⟨61848,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60936,![1,2,3,4,5,0]⟩,⟨61336,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61693,![0,2,3,4,5,1]⟩,⟨61773,![0,2,3,4,5,1]⟩,⟨61809,![0,2,3,4,5,1]⟩,⟨61835,![0,2,3,4,5,1]⟩,⟨61845,![0,2,3,4,5,1]⟩,⟨61847,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.column 1,[⟨86,5234,1,false,false,61336⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 86 1) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![3,9,10,11,12],
   fun i b => (if b then ![⟨61029,![1,2,3,4,5,0]⟩,⟨61441,![1,2,3,4,5,0]⟩,⟨61693,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61914,![0,2,3,4,5,1]⟩,⟨61950,![0,2,3,4,5,1]⟩,⟨61970,![0,2,3,4,5,1]⟩,⟨61980,![0,2,3,4,5,1]⟩,⟨61982,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61030,![1,2,3,4,5,0]⟩,⟨61442,![1,2,3,4,5,0]⟩,⟨61694,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61913,![0,2,3,4,5,1]⟩,⟨61949,![0,2,3,4,5,1]⟩,⟨61969,![0,2,3,4,5,1]⟩,⟨61979,![0,2,3,4,5,1]⟩,⟨61981,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.column 3,[⟨87,5238,2,true,false,87113⟩]⟩,
   ⟨.column 4,[⟨88,5242,5,false,true,87127⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 87 2) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![5,9,10,11,12],
   fun i b => (if b then ![⟨61113,![1,2,3,4,5,0]⟩,⟨61571,![1,2,3,4,5,0]⟩,⟨61809,![1,2,3,4,5,0]⟩,⟨61949,![1,2,3,4,5,0]⟩,⟨62021,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62076,![0,2,3,4,5,1]⟩,⟨62086,![0,2,3,4,5,1]⟩,⟨62088,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61114,![1,2,3,4,5,0]⟩,⟨61572,![1,2,3,4,5,0]⟩,⟨61810,![1,2,3,4,5,0]⟩,⟨61950,![1,2,3,4,5,0]⟩,⟨62022,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62075,![0,2,3,4,5,1]⟩,⟨62085,![0,2,3,4,5,1]⟩,⟨62087,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.column 3,[⟨89,5244,2,true,false,90317⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 89 1) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![7,8,10,11,12],
   fun i b => (if b then ![⟨61143,![1,2,3,4,5,0]⟩,⟨61603,![1,2,3,4,5,0]⟩,⟨61843,![1,2,3,4,5,0]⟩,⟨61977,![1,2,3,4,5,0]⟩,⟨62051,![1,2,3,4,5,0]⟩,⟨62083,![1,2,3,4,5,0]⟩,⟨62093,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62099,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61144,![1,2,3,4,5,0]⟩,⟨61604,![1,2,3,4,5,0]⟩,⟨61844,![1,2,3,4,5,0]⟩,⟨61978,![1,2,3,4,5,0]⟩,⟨62052,![1,2,3,4,5,0]⟩,⟨62084,![1,2,3,4,5,0]⟩,⟨62094,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.column 0,[⟨90,5247,6,false,false,62093⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 90 1) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62106,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 2,[⟨109,5312,4,false,true,401⟩,⟨110,5313,4,true,true,17⟩,⟨111,5314,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨112,5315,4,false,true,413⟩,⟨113,5316,6,false,false,60504⟩]⟩,
   ⟨.face 6,[⟨114,5317,4,false,true,425⟩]⟩,
   ⟨.face 8,[⟨115,5318,4,false,true,437⟩,⟨116,5319,4,true,true,53⟩,⟨117,5320,6,false,false,60504⟩]⟩,
   ⟨.face 10,[⟨118,5321,4,false,true,449⟩,⟨119,5322,4,true,true,65⟩,⟨120,5323,6,false,false,60504⟩]⟩,
   ⟨.face 12,[⟨121,5324,4,false,true,461⟩,⟨122,5325,4,true,true,77⟩,⟨123,5326,6,false,false,60504⟩,⟨124,5327,6,true,true,60503⟩]⟩,
   ⟨.face 14,[⟨125,5328,4,false,true,473⟩,⟨126,5329,4,true,true,89⟩,⟨127,5330,6,false,false,60504⟩]⟩,
   ⟨.face 17,[⟨128,5333,4,true,true,11⟩]⟩,
   ⟨.face 19,[⟨129,5336,4,true,true,23⟩]⟩,
   ⟨.face 25,[⟨130,5339,4,true,true,59⟩]⟩,
   ⟨.face 27,[⟨131,5342,4,true,true,71⟩]⟩,
   ⟨.face 32,[⟨132,5345,4,false,true,581⟩,⟨133,5346,6,false,false,60504⟩]⟩,
   ⟨.face 34,[⟨134,5349,4,true,true,209⟩]⟩,
   ⟨.face 40,[⟨135,5352,4,true,true,245⟩,⟨136,5353,6,true,true,60503⟩]⟩,
   ⟨.face 42,[⟨137,5356,6,true,true,60503⟩]⟩,
   ⟨.face 44,[⟨138,5359,6,false,false,60504⟩]⟩,
   ⟨.face 48,[⟨139,5362,6,true,true,60503⟩]⟩,
   ⟨.face 50,[⟨140,5365,6,true,true,60503⟩]⟩,
   ⟨.face 52,[⟨141,5368,4,true,true,221⟩,⟨142,5369,6,true,true,60503⟩]⟩,
   ⟨.face 54,[⟨143,5372,6,true,true,60503⟩]⟩,
   ⟨.face 56,[⟨144,5377,4,true,true,245⟩,⟨145,5378,6,false,false,60504⟩,⟨146,5379,6,true,true,60503⟩]⟩,
   ⟨.face 58,[⟨147,5382,4,true,true,257⟩,⟨148,5383,6,true,true,60503⟩]⟩,
   ⟨.face 60,[⟨149,5388,4,true,true,269⟩,⟨150,5389,6,false,false,60504⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 109 42) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,2,3,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,3,4,5]⟩,⟨62117,![0,1,2,3,4,5]⟩,⟨60511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 50,[⟨151,5394,6,false,false,60512⟩]⟩]

theorem match63 : passed cols frame63 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 151 1) :=
  (batch columns_checked frame63_checked match63).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62110,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62114,![0,1,2,3,5,4]⟩,⟨62116,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 0,[⟨152,5397,5,false,false,6⟩]⟩,
   ⟨.face 28,[⟨153,5402,6,true,true,60513⟩]⟩,
   ⟨.face 49,[⟨154,5405,6,true,true,60513⟩]⟩,
   ⟨.face 50,[⟨155,5408,5,false,false,114⟩]⟩,
   ⟨.face 56,[⟨156,5411,6,true,true,60513⟩]⟩]

theorem match64 : passed cols frame64 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 152 5) :=
  (batch columns_checked frame64_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,2,3,5,4]⟩,⟨62117,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨62111,![0,1,2,3,5,4]⟩,⟨62113,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 12,[⟨157,5418,4,true,true,77⟩]⟩,
   ⟨.face 28,[⟨158,5425,4,true,true,77⟩]⟩,
   ⟨.face 33,[⟨159,5427,0,false,false,95560⟩]⟩,
   ⟨.face 40,[⟨160,5430,4,true,true,245⟩,⟨161,5431,6,true,true,60515⟩]⟩,
   ⟨.face 49,[⟨162,5434,6,false,false,60516⟩]⟩,
   ⟨.face 50,[⟨163,5437,6,false,false,60516⟩]⟩,
   ⟨.face 56,[⟨164,5442,4,true,true,245⟩,⟨165,5443,6,false,false,60516⟩]⟩,
   ⟨.face 60,[⟨166,5448,4,true,true,269⟩,⟨167,5449,6,true,true,60515⟩]⟩]

theorem match65 : passed cols frame65 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 157 11) :=
  (batch columns_checked frame65_checked match65).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,3,4,5]⟩,⟨62119,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,4,5]⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 1,[⟨168,5450,3,false,false,10⟩,⟨169,5451,3,true,false,394⟩,⟨170,5452,6,true,true,60517⟩]⟩,
   ⟨.face 4,[⟨171,5455,3,true,false,412⟩]⟩,
   ⟨.face 5,[⟨172,5458,3,true,false,418⟩,⟨173,5459,6,true,true,60517⟩]⟩,
   ⟨.face 16,[⟨174,5464,4,true,true,95882⟩,⟨175,5465,6,true,true,60517⟩]⟩,
   ⟨.face 24,[⟨176,5468,6,true,true,60517⟩]⟩,
   ⟨.face 33,[⟨177,5473,3,false,false,202⟩,⟨178,5474,6,true,true,60517⟩]⟩,
   ⟨.face 41,[⟨179,5477,6,true,true,60517⟩]⟩,
   ⟨.face 42,[⟨180,5482,3,false,false,208⟩]⟩,
   ⟨.face 43,[⟨181,5487,3,false,false,214⟩,⟨182,5488,6,false,false,60518⟩]⟩,
   ⟨.face 44,[⟨183,5493,3,false,false,220⟩]⟩,
   ⟨.face 45,[⟨184,5498,3,false,false,226⟩]⟩,
   ⟨.face 46,[⟨185,5505,3,false,false,232⟩]⟩,
   ⟨.face 48,[⟨186,5510,6,true,true,60517⟩]⟩,
   ⟨.face 56,[⟨187,5515,3,false,false,292⟩]⟩,
   ⟨.face 62,[⟨188,5524,3,false,false,328⟩]⟩]

theorem match66 : passed cols frame66 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 168 21) :=
  (batch columns_checked frame66_checked match66).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62123,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62126,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 9,[⟨189,5525,5,false,true,444⟩,⟨190,5526,5,true,true,60⟩,⟨191,5527,6,false,false,60530⟩,⟨192,5528,6,true,true,60529⟩]⟩,
   ⟨.face 10,[⟨193,5531,5,true,true,66⟩]⟩,
   ⟨.face 13,[⟨194,5533,2,false,false,97940⟩]⟩,
   ⟨.face 24,[⟨195,5536,6,false,false,60530⟩]⟩,
   ⟨.face 25,[⟨196,5539,6,false,false,60530⟩]⟩,
   ⟨.face 33,[⟨197,5544,5,true,true,12⟩,⟨198,5545,6,false,false,60530⟩]⟩,
   ⟨.face 43,[⟨199,5548,5,true,true,72⟩]⟩,
   ⟨.face 44,[⟨200,5550,2,false,false,98192⟩]⟩,
   ⟨.face 45,[⟨201,5554,2,false,false,98196⟩,⟨202,5555,6,false,false,60530⟩]⟩,
   ⟨.face 56,[⟨203,5560,5,true,true,150⟩,⟨204,5561,6,false,false,60530⟩]⟩,
   ⟨.face 57,[⟨205,5564,5,true,true,156⟩]⟩]

theorem match67 : passed cols frame67 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 189 17) :=
  (batch columns_checked frame67_checked match67).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover42, ``cover43, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover62, ``cover63, ``cover64, ``cover65, ``cover66, ``cover67] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame68 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 8,[⟨206,5567,3,false,false,4⟩]⟩,
   ⟨.face 13,[⟨207,5572,3,false,false,34⟩]⟩,
   ⟨.face 33,[⟨208,5573,3,false,false,202⟩,⟨209,5574,6,false,false,60536⟩,⟨210,5575,6,true,true,60535⟩]⟩,
   ⟨.face 44,[⟨211,5578,3,false,false,220⟩]⟩,
   ⟨.face 45,[⟨212,5581,3,false,false,226⟩,⟨213,5582,6,false,false,60536⟩]⟩,
   ⟨.face 49,[⟨214,5584,4,true,true,99534⟩]⟩,
   ⟨.face 56,[⟨215,5587,6,true,true,60535⟩]⟩]

theorem match68 : passed cols frame68 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 206 10) :=
  (batch columns_checked frame68_checked match68).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62136,![0,1,2,3,4,5]⟩,⟨60543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 0,[⟨216,5588,4,false,false,5⟩]⟩,
   ⟨.face 12,[⟨217,5589,4,false,false,77⟩,⟨218,5590,6,true,true,60543⟩]⟩,
   ⟨.face 14,[⟨219,5591,6,true,true,60543⟩]⟩,
   ⟨.face 48,[⟨220,5594,6,true,true,60543⟩]⟩]

theorem match69 : passed cols frame69 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 216 5) :=
  (batch columns_checked frame69_checked match69).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62120,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,5,4]⟩,⟨62134,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62137,![0,1,2,3,4,5]⟩,⟨60546,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60545,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 20,[⟨221,5597,3,false,true,508⟩,⟨222,5598,6,false,false,60546⟩]⟩,
   ⟨.face 29,[⟨223,5603,3,true,true,130⟩]⟩,
   ⟨.face 42,[⟨224,5610,3,true,true,208⟩]⟩,
   ⟨.face 48,[⟨225,5613,6,false,false,60546⟩]⟩,
   ⟨.face 50,[⟨226,5618,3,true,true,304⟩]⟩,
   ⟨.face 56,[⟨227,5621,6,false,false,60546⟩]⟩,
   ⟨.face 58,[⟨228,5626,3,true,true,304⟩,⟨229,5627,6,true,true,60545⟩]⟩,
   ⟨.face 60,[⟨230,5632,3,true,true,316⟩]⟩]

theorem match70 : passed cols frame70 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 221 10) :=
  (batch columns_checked frame70_checked match70).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,3,5,4]⟩,⟨62133,![0,1,2,3,5,4]⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨62136,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60548,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60547,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 48,[⟨231,5636,4,false,false,103020⟩]⟩,
   ⟨.face 56,[⟨232,5640,4,false,false,103132⟩]⟩]

theorem match71 : passed cols frame71 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 231 2) :=
  (batch columns_checked frame71_checked match71).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,2,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,3,5,4]⟩,⟨62141,![0,1,2,3,5,4]⟩,⟨62143,![0,1,2,3,5,4]⟩,⟨60561,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60566,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60552,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60562,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 33,[⟨233,5643,6,true,true,60565⟩]⟩,
   ⟨.face 48,[⟨234,5647,4,false,false,106892⟩]⟩]

theorem match72 : passed cols frame72 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 233 2) :=
  (batch columns_checked frame72_checked match72).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60578,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,4,5,3]⟩,⟨62126,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62146,![0,1,2,4,5,3]⟩,⟨60577,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 8,[⟨235,5650,5,false,false,54⟩]⟩,
   ⟨.face 28,[⟨236,5654,2,true,true,112490⟩,⟨237,5655,6,true,true,60587⟩]⟩,
   ⟨.face 42,[⟨238,5660,5,false,false,66⟩]⟩,
   ⟨.face 57,[⟨239,5663,6,true,true,60587⟩]⟩,
   ⟨.face 60,[⟨240,5665,2,true,true,112810⟩]⟩]

theorem match73 : passed cols frame73 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 235 6) :=
  (batch columns_checked frame73_checked match73).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60590,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62136,![0,1,2,4,5,3]⟩,⟨62143,![0,1,2,4,5,3]⟩,⟨62147,![0,1,2,4,5,3]⟩,⟨60579,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 8,[⟨241,5670,4,true,true,53⟩,⟨242,5671,6,false,false,60590⟩]⟩,
   ⟨.face 24,[⟨243,5676,4,true,true,53⟩,⟨244,5677,6,false,false,60590⟩]⟩,
   ⟨.face 32,[⟨245,5682,4,true,true,197⟩,⟨246,5683,6,false,false,60590⟩]⟩,
   ⟨.face 41,[⟨247,5686,6,false,false,60590⟩]⟩,
   ⟨.face 42,[⟨248,5691,4,true,true,257⟩,⟨249,5692,6,false,false,60590⟩]⟩,
   ⟨.face 43,[⟨250,5697,6,false,false,60590⟩]⟩,
   ⟨.face 44,[⟨251,5699,2,true,true,113322⟩]⟩,
   ⟨.face 48,[⟨252,5704,4,true,true,197⟩,⟨253,5705,6,false,false,60590⟩]⟩,
   ⟨.face 57,[⟨254,5710,4,true,true,251⟩,⟨255,5711,6,false,false,60590⟩]⟩,
   ⟨.face 58,[⟨256,5714,6,false,false,60590⟩]⟩,
   ⟨.face 60,[⟨257,5717,4,true,true,269⟩]⟩]

theorem match74 : passed cols frame74 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 241 17) :=
  (batch columns_checked frame74_checked match74).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,4,5,3]⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨60562,![0,1,2,4,5,3]⟩,⟨60572,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60531,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60561,![0,1,2,4,5,3]⟩,⟨60571,![0,1,2,4,5,3]⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 24,[⟨258,5720,6,true,true,60591⟩]⟩,
   ⟨.face 28,[⟨259,5725,3,false,false,124⟩]⟩,
   ⟨.face 49,[⟨260,5727,0,true,true,114026⟩]⟩,
   ⟨.face 60,[⟨261,5730,3,false,false,316⟩,⟨262,5731,6,false,false,60592⟩]⟩]

theorem match75 : passed cols frame75 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 258 5) :=
  (batch columns_checked frame75_checked match75).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60594,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60593,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 1,[⟨263,5732,2,true,true,9⟩,⟨264,5733,6,false,false,60594⟩]⟩,
   ⟨.face 2,[⟨265,5734,2,true,true,15⟩]⟩,
   ⟨.face 3,[⟨266,5735,2,true,true,21⟩]⟩,
   ⟨.face 16,[⟨267,5736,2,true,true,99⟩]⟩,
   ⟨.face 17,[⟨268,5737,2,true,true,105⟩]⟩,
   ⟨.face 18,[⟨269,5738,2,true,true,111⟩]⟩,
   ⟨.face 19,[⟨270,5739,2,true,true,117⟩]⟩,
   ⟨.face 24,[⟨271,5742,2,true,true,147⟩]⟩,
   ⟨.face 32,[⟨272,5743,2,true,true,195⟩]⟩,
   ⟨.face 33,[⟨273,5744,2,true,true,201⟩]⟩,
   ⟨.face 34,[⟨274,5745,2,true,true,207⟩]⟩,
   ⟨.face 35,[⟨275,5746,2,true,true,213⟩]⟩,
   ⟨.face 40,[⟨276,5749,2,true,true,243⟩]⟩,
   ⟨.face 41,[⟨277,5752,2,true,true,249⟩]⟩,
   ⟨.face 43,[⟨278,5755,2,true,true,261⟩]⟩,
   ⟨.face 47,[⟨279,5757,3,true,false,114213⟩]⟩,
   ⟨.face 48,[⟨280,5758,2,true,true,291⟩]⟩,
   ⟨.face 49,[⟨281,5759,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨282,5760,2,true,true,303⟩]⟩,
   ⟨.face 51,[⟨283,5761,2,true,true,309⟩]⟩,
   ⟨.face 56,[⟨284,5764,2,true,true,339⟩]⟩,
   ⟨.face 59,[⟨285,5767,2,true,true,357⟩]⟩]

theorem match76 : passed cols frame76 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 263 23) :=
  (batch columns_checked frame76_checked match76).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,2,3,4,5]⟩,⟨62153,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62150,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 5,[⟨286,5768,5,false,false,36⟩,⟨287,5769,6,true,true,60597⟩]⟩,
   ⟨.face 13,[⟨288,5772,6,true,true,60597⟩]⟩,
   ⟨.face 20,[⟨289,5775,6,true,true,60597⟩]⟩,
   ⟨.face 21,[⟨290,5778,6,true,true,60597⟩]⟩,
   ⟨.face 45,[⟨291,5781,6,true,true,60597⟩]⟩,
   ⟨.face 46,[⟨292,5786,5,false,false,90⟩]⟩]

theorem match77 : passed cols frame77 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 286 7) :=
  (batch columns_checked frame77_checked match77).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,1,3,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62151,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,3,4,5]⟩,⟨60600,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62154,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 1,[⟨293,5792,5,true,true,115158⟩,⟨294,5793,6,true,true,60599⟩]⟩,
   ⟨.face 13,[⟨295,5798,6,false,false,60600⟩]⟩,
   ⟨.face 44,[⟨296,5803,6,false,false,60600⟩]⟩,
   ⟨.face 45,[⟨297,5809,2,false,false,115656⟩,⟨298,5810,6,false,false,60600⟩]⟩]

theorem match78 : passed cols frame78 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 293 6) :=
  (batch columns_checked frame78_checked match78).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60604,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60603,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 59,[⟨299,5813,2,true,true,357⟩]⟩]

theorem match79 : passed cols frame79 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 299 1) :=
  (batch columns_checked frame79_checked match79).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,1,3,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,2,3,4,5]⟩,⟨62173,![0,1,2,3,4,5]⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 58,[⟨300,5818,6,true,true,60633⟩]⟩]

theorem match80 : passed cols frame80 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 300 1) :=
  (batch columns_checked frame80_checked match80).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62114,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62164,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 53,[⟨301,5821,6,false,false,60636⟩]⟩]

theorem match81 : passed cols frame81 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 301 1) :=
  (batch columns_checked frame81_checked match81).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,4,5,3]⟩,⟨62165,![0,1,2,4,5,3]⟩,⟨62169,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60638,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60637,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 53,[⟨302,5824,6,true,true,60637⟩]⟩,
   ⟨.face 54,[⟨303,5827,6,true,true,60637⟩]⟩]

theorem match82 : passed cols frame82 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 302 2) :=
  (batch columns_checked frame82_checked match82).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,1,3,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62166,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62172,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60640,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨62159,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62170,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,3,4,5]⟩,⟨60639,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 16,[⟨304,5832,6,false,false,60640⟩]⟩,
   ⟨.face 50,[⟨305,5839,6,false,false,60640⟩]⟩]

theorem match83 : passed cols frame83 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 304 2) :=
  (batch columns_checked frame83_checked match83).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,1,3,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62155,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62174,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60642,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,4,5,3]⟩,⟨62167,![0,1,2,4,5,3]⟩,⟨62171,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60641,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 40,[⟨306,5844,6,false,false,60642⟩]⟩,
   ⟨.face 42,[⟨307,5851,6,false,false,60642⟩]⟩,
   ⟨.face 60,[⟨308,5855,4,true,true,126110⟩]⟩]

theorem match84 : passed cols frame84 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 306 3) :=
  (batch columns_checked frame84_checked match84).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60644,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60643,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 59,[⟨309,5858,2,true,true,357⟩]⟩]

theorem match85 : passed cols frame85 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 309 1) :=
  (batch columns_checked frame85_checked match85).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62119,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60648,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62178,![0,1,2,3,4,5]⟩,⟨60647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 5,[⟨310,5859,3,false,false,34⟩,⟨311,5860,6,true,true,60647⟩]⟩,
   ⟨.face 9,[⟨312,5863,6,true,true,60647⟩]⟩,
   ⟨.face 20,[⟨313,5866,6,true,true,60647⟩]⟩,
   ⟨.face 28,[⟨314,5869,6,true,true,60647⟩]⟩,
   ⟨.face 44,[⟨315,5872,3,false,false,220⟩]⟩,
   ⟨.face 45,[⟨316,5877,3,false,false,226⟩,⟨317,5878,3,true,false,610⟩,⟨318,5879,6,true,true,60647⟩]⟩,
   ⟨.face 46,[⟨319,5884,3,false,false,232⟩]⟩]

theorem match86 : passed cols frame86 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 310 10) :=
  (batch columns_checked frame86_checked match86).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62149,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,2,3,4,5]⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62179,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 1,[⟨320,5887,6,false,false,60650⟩]⟩,
   ⟨.face 9,[⟨321,5888,2,false,true,441⟩,⟨322,5889,2,true,true,57⟩,⟨323,5890,6,false,false,60650⟩]⟩,
   ⟨.face 24,[⟨324,5893,2,false,true,531⟩,⟨325,5894,6,false,false,60650⟩]⟩,
   ⟨.face 40,[⟨326,5897,2,true,true,243⟩]⟩,
   ⟨.face 42,[⟨327,5902,2,true,true,255⟩,⟨328,5903,6,true,true,60649⟩]⟩,
   ⟨.face 43,[⟨329,5908,2,true,true,261⟩,⟨330,5909,6,true,true,60649⟩]⟩,
   ⟨.face 44,[⟨331,5914,2,true,true,243⟩,⟨332,5915,6,false,false,60650⟩]⟩,
   ⟨.face 45,[⟨333,5920,2,false,true,633⟩,⟨334,5921,2,true,true,249⟩,⟨335,5922,6,false,false,60650⟩]⟩,
   ⟨.face 46,[⟨336,5927,2,true,true,255⟩]⟩,
   ⟨.face 56,[⟨337,5932,2,true,true,339⟩]⟩,
   ⟨.face 62,[⟨338,5939,2,true,true,351⟩]⟩]

theorem match87 : passed cols frame87 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 320 19) :=
  (batch columns_checked frame87_checked match87).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62182,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60672,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60526,![0,1,3,4,5,2]⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62181,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 0,[⟨339,5944,5,false,false,6⟩]⟩,
   ⟨.face 9,[⟨340,5946,2,false,false,130828⟩]⟩,
   ⟨.face 13,[⟨341,5947,5,false,false,84⟩,⟨342,5948,5,true,false,468⟩,⟨343,5949,6,true,true,60671⟩]⟩,
   ⟨.face 14,[⟨344,5952,6,true,true,60671⟩]⟩,
   ⟨.face 28,[⟨345,5957,5,false,false,174⟩,⟨346,5958,6,true,true,60671⟩]⟩,
   ⟨.face 33,[⟨347,5963,5,false,false,12⟩]⟩,
   ⟨.face 46,[⟨348,5966,5,false,false,90⟩]⟩]

theorem match88 : passed cols frame88 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 339 10) :=
  (batch columns_checked frame88_checked match88).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame89 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60658,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60673,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60678,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62178,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60657,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60674,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60677,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 13,[⟨349,5971,3,true,true,34⟩,⟨350,5972,6,false,false,60678⟩]⟩,
   ⟨.face 37,[⟨351,5973,3,true,true,226⟩,⟨352,5974,6,false,false,60678⟩,⟨353,5975,6,true,true,60677⟩]⟩,
   ⟨.face 40,[⟨354,5978,3,false,true,580⟩]⟩,
   ⟨.face 41,[⟨355,5981,3,false,true,586⟩,⟨356,5982,6,false,false,60678⟩]⟩]

theorem match89 : passed cols frame89 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 349 8) :=
  (batch columns_checked frame89_checked match89).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60664,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60679,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60684,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62155,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60663,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨60680,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60683,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 9,[⟨357,5985,6,true,true,60683⟩]⟩,
   ⟨.face 12,[⟨358,5990,2,false,false,51⟩,⟨359,5991,6,true,true,60683⟩]⟩,
   ⟨.face 13,[⟨360,5996,2,false,false,57⟩,⟨361,5997,6,true,true,60683⟩]⟩,
   ⟨.face 33,[⟨362,6000,6,true,true,60683⟩]⟩,
   ⟨.face 41,[⟨363,6001,2,false,false,249⟩,⟨364,6002,2,true,false,633⟩,⟨365,6003,6,false,false,60684⟩,⟨366,6004,6,true,true,60683⟩]⟩,
   ⟨.face 49,[⟨367,6008,4,true,true,133718⟩]⟩,
   ⟨.face 56,[⟨368,6011,6,true,true,60683⟩]⟩]

theorem match90 : passed cols frame90 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 357 12) :=
  (batch columns_checked frame90_checked match90).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62194,![0,1,2,3,4,5]⟩,⟨60706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62185,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 0,[⟨369,6012,6,false,false,60706⟩]⟩,
   ⟨.face 4,[⟨370,6013,4,false,true,413⟩,⟨371,6014,4,true,true,29⟩]⟩,
   ⟨.face 6,[⟨372,6015,4,true,true,41⟩]⟩,
   ⟨.face 8,[⟨373,6016,4,true,true,53⟩]⟩]

theorem match91 : passed cols frame91 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 369 5) :=
  (batch columns_checked frame91_checked match91).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62159,![0,1,3,4,5,2]⟩,⟨62179,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,4,5]⟩,⟨60712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 8,[⟨374,6019,2,true,true,51⟩]⟩,
   ⟨.face 58,[⟨375,6024,6,true,true,60711⟩]⟩,
   ⟨.face 60,[⟨376,6027,6,false,false,60712⟩]⟩]

theorem match92 : passed cols frame92 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 374 3) :=
  (batch columns_checked frame92_checked match92).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,3,4,5,2]⟩,⟨62172,![0,1,3,4,5,2]⟩,⟨62182,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62200,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 12,[⟨377,6030,5,false,false,78⟩]⟩,
   ⟨.face 16,[⟨378,6035,5,false,false,102⟩]⟩,
   ⟨.face 30,[⟨379,6038,6,true,true,60765⟩]⟩,
   ⟨.face 44,[⟨380,6041,5,false,false,78⟩]⟩,
   ⟨.face 52,[⟨381,6044,5,false,false,126⟩]⟩,
   ⟨.face 54,[⟨382,6049,5,false,false,138⟩]⟩]

theorem match93 : passed cols frame93 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 377 6) :=
  (batch columns_checked frame93_checked match93).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60768,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,3,4,5,2]⟩,⟨62173,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨62199,![0,1,3,4,5,2]⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60767,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 28,[⟨383,6052,4,true,true,77⟩]⟩,
   ⟨.face 48,[⟨384,6057,4,true,true,197⟩]⟩,
   ⟨.face 52,[⟨385,6060,6,false,false,60768⟩]⟩,
   ⟨.face 56,[⟨386,6063,4,true,true,245⟩]⟩,
   ⟨.face 61,[⟨387,6067,6,false,false,60768⟩]⟩,
   ⟨.face 62,[⟨388,6070,4,false,true,665⟩]⟩]

theorem match94 : passed cols frame94 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 383 6) :=
  (batch columns_checked frame94_checked match94).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60673,![0,1,3,4,5,2]⟩,⟨62195,![0,1,3,4,5,2]⟩,⟨60735,![0,1,3,4,5,2]⟩,⟨60751,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60674,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60736,![0,1,3,4,5,2]⟩,⟨60752,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 28,[⟨389,6073,6,true,true,60769⟩]⟩,
   ⟨.face 48,[⟨390,6076,3,false,false,292⟩]⟩,
   ⟨.face 56,[⟨391,6079,3,true,false,676⟩,⟨392,6080,6,true,true,60769⟩]⟩]

theorem match95 : passed cols frame95 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 389 4) :=
  (batch columns_checked frame95_checked match95).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62174,![0,1,3,4,5,2]⟩,⟨60679,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60741,![0,1,3,4,5,2]⟩,⟨60757,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60680,![0,1,3,4,5,2]⟩,⟨62196,![0,1,3,4,5,2]⟩,⟨60742,![0,1,3,4,5,2]⟩,⟨60758,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 28,[⟨393,6083,6,false,false,60772⟩]⟩]

theorem match96 : passed cols frame96 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 393 1) :=
  (batch columns_checked frame96_checked match96).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60776,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62101,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,4,5]⟩,⟨62204,![0,1,2,3,4,5]⟩,⟨62205,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60775,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 3,[⟨446,6170,5,true,true,24⟩]⟩]

theorem match98 : passed cols frame98 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 446 1) :=
  (batch columns_checked frame98_checked match98).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,2,3,5,4]⟩,⟨62207,![0,1,2,3,5,4]⟩,⟨62208,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60784,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60783,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 1,[⟨447,6175,1,false,false,8⟩,⟨448,6176,6,true,true,60783⟩]⟩,
   ⟨.face 17,[⟨449,6181,6,true,true,60783⟩]⟩,
   ⟨.face 33,[⟨450,6182,1,false,false,200⟩,⟨451,6183,6,true,true,60783⟩]⟩,
   ⟨.face 40,[⟨452,6188,1,false,false,242⟩,⟨453,6189,6,true,true,60783⟩]⟩,
   ⟨.face 41,[⟨454,6194,1,false,false,248⟩,⟨455,6195,6,true,true,60783⟩]⟩,
   ⟨.face 42,[⟨456,6198,1,false,false,242⟩]⟩,
   ⟨.face 43,[⟨457,6201,1,false,false,248⟩]⟩,
   ⟨.face 44,[⟨458,6206,6,true,true,60783⟩]⟩,
   ⟨.face 45,[⟨459,6211,6,true,true,60783⟩]⟩,
   ⟨.face 46,[⟨460,6216,6,true,true,60783⟩]⟩,
   ⟨.face 47,[⟨461,6221,6,true,true,60783⟩]⟩,
   ⟨.face 48,[⟨462,6226,1,false,false,290⟩,⟨463,6227,6,true,true,60783⟩]⟩,
   ⟨.face 50,[⟨464,6230,6,true,true,60783⟩]⟩,
   ⟨.face 51,[⟨465,6233,6,true,true,60783⟩]⟩]

theorem match99 : passed cols frame99 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 447 19) :=
  (batch columns_checked frame99_checked match99).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62209,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60788,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62211,![0,1,2,3,4,5]⟩,⟨60787,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 6,[⟨466,6234,6,true,true,60787⟩]⟩,
   ⟨.face 42,[⟨467,6237,6,true,true,60787⟩]⟩,
   ⟨.face 54,[⟨468,6240,4,false,false,233⟩]⟩,
   ⟨.face 58,[⟨469,6243,4,false,false,257⟩]⟩]

theorem match100 : passed cols frame100 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 466 4) :=
  (batch columns_checked frame100_checked match100).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62106,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62212,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62210,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 44,[⟨470,6248,6,false,false,60792⟩]⟩,
   ⟨.face 58,[⟨471,6254,1,true,true,159630⟩,⟨472,6255,6,true,true,60791⟩]⟩]

theorem match101 : passed cols frame101 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 470 3) :=
  (batch columns_checked frame101_checked match101).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62112,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62220,![0,1,2,3,5,4]⟩,⟨62222,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60808,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60807,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 26,[⟨473,6258,6,true,true,60807⟩]⟩,
   ⟨.face 30,[⟨474,6263,6,true,true,60807⟩]⟩,
   ⟨.face 51,[⟨475,6266,6,true,true,60807⟩]⟩,
   ⟨.face 58,[⟨476,6269,6,true,true,60807⟩]⟩,
   ⟨.face 62,[⟨477,6274,5,true,false,570⟩,⟨478,6275,6,true,true,60807⟩]⟩]

theorem match102 : passed cols frame102 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 473 6) :=
  (batch columns_checked frame102_checked match102).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62113,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,3,5,4]⟩,⟨62223,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60810,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,4,5,3]⟩,⟨62216,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60809,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 18,[⟨479,6278,6,false,false,60810⟩]⟩,
   ⟨.face 32,[⟨480,6281,6,false,false,60810⟩]⟩,
   ⟨.face 42,[⟨481,6284,6,false,false,60810⟩]⟩,
   ⟨.face 46,[⟨482,6289,6,true,true,60809⟩]⟩,
   ⟨.face 58,[⟨483,6292,4,true,true,257⟩]⟩,
   ⟨.face 60,[⟨484,6299,4,true,true,269⟩]⟩]

theorem match103 : passed cols frame103 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 479 6) :=
  (batch columns_checked frame103_checked match103).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,2,3,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62117,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60817,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 46,[⟨485,6304,6,false,false,60818⟩]⟩,
   ⟨.face 50,[⟨486,6309,6,false,false,60818⟩]⟩]

theorem match104 : passed cols frame104 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 485 2) :=
  (batch columns_checked frame104_checked match104).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62224,![0,1,2,4,5,3]⟩,⟨62225,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60820,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,2,4,5,3]⟩,⟨62212,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60819,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 32,[⟨487,6312,1,false,false,194⟩]⟩,
   ⟨.face 34,[⟨488,6315,1,false,false,194⟩]⟩,
   ⟨.face 40,[⟨489,6320,6,true,true,60819⟩]⟩,
   ⟨.face 49,[⟨490,6323,6,true,true,60819⟩]⟩,
   ⟨.face 51,[⟨491,6326,1,false,false,296⟩]⟩,
   ⟨.face 56,[⟨492,6332,1,false,false,338⟩,⟨493,6333,6,true,true,60819⟩]⟩,
   ⟨.face 57,[⟨494,6338,1,false,false,344⟩]⟩,
   ⟨.face 58,[⟨495,6341,6,true,true,60819⟩]⟩,
   ⟨.face 60,[⟨496,6346,6,true,true,60819⟩]⟩,
   ⟨.face 62,[⟨497,6351,1,true,false,746⟩,⟨498,6352,6,true,true,60819⟩]⟩]

theorem match105 : passed cols frame105 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 487 12) :=
  (batch columns_checked frame105_checked match105).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,4,5]⟩,⟨60822,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62118,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62227,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60821,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 1,[⟨499,6355,6,false,false,60822⟩]⟩,
   ⟨.face 3,[⟨500,6356,3,true,true,22⟩,⟨501,6357,6,false,false,60822⟩]⟩,
   ⟨.face 18,[⟨502,6360,6,false,false,60822⟩]⟩,
   ⟨.face 42,[⟨503,6363,3,true,true,208⟩]⟩,
   ⟨.face 46,[⟨504,6368,3,true,true,232⟩]⟩]

theorem match106 : passed cols frame106 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 499 6) :=
  (batch columns_checked frame106_checked match106).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60831,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60836,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62123,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60832,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62234,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60835,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 3,[⟨505,6371,6,false,false,60836⟩]⟩,
   ⟨.face 11,[⟨506,6372,5,true,true,72⟩,⟨507,6373,6,false,false,60836⟩,⟨508,6374,6,true,true,60835⟩]⟩,
   ⟨.face 26,[⟨509,6377,6,false,false,60836⟩]⟩,
   ⟨.face 27,[⟨510,6380,6,false,false,60836⟩]⟩,
   ⟨.face 40,[⟨511,6383,5,false,true,438⟩]⟩,
   ⟨.face 41,[⟨512,6386,5,false,true,444⟩,⟨513,6387,6,false,false,60836⟩]⟩]

theorem match107 : passed cols frame107 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 505 9) :=
  (batch columns_checked frame107_checked match107).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60522,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60837,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60842,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60521,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60838,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60841,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 10,[⟨514,6390,6,true,true,60841⟩]⟩,
   ⟨.face 11,[⟨515,6393,6,true,true,60841⟩]⟩,
   ⟨.face 35,[⟨516,6394,3,false,false,214⟩,⟨517,6395,6,true,true,60841⟩]⟩,
   ⟨.face 38,[⟨518,6398,3,true,false,616⟩,⟨519,6399,6,true,true,60841⟩]⟩,
   ⟨.face 39,[⟨520,6402,3,true,false,622⟩]⟩,
   ⟨.face 46,[⟨521,6405,3,false,false,232⟩]⟩,
   ⟨.face 50,[⟨522,6408,6,true,true,60841⟩]⟩]

theorem match108 : passed cols frame108 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 514 9) :=
  (batch columns_checked frame108_checked match108).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62207,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62230,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60844,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60854,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62236,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60853,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 9,[⟨523,6411,6,false,false,60854⟩]⟩,
   ⟨.face 24,[⟨524,6416,6,false,false,60854⟩]⟩,
   ⟨.face 25,[⟨525,6421,6,false,false,60854⟩]⟩,
   ⟨.face 32,[⟨526,6424,1,true,true,194⟩]⟩,
   ⟨.face 33,[⟨527,6429,1,true,true,200⟩,⟨528,6430,6,false,false,60854⟩]⟩,
   ⟨.face 34,[⟨529,6433,1,true,true,194⟩]⟩,
   ⟨.face 35,[⟨530,6438,1,true,true,200⟩,⟨531,6439,6,false,false,60854⟩]⟩,
   ⟨.face 41,[⟨532,6440,1,false,true,632⟩,⟨533,6441,1,true,true,248⟩,⟨534,6442,6,false,false,60854⟩,⟨535,6443,6,true,true,60853⟩]⟩,
   ⟨.face 45,[⟨536,6446,1,true,true,272⟩]⟩,
   ⟨.face 46,[⟨537,6450,2,true,true,174402⟩,⟨538,6451,6,false,false,60854⟩]⟩,
   ⟨.face 47,[⟨539,6455,2,false,false,174404⟩,⟨540,6456,6,false,false,60854⟩]⟩,
   ⟨.face 56,[⟨541,6461,1,true,true,338⟩,⟨542,6462,6,false,false,60854⟩]⟩,
   ⟨.face 58,[⟨543,6467,1,true,true,338⟩,⟨544,6468,6,false,false,60854⟩]⟩,
   ⟨.face 59,[⟨545,6471,6,false,false,60854⟩]⟩]

theorem match109 : passed cols frame109 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 523 23) :=
  (batch columns_checked frame109_checked match109).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62246,![0,1,2,3,4,5]⟩,⟨60869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 2,[⟨546,6472,4,false,false,17⟩]⟩,
   ⟨.face 34,[⟨547,6475,6,true,true,60869⟩]⟩,
   ⟨.face 46,[⟨548,6477,5,true,false,178653⟩]⟩,
   ⟨.face 58,[⟨549,6480,4,false,false,257⟩]⟩]

theorem match110 : passed cols frame110 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 546 4) :=
  (batch columns_checked frame110_checked match110).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumPacked1041_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1041

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame111 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62227,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,4,5]⟩,⟨60872,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62132,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62239,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 22,[⟨550,6483,3,false,true,520⟩]⟩,
   ⟨.face 46,[⟨551,6490,3,true,true,232⟩]⟩,
   ⟨.face 50,[⟨552,6493,6,true,true,60871⟩]⟩]

theorem match111 : passed cols frame111 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 550 3) :=
  (batch columns_checked frame111_checked match111).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60882,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62136,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60881,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 46,[⟨553,6498,6,false,false,60882⟩]⟩,
   ⟨.face 50,[⟨554,6503,6,false,false,60882⟩]⟩]

theorem match112 : passed cols frame112 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 553 2) :=
  (batch columns_checked frame112_checked match112).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,2,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60552,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,3,5,4]⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨60891,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60896,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60551,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60892,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60895,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 34,[⟨555,6506,6,true,true,60895⟩]⟩,
   ⟨.face 35,[⟨556,6509,6,true,true,60895⟩]⟩,
   ⟨.face 46,[⟨557,6514,6,true,true,60895⟩]⟩,
   ⟨.face 50,[⟨558,6518,4,false,false,185892⟩]⟩]

theorem match113 : passed cols frame113 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 555 4) :=
  (batch columns_checked frame113_checked match113).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![0,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60898,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62255,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60908,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62143,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62218,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62242,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62253,![0,1,2,4,5,3]⟩,⟨60897,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60907,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 40,[⟨559,6521,6,false,false,60908⟩]⟩,
   ⟨.face 41,[⟨560,6524,6,false,false,60908⟩]⟩,
   ⟨.face 45,[⟨561,6528,2,true,true,188534⟩]⟩]

theorem match114 : passed cols frame114 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 559 3) :=
  (batch columns_checked frame114_checked match114).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,3,4,5,2]⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60912,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60922,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62146,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60911,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60921,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 59,[⟨562,6531,6,false,false,60922⟩]⟩]

theorem match115 : passed cols frame115 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 562 1) :=
  (batch columns_checked frame115_checked match115).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62246,![0,1,3,4,5,2]⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60914,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60924,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62147,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60913,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60923,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 26,[⟨563,6534,4,true,false,449⟩,⟨564,6535,6,true,true,60923⟩]⟩,
   ⟨.face 40,[⟨565,6540,4,false,false,245⟩,⟨566,6541,6,true,true,60923⟩]⟩,
   ⟨.face 43,[⟨567,6544,6,true,true,60923⟩]⟩,
   ⟨.face 48,[⟨568,6549,4,false,false,197⟩]⟩,
   ⟨.face 50,[⟨569,6552,4,true,false,593⟩,⟨570,6553,6,true,true,60923⟩]⟩,
   ⟨.face 59,[⟨571,6556,6,true,true,60923⟩]⟩,
   ⟨.face 62,[⟨572,6558,2,true,true,193086⟩]⟩]

theorem match116 : passed cols frame116 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 563 10) :=
  (batch columns_checked frame116_checked match116).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60572,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨60837,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60891,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62256,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60571,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60838,![0,1,3,4,5,2]⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨60892,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 18,[⟨573,6561,6,false,false,60926⟩]⟩,
   ⟨.face 26,[⟨574,6564,6,false,false,60926⟩]⟩,
   ⟨.face 30,[⟨575,6569,3,true,true,136⟩]⟩,
   ⟨.face 54,[⟨576,6572,3,false,true,712⟩,⟨577,6573,6,false,false,60926⟩]⟩,
   ⟨.face 63,[⟨578,6578,3,true,true,334⟩]⟩]

theorem match117 : passed cols frame117 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 573 6) :=
  (batch columns_checked frame117_checked match117).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60927,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60936,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62225,![0,1,3,4,5,2]⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨60928,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60935,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 24,[⟨579,6581,1,false,false,146⟩]⟩,
   ⟨.face 28,[⟨580,6585,2,true,true,196002⟩]⟩,
   ⟨.face 40,[⟨581,6588,6,true,true,60935⟩]⟩,
   ⟨.face 42,[⟨582,6591,6,true,true,60935⟩]⟩,
   ⟨.face 48,[⟨583,6594,1,false,false,290⟩]⟩,
   ⟨.face 50,[⟨584,6597,1,false,false,290⟩]⟩,
   ⟨.face 59,[⟨585,6600,6,true,true,60935⟩]⟩,
   ⟨.face 60,[⟨586,6602,2,true,true,196274⟩]⟩]

theorem match118 : passed cols frame118 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 579 8) :=
  (batch columns_checked frame118_checked match118).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62150,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨62261,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60946,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62203,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60945,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 7,[⟨588,6606,5,false,false,48⟩,⟨589,6607,6,true,true,60945⟩]⟩,
   ⟨.face 22,[⟨590,6610,6,true,true,60945⟩]⟩,
   ⟨.face 30,[⟨591,6615,6,true,true,60945⟩]⟩,
   ⟨.face 46,[⟨592,6618,6,true,true,60945⟩]⟩,
   ⟨.face 47,[⟨593,6621,6,true,true,60945⟩]⟩]

theorem match120 : passed cols frame119 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 588 6) :=
  (batch columns_checked frame119_checked match120).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![0,3,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,4,5]⟩,⟨60948,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62151,![0,2,3,4,5,1]⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62262,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60947,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 42,[⟨594,6625,5,true,true,198326⟩]⟩,
   ⟨.face 43,[⟨595,6629,5,true,true,198334⟩]⟩]

theorem match121 : passed cols frame120 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 594 2) :=
  (batch columns_checked frame120_checked match121).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60952,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60951,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 35,[⟨596,6630,6,false,false,60952⟩]⟩,
   ⟨.face 59,[⟨597,6633,2,true,true,357⟩]⟩]

theorem match122 : passed cols frame121 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 596 2) :=
  (batch columns_checked frame121_checked match122).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,2,3,5,4]⟩,⟨62265,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60958,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62206,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 37,[⟨598,6634,1,false,false,224⟩,⟨599,6635,6,true,true,60957⟩]⟩,
   ⟨.face 45,[⟨600,6638,6,true,true,60957⟩]⟩,
   ⟨.face 46,[⟨601,6641,1,false,false,266⟩]⟩,
   ⟨.face 52,[⟨602,6644,6,true,true,60957⟩]⟩,
   ⟨.face 55,[⟨603,6647,6,true,true,60957⟩]⟩]

theorem match123 : passed cols frame122 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 598 6) :=
  (batch columns_checked frame122_checked match123).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![0,3,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62155,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62263,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60962,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62207,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62266,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60961,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 32,[⟨604,6651,1,true,true,201226⟩]⟩,
   ⟨.face 35,[⟨605,6655,1,true,true,201250⟩]⟩,
   ⟨.face 41,[⟨606,6659,1,true,true,201298⟩]⟩,
   ⟨.face 44,[⟨607,6664,6,false,false,60962⟩]⟩,
   ⟨.face 46,[⟨608,6669,6,false,false,60962⟩]⟩,
   ⟨.face 60,[⟨609,6676,6,false,false,60962⟩]⟩]

theorem match124 : passed cols frame123 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 604 6) :=
  (batch columns_checked frame123_checked match124).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![0,3,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60980,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62211,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60979,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 49,[⟨610,6679,6,true,true,60979⟩]⟩]

theorem match125 : passed cols frame124 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 610 1) :=
  (batch columns_checked frame124_checked match125).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![0,3,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60988,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62160,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60987,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 50,[⟨611,6684,6,false,false,60988⟩]⟩]

theorem match126 : passed cols frame125 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 611 1) :=
  (batch columns_checked frame125_checked match126).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![0,3,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60990,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62212,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60989,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 0,[⟨612,6687,6,true,true,60989⟩]⟩]

theorem match127 : passed cols frame126 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 612 1) :=
  (batch columns_checked frame126_checked match127).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62168,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62277,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62220,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62261,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 55,[⟨613,6690,6,true,true,61013⟩]⟩,
   ⟨.face 62,[⟨614,6693,6,true,true,61013⟩]⟩]

theorem match128 : passed cols frame127 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 613 2) :=
  (batch columns_checked frame127_checked match128).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62169,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61016,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62221,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,3,4,5,2]⟩,⟨62278,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 46,[⟨615,6697,6,false,false,61016⟩]⟩,
   ⟨.face 60,[⟨616,6702,4,true,true,269⟩]⟩]

theorem match129 : passed cols frame128 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 615 2) :=
  (batch columns_checked frame128_checked match129).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![0,3,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨62280,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61020,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62171,![0,2,3,4,5,1]⟩,⟨62223,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62263,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62286,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61019,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 46,[⟨617,6706,2,true,false,215669⟩]⟩,
   ⟨.face 58,[⟨618,6711,6,false,false,61020⟩]⟩]

theorem match130 : passed cols frame129 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 617 2) :=
  (batch columns_checked frame129_checked match130).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![0,3,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62173,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61026,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61025,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 50,[⟨619,6716,6,true,true,61025⟩]⟩,
   ⟨.face 58,[⟨620,6721,6,true,true,61025⟩]⟩]

theorem match131 : passed cols frame130 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 619 2) :=
  (batch columns_checked frame130_checked match131).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62224,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62265,![0,1,3,4,5,2]⟩,⟨62274,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61028,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62282,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61027,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 44,[⟨621,6726,6,false,false,61028⟩]⟩,
   ⟨.face 55,[⟨622,6729,6,false,false,61028⟩]⟩,
   ⟨.face 60,[⟨623,6732,1,true,true,362⟩]⟩,
   ⟨.face 62,[⟨624,6735,1,true,true,362⟩]⟩]

theorem match132 : passed cols frame131 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 621 4) :=
  (batch columns_checked frame131_checked match132).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![0,3,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62225,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62287,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61030,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62174,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,3,4,5,2]⟩,⟨62275,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62286,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61029,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 48,[⟨625,6741,1,false,false,218408⟩,⟨626,6742,6,false,false,61030⟩]⟩,
   ⟨.face 60,[⟨627,6747,6,true,true,61029⟩]⟩]

theorem match133 : passed cols frame132 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 625 3) :=
  (batch columns_checked frame132_checked match133).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![0,4,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62175,![0,2,3,4,5,1]⟩,⟨62226,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61032,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62289,![0,1,2,3,4,5]⟩,⟨61031,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 7,[⟨628,6748,6,true,true,61031⟩]⟩,
   ⟨.face 22,[⟨629,6751,6,true,true,61031⟩]⟩,
   ⟨.face 46,[⟨630,6754,3,false,false,232⟩]⟩]

theorem match134 : passed cols frame133 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 628 3) :=
  (batch columns_checked frame133_checked match134).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![0,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62257,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62291,![0,1,2,3,4,5]⟩,⟨61034,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62176,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61033,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 11,[⟨631,6755,2,true,true,69⟩,⟨632,6756,6,false,false,61034⟩,⟨633,6757,6,true,true,61033⟩]⟩,
   ⟨.face 26,[⟨634,6760,6,false,false,61034⟩]⟩,
   ⟨.face 42,[⟨635,6763,2,true,true,255⟩]⟩,
   ⟨.face 46,[⟨636,6766,2,true,true,255⟩]⟩]

theorem match135 : passed cols frame134 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 631 6) :=
  (batch columns_checked frame134_checked match135).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![0,4,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62180,![0,2,3,4,5,1]⟩,⟨62230,![0,2,3,4,5,1]⟩,⟨62259,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62291,![0,1,2,4,5,3]⟩,⟨62292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61048,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61047,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 43,[⟨637,6771,6,true,true,61047⟩]⟩]

theorem match136 : passed cols frame135 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 637 1) :=
  (batch columns_checked frame135_checked match136).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60832,![0,2,3,4,5,1]⟩,⟨62260,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61052,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62181,![0,2,3,4,5,1]⟩,⟨60831,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 15,[⟨638,6772,5,true,true,96⟩,⟨639,6773,6,false,false,61052⟩]⟩,
   ⟨.face 30,[⟨640,6776,6,false,false,61052⟩]⟩,
   ⟨.face 38,[⟨641,6779,5,true,true,42⟩]⟩,
   ⟨.face 62,[⟨642,6782,5,true,true,186⟩]⟩]

theorem match137 : passed cols frame136 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 638 5) :=
  (batch columns_checked frame136_checked match137).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60658,![0,2,3,4,5,1]⟩,⟨62233,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62289,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61053,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61058,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60657,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61054,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61057,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 39,[⟨643,6783,6,true,true,61057⟩]⟩]

theorem match138 : passed cols frame137 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 643 1) :=
  (batch columns_checked frame137_checked match138).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60664,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62263,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61059,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61064,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60663,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62291,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61060,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61063,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 35,[⟨644,6786,6,false,false,61064⟩]⟩,
   ⟨.face 43,[⟨645,6787,6,false,false,61064⟩]⟩]

theorem match139 : passed cols frame138 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 644 2) :=
  (batch columns_checked frame138_checked match139).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60844,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61070,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60843,![0,2,3,4,5,1]⟩,⟨62264,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62292,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61069,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 13,[⟨646,6790,6,true,true,61069⟩]⟩,
   ⟨.face 37,[⟨647,6795,1,false,false,224⟩,⟨648,6796,6,true,true,61069⟩]⟩,
   ⟨.face 38,[⟨649,6799,1,false,false,218⟩]⟩,
   ⟨.face 41,[⟨650,6802,6,true,true,61069⟩]⟩,
   ⟨.face 45,[⟨651,6803,1,false,false,272⟩,⟨652,6804,6,true,true,61069⟩]⟩,
   ⟨.face 60,[⟨653,6807,6,true,true,61069⟩]⟩,
   ⟨.face 61,[⟨654,6810,1,false,false,368⟩]⟩,
   ⟨.face 62,[⟨655,6815,1,false,false,362⟩,⟨656,6816,6,true,true,61069⟩]⟩]

theorem match140 : passed cols frame139 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 646 11) :=
  (batch columns_checked frame139_checked match140).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover118, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame140 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62297,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61096,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62305,![0,1,2,3,4,5]⟩,⟨61095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 0,[⟨657,6817,4,false,false,5⟩]⟩,
   ⟨.face 8,[⟨658,6818,6,true,true,61095⟩]⟩,
   ⟨.face 10,[⟨659,6819,4,true,false,449⟩]⟩,
   ⟨.face 12,[⟨660,6820,6,true,true,61095⟩]⟩,
   ⟨.face 46,[⟨661,6823,6,true,true,61095⟩]⟩,
   ⟨.face 48,[⟨662,6826,4,false,false,197⟩]⟩,
   ⟨.face 50,[⟨663,6829,4,false,false,209⟩]⟩,
   ⟨.face 56,[⟨664,6832,6,true,true,61095⟩]⟩,
   ⟨.face 58,[⟨665,6835,4,false,false,257⟩]⟩]

theorem match141 : passed cols frame140 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 657 9) :=
  (batch columns_checked frame140_checked match141).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62306,![0,1,2,3,4,5]⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62190,![0,2,3,4,5,1]⟩,⟨62244,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 62,[⟨666,6838,6,false,false,61098⟩]⟩]

theorem match142 : passed cols frame141 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 666 1) :=
  (batch columns_checked frame141_checked match142).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62192,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61102,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62272,![0,2,3,4,5,1]⟩,⟨62290,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62307,![0,1,2,3,4,5]⟩,⟨61101,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 62,[⟨667,6841,6,true,true,61101⟩]⟩]

theorem match143 : passed cols frame142 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 667 1) :=
  (batch columns_checked frame142_checked match143).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![0,5,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62194,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61110,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 50,[⟨668,6846,6,true,true,61109⟩]⟩,
   ⟨.face 58,[⟨669,6851,6,true,true,61109⟩]⟩]

theorem match144 : passed cols frame143 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 668 2) :=
  (batch columns_checked frame143_checked match144).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![0,5,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62196,![0,2,3,4,5,1]⟩,⟨62249,![0,2,3,4,5,1]⟩,⟨62275,![0,2,3,4,5,1]⟩,⟨62294,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62307,![0,1,3,4,5,2]⟩,⟨62308,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 56,[⟨670,6856,6,true,true,61113⟩]⟩]

theorem match145 : passed cols frame144 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 670 1) :=
  (batch columns_checked frame144_checked match145).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60928,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61148,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60927,![0,2,3,4,5,1]⟩,⟨62287,![0,2,3,4,5,1]⟩,⟨62296,![0,2,3,4,5,1]⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61147,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 46,[⟨672,6862,1,false,false,266⟩]⟩,
   ⟨.face 54,[⟨673,6865,1,false,false,314⟩]⟩,
   ⟨.face 56,[⟨674,6868,6,true,true,61147⟩]⟩]

theorem match147 : passed cols frame145 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 672 3) :=
  (batch columns_checked frame145_checked match147).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,3,4,5]⟩,⟨62313,![0,1,2,3,4,5]⟩,⟨61150,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 2,[⟨675,6869,6,false,false,61150⟩]⟩,
   ⟨.face 4,[⟨676,6870,6,false,false,61150⟩]⟩,
   ⟨.face 6,[⟨677,6871,6,false,false,61150⟩]⟩,
   ⟨.face 8,[⟨678,6872,6,false,false,61150⟩]⟩,
   ⟨.face 10,[⟨679,6873,0,false,true,445⟩,⟨680,6874,6,false,false,61150⟩]⟩,
   ⟨.face 12,[⟨681,6875,6,false,false,61150⟩]⟩,
   ⟨.face 14,[⟨682,6876,6,false,false,61150⟩]⟩,
   ⟨.face 33,[⟨683,6879,6,false,false,61150⟩]⟩,
   ⟨.face 41,[⟨684,6882,6,false,false,61150⟩]⟩,
   ⟨.face 45,[⟨685,6885,6,false,false,61150⟩]⟩,
   ⟨.face 63,[⟨686,6890,0,true,true,373⟩]⟩]

theorem match148 : passed cols frame146 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 675 12) :=
  (batch columns_checked frame146_checked match148).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,2,3,4,5]⟩,⟨62316,![0,1,2,3,4,5]⟩,⟨62317,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61152,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62314,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61151,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 0,[⟨687,6891,5,false,false,6⟩,⟨688,6892,6,true,true,61151⟩]⟩,
   ⟨.face 16,[⟨689,6895,6,true,true,61151⟩]⟩,
   ⟨.face 17,[⟨690,6898,6,true,true,61151⟩]⟩,
   ⟨.face 25,[⟨691,6903,6,true,true,61151⟩]⟩,
   ⟨.face 41,[⟨692,6906,6,true,true,61151⟩]⟩]

theorem match149 : passed cols frame147 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 687 6) :=
  (batch columns_checked frame147_checked match149).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62321,![0,1,2,3,5,4]⟩,⟨62323,![0,1,2,3,5,4]⟩,⟨62324,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61162,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62319,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61161,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 41,[⟨693,6909,6,false,false,61162⟩]⟩,
   ⟨.face 45,[⟨694,6914,0,true,true,265⟩]⟩,
   ⟨.face 47,[⟨695,6921,0,true,true,277⟩]⟩,
   ⟨.face 57,[⟨696,6926,0,true,true,337⟩]⟩]

theorem match150 : passed cols frame148 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 693 4) :=
  (batch columns_checked frame148_checked match150).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨62105,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62325,![0,1,2,3,4,5]⟩,⟨61164,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 3,[⟨697,6927,6,false,false,61164⟩]⟩,
   ⟨.face 5,[⟨698,6928,4,false,true,419⟩,⟨699,6929,6,false,false,61164⟩]⟩,
   ⟨.face 7,[⟨700,6930,4,false,true,431⟩,⟨701,6931,6,false,false,61164⟩]⟩,
   ⟨.face 9,[⟨702,6932,4,false,true,443⟩,⟨703,6933,6,false,false,61164⟩]⟩,
   ⟨.face 11,[⟨704,6934,4,false,true,455⟩,⟨705,6935,6,false,false,61164⟩]⟩,
   ⟨.face 13,[⟨706,6936,6,false,false,61164⟩]⟩,
   ⟨.face 15,[⟨707,6937,6,false,false,61164⟩]⟩,
   ⟨.face 45,[⟨708,6940,6,false,false,61164⟩]⟩,
   ⟨.face 57,[⟨709,6943,6,false,false,61164⟩]⟩,
   ⟨.face 63,[⟨710,6946,4,true,true,287⟩]⟩]

theorem match151 : passed cols frame149 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 697 14) :=
  (batch columns_checked frame149_checked match151).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61170,![0,1,2,3,4,5]⟩]
        else ![⟨62106,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61169,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 40,[⟨713,6952,0,false,false,255496⟩]⟩,
   ⟨.face 42,[⟨714,6956,0,false,false,255512⟩]⟩,
   ⟨.face 58,[⟨715,6960,4,true,true,255646⟩]⟩]

theorem match153 : passed cols frame150 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 713 3) :=
  (batch columns_checked frame150_checked match153).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62110,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62326,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61178,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,2,3,5,4]⟩,⟨62330,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61177,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 1,[⟨716,6963,5,true,true,12⟩]⟩,
   ⟨.face 16,[⟨717,6966,6,false,false,61178⟩]⟩,
   ⟨.face 25,[⟨718,6969,6,false,false,61178⟩]⟩,
   ⟨.face 48,[⟨719,6972,5,true,true,102⟩]⟩,
   ⟨.face 50,[⟨720,6977,5,true,true,114⟩]⟩]

theorem match154 : passed cols frame151 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 716 5) :=
  (batch columns_checked frame151_checked match154).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62327,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61180,![0,1,2,3,4,5]⟩]
        else ![⟨62111,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,3,5,4]⟩,⟨62331,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61179,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 13,[⟨721,6984,4,false,false,83⟩]⟩,
   ⟨.face 37,[⟨722,6987,6,true,true,61179⟩]⟩,
   ⟨.face 45,[⟨723,6992,4,false,false,275⟩]⟩,
   ⟨.face 47,[⟨724,6999,4,false,false,287⟩]⟩,
   ⟨.face 48,[⟨725,7002,6,true,true,61179⟩]⟩,
   ⟨.face 56,[⟨726,7007,4,false,false,245⟩]⟩,
   ⟨.face 57,[⟨727,7010,6,true,true,61179⟩]⟩,
   ⟨.face 62,[⟨728,7019,4,false,false,281⟩]⟩]

theorem match155 : passed cols frame152 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 721 8) :=
  (batch columns_checked frame152_checked match155).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![1,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61182,![0,1,2,3,4,5]⟩,⟨61184,![0,1,2,3,4,5]⟩]
        else ![⟨62112,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61181,![0,1,2,3,4,5]⟩,⟨61183,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 16,[⟨729,7021,0,false,false,258632⟩]⟩,
   ⟨.face 24,[⟨730,7023,0,false,false,258664⟩]⟩,
   ⟨.face 28,[⟨731,7025,0,false,false,258680⟩]⟩]

theorem match156 : passed cols frame153 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 729 3) :=
  (batch columns_checked frame153_checked match156).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62334,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61202,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,2,3,4,5]⟩,⟨62333,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨62335,![0,1,2,3,4,5]⟩,⟨61201,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 0,[⟨734,7031,6,true,true,61201⟩]⟩,
   ⟨.face 13,[⟨735,7034,3,false,false,34⟩]⟩,
   ⟨.face 16,[⟨736,7037,3,true,false,484⟩]⟩,
   ⟨.face 41,[⟨737,7040,3,false,false,202⟩]⟩]

theorem match158 : passed cols frame154 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 734 4) :=
  (batch columns_checked frame154_checked match158).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61219,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62347,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61224,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62316,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62344,![0,1,2,3,5,4]⟩,⟨61220,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61223,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 8,[⟨738,7041,5,false,false,54⟩,⟨739,7042,5,true,false,438⟩,⟨740,7043,6,true,true,61223⟩]⟩,
   ⟨.face 11,[⟨741,7046,6,true,true,61223⟩]⟩,
   ⟨.face 25,[⟨742,7049,6,true,true,61223⟩]⟩,
   ⟨.face 43,[⟨743,7052,6,false,false,61224⟩]⟩,
   ⟨.face 56,[⟨744,7055,5,false,false,150⟩]⟩]

theorem match159 : passed cols frame155 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 738 7) :=
  (batch columns_checked frame155_checked match159).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61215,![0,1,2,3,5,4]⟩,⟨62346,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61225,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61230,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62335,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61216,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61226,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61229,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 0,[⟨745,7058,3,true,true,4⟩]⟩,
   ⟨.face 1,[⟨746,7061,3,true,true,10⟩]⟩,
   ⟨.face 9,[⟨747,7064,3,true,true,10⟩]⟩,
   ⟨.face 32,[⟨748,7065,3,false,true,580⟩,⟨749,7066,3,true,true,196⟩,⟨750,7067,6,false,false,61230⟩]⟩,
   ⟨.face 36,[⟨751,7070,6,false,false,61230⟩]⟩,
   ⟨.face 37,[⟨752,7073,6,false,false,61230⟩]⟩]

theorem match160 : passed cols frame156 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 745 8) :=
  (batch columns_checked frame156_checked match160).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62323,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62341,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62351,![0,1,2,4,5,3]⟩,⟨61244,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61254,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61243,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62353,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61253,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 33,[⟨753,7076,0,false,false,193⟩]⟩,
   ⟨.face 42,[⟨754,7079,6,true,true,61253⟩]⟩,
   ⟨.face 49,[⟨755,7084,0,false,false,289⟩]⟩]

theorem match161 : passed cols frame157 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 753 3) :=
  (batch columns_checked frame157_checked match161).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61264,![0,1,2,3,4,5]⟩]
        else ![⟨62130,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62334,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,3,5,4]⟩,⟨62356,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62359,![0,1,2,3,4,5]⟩,⟨61263,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 16,[⟨756,7087,6,true,true,61263⟩]⟩,
   ⟨.face 49,[⟨757,7090,6,true,true,61263⟩]⟩,
   ⟨.face 57,[⟨758,7093,6,true,true,61263⟩]⟩,
   ⟨.face 63,[⟨759,7100,3,false,false,334⟩]⟩]

theorem match162 : passed cols frame158 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 756 4) :=
  (batch columns_checked frame158_checked match162).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61280,![0,1,2,3,4,5]⟩,⟨61282,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61279,![0,1,2,3,4,5]⟩,⟨61281,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 16,[⟨760,7101,0,true,true,97⟩]⟩,
   ⟨.face 28,[⟨761,7102,0,true,true,169⟩,⟨762,7103,6,false,false,61282⟩]⟩,
   ⟨.face 30,[⟨763,7104,6,false,false,61282⟩]⟩]

theorem match163 : passed cols frame159 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 760 4) :=
  (batch columns_checked frame159_checked match163).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61298,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61308,![0,1,2,3,4,5]⟩]
        else ![⟨62142,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,3,4,5,2]⟩,⟨62347,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62362,![0,1,2,4,5,3]⟩,⟨61297,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61307,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 9,[⟨764,7107,5,false,false,60⟩]⟩,
   ⟨.face 10,[⟨765,7114,5,false,false,66⟩]⟩,
   ⟨.face 11,[⟨766,7119,5,false,false,72⟩]⟩,
   ⟨.face 17,[⟨767,7122,5,false,false,108⟩]⟩,
   ⟨.face 24,[⟨768,7125,6,true,true,61307⟩]⟩,
   ⟨.face 51,[⟨769,7130,5,false,false,120⟩]⟩,
   ⟨.face 58,[⟨770,7135,5,false,false,162⟩]⟩]

theorem match164 : passed cols frame160 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 764 7) :=
  (batch columns_checked frame160_checked match164).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨62143,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61300,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61310,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62358,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62363,![0,1,2,4,5,3]⟩,⟨61299,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61309,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 1,[⟨771,7140,4,true,true,11⟩]⟩,
   ⟨.face 33,[⟨772,7143,4,true,true,203⟩]⟩,
   ⟨.face 40,[⟨773,7148,4,true,true,245⟩,⟨774,7149,6,false,false,61310⟩]⟩,
   ⟨.face 43,[⟨775,7152,6,false,false,61310⟩]⟩,
   ⟨.face 49,[⟨776,7157,4,true,true,203⟩,⟨777,7158,6,false,false,61310⟩]⟩,
   ⟨.face 56,[⟨778,7161,6,false,false,61310⟩]⟩,
   ⟨.face 59,[⟨779,7164,6,false,false,61310⟩]⟩]

theorem match165 : passed cols frame161 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 771 9) :=
  (batch columns_checked frame161_checked match165).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![1,3,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62316,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61352,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,3,4,5]⟩,⟨61351,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 0,[⟨787,7190,6,false,false,61352⟩]⟩]

theorem match169 : passed cols frame162 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 787 1) :=
  (batch columns_checked frame162_checked match169).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61356,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61355,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 32,[⟨788,7191,6,true,true,61355⟩]⟩,
   ⟨.face 59,[⟨789,7194,2,false,false,357⟩]⟩]

theorem match170 : passed cols frame163 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 788 2) :=
  (batch columns_checked frame163_checked match170).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62381,![0,1,2,3,5,4]⟩,⟨62382,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61370,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62321,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61369,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 45,[⟨790,7198,6,false,false,61370⟩]⟩]

theorem match171 : passed cols frame164 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 790 1) :=
  (batch columns_checked frame164_checked match171).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![1,3,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62369,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62379,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61374,![0,1,2,3,4,5]⟩]
        else ![⟨62155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62323,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62381,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62383,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61373,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 45,[⟨791,7202,2,true,false,304973⟩]⟩,
   ⟨.face 57,[⟨792,7209,6,false,false,61374⟩]⟩]

theorem match172 : passed cols frame165 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 791 2) :=
  (batch columns_checked frame165_checked match172).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover153, ``cover154, ``cover155, ``cover156, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover169, ``cover170, ``cover171, ``cover172] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame166 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62164,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62328,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62373,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61410,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62391,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61409,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 5,[⟨793,7212,5,true,true,36⟩]⟩,
   ⟨.face 20,[⟨794,7215,6,false,false,61410⟩]⟩,
   ⟨.face 54,[⟨795,7220,5,true,true,138⟩]⟩]

theorem match173 : passed cols frame166 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 793 3) :=
  (batch columns_checked frame166_checked match173).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62329,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62388,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61412,![0,1,2,3,4,5]⟩]
        else ![⟨62165,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62392,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61411,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 60,[⟨796,7225,4,false,false,269⟩]⟩]

theorem match174 : passed cols frame167 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 796 1) :=
  (batch columns_checked frame167_checked match174).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![1,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61448,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62365,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,3,4,5]⟩,⟨61447,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 40,[⟨797,7228,6,false,false,61448⟩]⟩]

theorem match175 : passed cols frame168 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 797 1) :=
  (batch columns_checked frame168_checked match175).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61220,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62409,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61490,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61219,![0,2,3,4,5,1]⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62408,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61489,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 4,[⟨798,7232,3,false,false,330096⟩,⟨799,7233,5,false,false,30⟩]⟩,
   ⟨.face 12,[⟨800,7234,5,false,false,78⟩,⟨801,7235,5,true,false,462⟩,⟨802,7236,6,true,true,61489⟩]⟩,
   ⟨.face 14,[⟨803,7239,6,true,true,61489⟩]⟩,
   ⟨.face 15,[⟨804,7242,6,true,true,61489⟩]⟩,
   ⟨.face 28,[⟨805,7247,5,false,false,174⟩,⟨806,7248,6,true,true,61489⟩]⟩,
   ⟨.face 36,[⟨807,7251,5,false,false,30⟩]⟩,
   ⟨.face 60,[⟨808,7254,5,false,false,174⟩]⟩]

theorem match176 : passed cols frame169 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 798 11) :=
  (batch columns_checked frame169_checked match176).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61476,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨61491,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61496,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62346,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61475,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61492,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61495,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 36,[⟨809,7255,3,false,true,604⟩,⟨810,7256,6,false,false,61496⟩]⟩]

theorem match177 : passed cols frame170 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 809 2) :=
  (batch columns_checked frame170_checked match177).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61482,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61497,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62375,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61481,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨61498,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 32,[⟨811,7260,3,true,false,332937⟩,⟨812,7261,6,true,true,61501⟩]⟩,
   ⟨.face 40,[⟨813,7262,2,false,false,243⟩,⟨814,7263,2,true,false,627⟩,⟨815,7264,6,true,true,61501⟩]⟩,
   ⟨.face 43,[⟨816,7267,6,true,true,61501⟩]⟩]

theorem match178 : passed cols frame171 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 811 6) :=
  (batch columns_checked frame171_checked match178).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨61244,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62412,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61524,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61243,![0,2,3,4,5,1]⟩,⟨62381,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62405,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62411,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 37,[⟨817,7270,6,false,false,61524⟩]⟩]

theorem match179 : passed cols frame172 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 817 1) :=
  (batch columns_checked frame172_checked match179).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61540,![0,1,2,3,4,5]⟩]
        else ![⟨62186,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62418,![0,1,2,3,4,5]⟩,⟨61539,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 20,[⟨818,7273,6,true,true,61539⟩]⟩,
   ⟨.face 53,[⟨819,7276,6,true,true,61539⟩]⟩,
   ⟨.face 63,[⟨820,7281,3,false,false,334⟩]⟩]

theorem match180 : passed cols frame173 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 818 3) :=
  (batch columns_checked frame173_checked match180).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨62188,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62385,![0,2,3,4,5,1]⟩,⟨62398,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62415,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,2,3,4,5]⟩,⟨61544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 24,[⟨821,7284,6,false,false,61544⟩]⟩,
   ⟨.face 63,[⟨822,7289,2,true,true,357⟩]⟩]

theorem match181 : passed cols frame174 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 821 2) :=
  (batch columns_checked frame174_checked match181).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62404,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61564,![0,1,2,3,4,5]⟩,⟨61566,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61563,![0,1,2,3,4,5]⟩,⟨61565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 10,[⟨823,7292,0,false,false,61⟩]⟩,
   ⟨.face 16,[⟨824,7293,6,true,true,61565⟩]⟩,
   ⟨.face 18,[⟨825,7294,6,true,true,61565⟩]⟩,
   ⟨.face 20,[⟨826,7295,6,true,true,61565⟩]⟩,
   ⟨.face 24,[⟨827,7296,0,false,false,145⟩,⟨828,7297,6,true,true,61565⟩]⟩,
   ⟨.face 26,[⟨829,7298,6,true,true,61565⟩]⟩,
   ⟨.face 30,[⟨830,7299,6,true,true,61565⟩]⟩]

theorem match182 : passed cols frame175 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 823 8) :=
  (batch columns_checked frame175_checked match182).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![1,6,7,9,11],
   fun i b => (if b then ![⟨60725,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61482,![0,2,3,4,5,1]⟩,⟨62416,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61581,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61586,![0,1,2,3,4,5]⟩]
        else ![⟨60726,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62363,![0,2,3,4,5,1]⟩,⟨62390,![0,2,3,4,5,1]⟩,⟨61481,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61582,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 41,[⟨831,7303,4,false,false,355656⟩]⟩,
   ⟨.face 49,[⟨832,7310,6,true,true,61585⟩]⟩]

theorem match183 : passed cols frame176 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 831 2) :=
  (batch columns_checked frame176_checked match183).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62198,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61298,![0,2,3,4,5,1]⟩,⟨62391,![0,2,3,4,5,1]⟩,⟨62409,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62420,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61590,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61297,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 28,[⟨833,7313,6,false,false,61590⟩]⟩,
   ⟨.face 63,[⟨834,7316,5,true,true,192⟩]⟩]

theorem match184 : passed cols frame177 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 833 2) :=
  (batch columns_checked frame177_checked match184).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61300,![0,2,3,4,5,1]⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62417,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62421,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61592,![0,1,2,3,4,5]⟩]
        else ![⟨62199,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61299,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 37,[⟨835,7319,6,true,true,61591⟩]⟩,
   ⟨.face 44,[⟨836,7321,0,false,false,357432⟩]⟩]

theorem match185 : passed cols frame178 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 835 2) :=
  (batch columns_checked frame178_checked match185).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![1,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨61328,![0,2,3,4,5,1]⟩,⟨61434,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61564,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨61598,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61608,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61327,![0,2,3,4,5,1]⟩,⟨61433,![0,2,3,4,5,1]⟩,⟨62412,![0,2,3,4,5,1]⟩,⟨61563,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61597,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61607,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 44,[⟨837,7324,6,false,false,61608⟩]⟩]

theorem match186 : passed cols frame179 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 837 1) :=
  (batch columns_checked frame179_checked match186).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![2,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,4,5]⟩,⟨61610,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 61,[⟨838,7327,1,false,false,368⟩]⟩]

theorem match187 : passed cols frame180 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 838 1) :=
  (batch columns_checked frame180_checked match187).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![2,3,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61616,![0,1,2,3,4,5]⟩]
        else ![⟨62202,![1,2,3,4,5,0]⟩,⟨62313,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,5,4]⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 40,[⟨839,7332,6,true,true,61615⟩]⟩,
   ⟨.face 63,[⟨840,7340,0,false,false,363708⟩,⟨841,7341,6,false,false,61616⟩]⟩]

theorem match188 : passed cols frame181 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 839 3) :=
  (batch columns_checked frame181_checked match188).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62314,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨62427,![0,1,2,3,4,5]⟩,⟨62428,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61618,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61617,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 2,[⟨842,7342,5,false,false,18⟩]⟩,
   ⟨.face 10,[⟨843,7345,5,false,false,66⟩]⟩]

theorem match189 : passed cols frame182 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 842 2) :=
  (batch columns_checked frame182_checked match189).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62429,![0,1,2,3,5,4]⟩,⟨62430,![0,1,2,3,5,4]⟩,⟨62431,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 32,[⟨844,7346,1,true,true,194⟩,⟨845,7347,6,false,false,61626⟩]⟩,
   ⟨.face 40,[⟨846,7350,1,true,true,242⟩]⟩,
   ⟨.face 48,[⟨847,7353,6,false,false,61626⟩]⟩,
   ⟨.face 51,[⟨848,7356,6,false,false,61626⟩]⟩,
   ⟨.face 59,[⟨849,7361,6,false,false,61626⟩]⟩]

theorem match190 : passed cols frame183 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 844 6) :=
  (batch columns_checked frame183_checked match190).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61634,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62319,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62433,![0,1,2,3,5,4]⟩,⟨62435,![0,1,2,3,5,4]⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups191 : List Group :=
  [⟨.face 33,[⟨850,7364,6,true,true,61633⟩]⟩,
   ⟨.face 43,[⟨851,7367,6,true,true,61633⟩]⟩,
   ⟨.face 63,[⟨852,7374,0,false,false,373⟩]⟩]

theorem match191 : passed cols frame184 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 850 3) :=
  (batch columns_checked frame184_checked match191).transport (by decide +kernel)

def frame185 : Frame :=
  ⟨![2,3,5,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61650,![0,1,2,3,4,5]⟩]
        else ![⟨62210,![1,2,3,4,5,0]⟩,⟨62325,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame185_checked : validFrame frame185 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 41,[⟨853,7379,6,true,true,61649⟩]⟩,
   ⟨.face 63,[⟨854,7385,4,false,false,372420⟩,⟨855,7386,6,false,false,61650⟩]⟩]

theorem match192 : passed cols frame185 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 853 3) :=
  (batch columns_checked frame185_checked match192).transport (by decide +kernel)

def frame186 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62326,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,2,3,5,4]⟩,⟨62443,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61664,![0,1,2,3,4,5]⟩]
        else ![⟨62215,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61663,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame186_checked : validFrame frame186 = true := by decide +kernel

def groups193 : List Group :=
  [⟨.face 27,[⟨856,7389,6,true,true,61663⟩]⟩,
   ⟨.face 50,[⟨857,7392,5,false,false,114⟩]⟩]

theorem match193 : passed cols frame186 groups193 = true := by decide +kernel

theorem cover193 : Covers (List.range' 856 2) :=
  (batch columns_checked frame186_checked match193).transport (by decide +kernel)

def frame187 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨62216,![1,2,3,4,5,0]⟩,⟨62327,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,3,5,4]⟩,⟨62444,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame187_checked : validFrame frame187 = true := by decide +kernel

def groups194 : List Group :=
  [⟨.face 33,[⟨858,7395,6,false,false,61666⟩]⟩,
   ⟨.face 63,[⟨859,7400,4,true,true,287⟩]⟩]

theorem match194 : passed cols frame187 groups194 = true := by decide +kernel

theorem cover194 : Covers (List.range' 858 2) :=
  (batch columns_checked frame187_checked match194).transport (by decide +kernel)

def frame188 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,2,4,5,3]⟩,⟨62446,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61676,![0,1,2,3,4,5]⟩]
        else ![⟨62219,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,3,4,5,2]⟩,⟨62440,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame188_checked : validFrame frame188 = true := by decide +kernel

def groups195 : List Group :=
  [⟨.face 35,[⟨860,7403,1,false,false,200⟩]⟩,
   ⟨.face 48,[⟨861,7408,1,false,false,290⟩,⟨862,7409,6,false,false,61676⟩,⟨863,7410,6,true,true,61675⟩]⟩,
   ⟨.face 50,[⟨864,7413,6,true,true,61675⟩]⟩,
   ⟨.face 59,[⟨865,7416,1,true,false,728⟩,⟨866,7417,6,true,true,61675⟩]⟩]

theorem match195 : passed cols frame188 groups195 = true := by decide +kernel

theorem cover195 : Covers (List.range' 860 7) :=
  (batch columns_checked frame188_checked match195).transport (by decide +kernel)

def frame189 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61181,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61651,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61678,![0,1,2,4,5,3]⟩,⟨61684,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61182,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,3,4,5,2]⟩,⟨61652,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61677,![0,1,2,4,5,3]⟩,⟨61683,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61689,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame189_checked : validFrame frame189 = true := by decide +kernel

def groups196 : List Group :=
  [⟨.face 59,[⟨867,7421,3,false,false,381468⟩,⟨868,7422,6,false,false,61690⟩]⟩]

theorem match196 : passed cols frame189 groups196 = true := by decide +kernel

theorem cover196 : Covers (List.range' 867 2) :=
  (batch columns_checked frame189_checked match196).transport (by decide +kernel)

def frame190 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61723,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61728,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62344,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61724,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62462,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61727,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame190_checked : validFrame frame190 = true := by decide +kernel

def groups197 : List Group :=
  [⟨.face 10,[⟨869,7423,5,false,true,450⟩,⟨870,7424,6,false,false,61728⟩]⟩,
   ⟨.face 26,[⟨871,7427,6,false,false,61728⟩]⟩,
   ⟨.face 27,[⟨872,7430,6,false,false,61728⟩]⟩]

theorem match197 : passed cols frame190 groups197 = true := by decide +kernel

theorem cover197 : Covers (List.range' 869 4) :=
  (batch columns_checked frame190_checked match197).transport (by decide +kernel)

def frame191 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61215,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61729,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61216,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62461,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61730,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame191_checked : validFrame frame191 = true := by decide +kernel

def groups198 : List Group :=
  [⟨.face 34,[⟨873,7431,3,false,false,208⟩,⟨874,7432,6,true,true,61733⟩]⟩,
   ⟨.face 38,[⟨875,7435,3,true,false,616⟩,⟨876,7436,6,true,true,61733⟩]⟩,
   ⟨.face 39,[⟨877,7439,3,true,false,622⟩,⟨878,7440,6,true,true,61733⟩]⟩]

theorem match198 : passed cols frame191 groups198 = true := by decide +kernel

theorem cover198 : Covers (List.range' 873 6) :=
  (batch columns_checked frame191_checked match198).transport (by decide +kernel)

def frame192 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62430,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62451,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61736,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61746,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61735,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62464,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61745,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame192_checked : validFrame frame192 = true := by decide +kernel

def groups199 : List Group :=
  [⟨.face 25,[⟨879,7445,6,false,false,61746⟩]⟩,
   ⟨.face 40,[⟨880,7446,1,false,true,626⟩,⟨881,7447,1,true,true,242⟩,⟨882,7448,6,false,false,61746⟩]⟩]

theorem match199 : passed cols frame192 groups199 = true := by decide +kernel

theorem cover199 : Covers (List.range' 879 4) :=
  (batch columns_checked frame192_checked match199).transport (by decide +kernel)

def frame193 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62435,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62456,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61752,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61762,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62351,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61751,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62466,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61761,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame193_checked : validFrame frame193 = true := by decide +kernel

def groups200 : List Group :=
  [⟨.face 57,[⟨883,7453,0,false,false,337⟩]⟩]

theorem match200 : passed cols frame193 groups200 = true := by decide +kernel

theorem cover200 : Covers (List.range' 883 1) :=
  (batch columns_checked frame193_checked match200).transport (by decide +kernel)

def frame194 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨62239,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62448,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62467,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62470,![0,1,2,3,4,5]⟩,⟨61780,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62354,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61779,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame194_checked : validFrame frame194 = true := by decide +kernel

def groups201 : List Group :=
  [⟨.face 18,[⟨884,7456,6,false,false,61780⟩]⟩,
   ⟨.face 63,[⟨885,7461,3,true,true,334⟩]⟩]

theorem match201 : passed cols frame194 groups201 = true := by decide +kernel

theorem cover201 : Covers (List.range' 884 2) :=
  (batch columns_checked frame194_checked match201).transport (by decide +kernel)

def frame195 : Frame :=
  ⟨![2,5,6,10,11],
   fun i b => (if b then ![⟨62243,![1,2,3,4,5,0]⟩,⟨62359,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62440,![0,2,3,4,5,1]⟩,⟨62452,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,1,2,4,5,3]⟩,⟨62471,![0,1,2,4,5,3]⟩,⟨62472,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame195_checked : validFrame frame195 = true := by decide +kernel

def groups202 : List Group :=
  [⟨.face 49,[⟨886,7466,6,false,false,61792⟩]⟩,
   ⟨.face 63,[⟨887,7474,3,true,true,408774⟩,⟨888,7475,6,true,true,61791⟩]⟩]

theorem match202 : passed cols frame195 groups202 = true := by decide +kernel

theorem cover202 : Covers (List.range' 886 3) :=
  (batch columns_checked frame195_checked match202).transport (by decide +kernel)

def frame196 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62362,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61812,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61822,![0,1,2,3,4,5]⟩]
        else ![⟨62252,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62443,![0,2,3,4,5,1]⟩,⟨62462,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61811,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61821,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame196_checked : validFrame frame196 = true := by decide +kernel

def groups203 : List Group :=
  [⟨.face 19,[⟨889,7478,5,false,false,120⟩]⟩,
   ⟨.face 26,[⟨890,7481,6,true,true,61821⟩]⟩]

theorem match203 : passed cols frame196 groups203 = true := by decide +kernel

theorem cover203 : Covers (List.range' 889 2) :=
  (batch columns_checked frame196_checked match203).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188, ``cover189, ``cover190, ``cover191, ``cover192, ``cover193, ``cover194, ``cover195, ``cover196, ``cover197, ``cover198, ``cover199, ``cover200, ``cover201, ``cover202, ``cover203] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame197 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨62253,![1,2,3,4,5,0]⟩,⟨62363,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61814,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61824,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62469,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61813,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61823,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame197_checked : validFrame frame197 = true := by decide +kernel

def groups204 : List Group :=
  [⟨.face 41,[⟨891,7484,4,true,true,251⟩]⟩,
   ⟨.face 42,[⟨892,7487,6,false,false,61824⟩]⟩,
   ⟨.face 57,[⟨893,7490,4,true,true,251⟩]⟩,
   ⟨.face 59,[⟨894,7491,6,false,false,61824⟩]⟩,
   ⟨.face 61,[⟨895,7496,4,true,true,275⟩]⟩]

theorem match204 : passed cols frame197 groups204 = true := by decide +kernel

theorem cover204 : Covers (List.range' 891 5) :=
  (batch columns_checked frame197_checked match204).transport (by decide +kernel)

def frame198 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨60891,![1,2,3,4,5,0]⟩,⟨61291,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61730,![0,2,3,4,5,1]⟩,⟨62470,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61826,![0,1,2,3,4,5]⟩]
        else ![⟨60892,![1,2,3,4,5,0]⟩,⟨61292,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61729,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62473,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame198_checked : validFrame frame198 = true := by decide +kernel

def groups205 : List Group :=
  [⟨.face 63,[⟨896,7499,3,false,false,334⟩]⟩]

theorem match205 : passed cols frame198 groups205 = true := by decide +kernel

theorem cover205 : Covers (List.range' 896 1) :=
  (batch columns_checked frame198_checked match205).transport (by decide +kernel)

def frame199 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨62255,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨62464,![0,2,3,4,5,1]⟩,⟨62472,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61827,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61836,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61828,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61835,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame199_checked : validFrame frame199 = true := by decide +kernel

def groups206 : List Group :=
  [⟨.face 41,[⟨897,7502,6,false,false,61836⟩]⟩,
   ⟨.face 50,[⟨898,7507,1,true,true,290⟩]⟩,
   ⟨.face 51,[⟨899,7510,1,true,true,296⟩]⟩,
   ⟨.face 56,[⟨900,7513,6,false,false,61836⟩]⟩,
   ⟨.face 58,[⟨901,7516,6,false,false,61836⟩]⟩,
   ⟨.face 59,[⟨902,7517,6,false,false,61836⟩]⟩]

theorem match206 : passed cols frame199 groups206 = true := by decide +kernel

theorem cover206 : Covers (List.range' 897 6) :=
  (batch columns_checked frame199_checked match206).transport (by decide +kernel)

def frame200 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62370,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,2,3,4,5]⟩,⟨62484,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62426,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame200_checked : validFrame frame200 = true := by decide +kernel

def groups207 : List Group :=
  [⟨.face 23,[⟨903,7520,6,true,true,61875⟩]⟩]

theorem match207 : passed cols frame200 groups207 = true := by decide +kernel

theorem cover207 : Covers (List.range' 903 1) :=
  (batch columns_checked frame200_checked match207).transport (by decide +kernel)

def frame201 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61882,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62486,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61881,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame201_checked : validFrame frame201 = true := by decide +kernel

def groups208 : List Group :=
  [⟨.face 0,[⟨904,7521,6,false,false,61882⟩]⟩,
   ⟨.face 25,[⟨905,7524,2,true,true,153⟩]⟩]

theorem match208 : passed cols frame201 groups208 = true := by decide +kernel

theorem cover208 : Covers (List.range' 904 2) :=
  (batch columns_checked frame201_checked match208).transport (by decide +kernel)

def frame202 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62487,![0,1,2,3,5,4]⟩,⟨62488,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61888,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62429,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61887,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame202_checked : validFrame frame202 = true := by decide +kernel

def groups209 : List Group :=
  [⟨.face 52,[⟨906,7527,6,true,true,61887⟩]⟩]

theorem match209 : passed cols frame202 groups209 = true := by decide +kernel

theorem cover209 : Covers (List.range' 906 1) :=
  (batch columns_checked frame202_checked match209).transport (by decide +kernel)

def frame203 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62377,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,2,3,5,4]⟩,⟨62492,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62433,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame203_checked : validFrame frame203 = true := by decide +kernel

def groups210 : List Group :=
  [⟨.face 63,[⟨907,7532,0,true,true,373⟩]⟩]

theorem match210 : passed cols frame203 groups210 = true := by decide +kernel

theorem cover210 : Covers (List.range' 907 1) :=
  (batch columns_checked frame203_checked match210).transport (by decide +kernel)

def frame204 : Frame :=
  ⟨![3,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62480,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61904,![0,1,2,3,4,5]⟩]
        else ![⟨62263,![1,2,3,4,5,0]⟩,⟨62379,![1,2,3,4,5,0]⟩,⟨62435,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62486,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62491,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62493,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61903,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame204_checked : validFrame frame204 = true := by decide +kernel

def groups211 : List Group :=
  [⟨.face 43,[⟨908,7537,6,true,true,61903⟩]⟩,
   ⟨.face 63,[⟨909,7543,0,false,false,436156⟩]⟩]

theorem match211 : passed cols frame204 groups211 = true := by decide +kernel

theorem cover211 : Covers (List.range' 908 2) :=
  (batch columns_checked frame204_checked match211).transport (by decide +kernel)

def frame205 : Frame :=
  ⟨![3,4,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62438,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62494,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61914,![0,1,2,3,4,5]⟩]
        else ![⟨62266,![1,2,3,4,5,0]⟩,⟨62383,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62482,![0,1,3,4,5,2]⟩,⟨62489,![0,1,3,4,5,2]⟩,⟨62493,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61913,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame205_checked : validFrame frame205 = true := by decide +kernel

def groups212 : List Group :=
  [⟨.face 61,[⟨910,7550,6,false,false,61914⟩]⟩]

theorem match212 : passed cols frame205 groups212 = true := by decide +kernel

theorem cover212 : Covers (List.range' 910 1) :=
  (batch columns_checked frame205_checked match212).transport (by decide +kernel)

def frame206 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62442,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61956,![0,1,2,3,4,5]⟩]
        else ![⟨62278,![1,2,3,4,5,0]⟩,⟨62388,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62501,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61955,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame206_checked : validFrame frame206 = true := by decide +kernel

def groups213 : List Group :=
  [⟨.face 37,[⟨911,7553,6,true,true,61955⟩]⟩,
   ⟨.face 63,[⟨912,7556,4,false,false,287⟩]⟩]

theorem match213 : passed cols frame206 groups213 = true := by decide +kernel

theorem cover213 : Covers (List.range' 911 2) :=
  (batch columns_checked frame206_checked match213).transport (by decide +kernel)

def frame207 : Frame :=
  ⟨![3,6,7,9,11],
   fun i b => (if b then ![⟨62280,![1,2,3,4,5,0]⟩,⟨62390,![1,2,3,4,5,0]⟩,⟨62444,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62486,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62502,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61960,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61959,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame207_checked : validFrame frame207 = true := by decide +kernel

def groups214 : List Group :=
  [⟨.face 43,[⟨913,7561,6,false,false,61960⟩]⟩,
   ⟨.face 63,[⟨914,7565,4,true,true,449862⟩]⟩]

theorem match214 : passed cols frame207 groups214 = true := by decide +kernel

theorem cover214 : Covers (List.range' 913 2) :=
  (batch columns_checked frame207_checked match214).transport (by decide +kernel)

def frame208 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61962,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61961,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame208_checked : validFrame frame208 = true := by decide +kernel

def groups215 : List Group :=
  [⟨.face 22,[⟨915,7566,6,false,false,61962⟩]⟩,
   ⟨.face 25,[⟨916,7569,2,true,true,153⟩]⟩]

theorem match215 : passed cols frame208 groups215 = true := by decide +kernel

theorem cover215 : Covers (List.range' 915 2) :=
  (batch columns_checked frame208_checked match215).transport (by decide +kernel)

def frame209 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62503,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61968,![0,1,2,3,4,5]⟩]
        else ![⟨62282,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62445,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62488,![0,2,3,4,5,1]⟩,⟨62498,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61967,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame209_checked : validFrame frame209 = true := by decide +kernel

def groups216 : List Group :=
  [⟨.face 47,[⟨917,7574,1,false,false,272⟩]⟩,
   ⟨.face 55,[⟨918,7575,6,true,true,61967⟩]⟩]

theorem match216 : passed cols frame209 groups216 = true := by decide +kernel

theorem cover216 : Covers (List.range' 917 2) :=
  (batch columns_checked frame209_checked match216).transport (by decide +kernel)

def frame210 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61475,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62025,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62030,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61476,![1,2,3,4,5,0]⟩,⟨62461,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62026,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62029,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame210_checked : validFrame frame210 = true := by decide +kernel

def groups217 : List Group :=
  [⟨.face 38,[⟨919,7576,3,true,true,232⟩]⟩]

theorem match217 : passed cols frame210 groups217 = true := by decide +kernel

theorem cover217 : Covers (List.range' 919 1) :=
  (batch columns_checked frame210_checked match217).transport (by decide +kernel)

def frame211 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61481,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62507,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62031,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61482,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62486,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62032,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame211_checked : validFrame frame211 = true := by decide +kernel

def groups218 : List Group :=
  [⟨.face 34,[⟨920,7579,6,true,true,62035⟩]⟩,
   ⟨.face 38,[⟨921,7582,6,true,true,62035⟩]⟩,
   ⟨.face 42,[⟨922,7583,2,true,false,639⟩,⟨923,7584,6,true,true,62035⟩]⟩]

theorem match218 : passed cols frame211 groups218 = true := by decide +kernel

theorem cover218 : Covers (List.range' 920 4) :=
  (batch columns_checked frame211_checked match218).transport (by decide +kernel)

def frame212 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨61735,![1,2,3,4,5,0]⟩,⟨62487,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62042,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61736,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62041,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame212_checked : validFrame frame212 = true := by decide +kernel

def groups219 : List Group :=
  [⟨.face 33,[⟨924,7589,6,false,false,62042⟩]⟩,
   ⟨.face 44,[⟨925,7590,1,true,true,266⟩,⟨926,7591,6,false,false,62042⟩]⟩,
   ⟨.face 60,[⟨927,7594,1,true,true,362⟩]⟩,
   ⟨.face 62,[⟨928,7597,1,true,true,362⟩]⟩]

theorem match219 : passed cols frame212 groups219 = true := by decide +kernel

theorem cover219 : Covers (List.range' 924 5) :=
  (batch columns_checked frame212_checked match219).transport (by decide +kernel)

def frame213 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61751,![1,2,3,4,5,0]⟩,⟨62491,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62512,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62050,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62411,![1,2,3,4,5,0]⟩,⟨61752,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62518,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame213_checked : validFrame frame213 = true := by decide +kernel

def groups220 : List Group :=
  [⟨.face 44,[⟨929,7600,6,true,true,62049⟩]⟩,
   ⟨.face 45,[⟨930,7603,6,true,true,62049⟩]⟩,
   ⟨.face 63,[⟨931,7606,0,false,false,373⟩]⟩]

theorem match220 : passed cols frame213 groups220 = true := by decide +kernel

theorem cover220 : Covers (List.range' 929 3) :=
  (batch columns_checked frame213_checked match220).transport (by decide +kernel)

def frame214 : Frame :=
  ⟨![5,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62413,![1,2,3,4,5,0]⟩,⟨62467,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,4,5]⟩]
        else ![⟨62298,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62520,![0,1,2,3,4,5]⟩,⟨62059,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame214_checked : validFrame frame214 = true := by decide +kernel

def groups221 : List Group :=
  [⟨.face 22,[⟨932,7609,6,true,true,62059⟩]⟩,
   ⟨.face 63,[⟨933,7612,3,false,false,334⟩]⟩]

theorem match221 : passed cols frame214 groups221 = true := by decide +kernel

theorem cover221 : Covers (List.range' 932 2) :=
  (batch columns_checked frame214_checked match221).transport (by decide +kernel)

def frame215 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨62300,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62496,![1,2,3,4,5,0]⟩,⟨62506,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62521,![0,1,2,3,4,5]⟩,⟨62064,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62415,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62063,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame215_checked : validFrame frame215 = true := by decide +kernel

def groups222 : List Group :=
  [⟨.face 26,[⟨934,7615,6,false,false,62064⟩]⟩,
   ⟨.face 63,[⟨935,7618,2,true,true,357⟩]⟩]

theorem match222 : passed cols frame215 groups222 = true := by decide +kernel

theorem cover222 : Covers (List.range' 934 2) :=
  (batch columns_checked frame215_checked match222).transport (by decide +kernel)

def frame216 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62420,![1,2,3,4,5,0]⟩,⟨61811,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,4,5]⟩]
        else ![⟨62309,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61812,![1,2,3,4,5,0]⟩,⟨62500,![1,2,3,4,5,0]⟩,⟨62516,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62089,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame216_checked : validFrame frame216 = true := by decide +kernel

def groups223 : List Group :=
  [⟨.face 30,[⟨936,7621,6,true,true,62089⟩]⟩]

theorem match223 : passed cols frame216 groups223 = true := by decide +kernel

theorem cover223 : Covers (List.range' 936 1) :=
  (batch columns_checked frame216_checked match223).transport (by decide +kernel)

def frame217 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨62310,![1,2,3,4,5,0]⟩,⟨62421,![1,2,3,4,5,0]⟩,⟨61813,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61814,![1,2,3,4,5,0]⟩,⟨62501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62519,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame217_checked : validFrame frame217 = true := by decide +kernel

def groups224 : List Group :=
  [⟨.face 45,[⟨937,7624,6,false,false,62092⟩]⟩]

theorem match224 : passed cols frame217 groups224 = true := by decide +kernel

theorem cover224 : Covers (List.range' 937 1) :=
  (batch columns_checked frame217_checked match224).transport (by decide +kernel)

def frame218 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨61117,![1,2,3,4,5,0]⟩,⟨61575,![1,2,3,4,5,0]⟩,⟨62473,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62025,![1,2,3,4,5,0]⟩,⟨62520,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,4,5]⟩]
        else ![⟨61118,![1,2,3,4,5,0]⟩,⟨61576,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62026,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame218_checked : validFrame frame218 = true := by decide +kernel

def groups225 : List Group :=
  [⟨.face 62,[⟨938,7626,0,true,true,488902⟩]⟩]

theorem match225 : passed cols frame218 groups225 = true := by decide +kernel

theorem cover225 : Covers (List.range' 938 1) :=
  (batch columns_checked frame218_checked match225).transport (by decide +kernel)

def frame219 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨61123,![1,2,3,4,5,0]⟩,⟨61581,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62502,![1,2,3,4,5,0]⟩,⟨62031,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,4,5]⟩]
        else ![⟨61124,![1,2,3,4,5,0]⟩,⟨61582,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62032,![1,2,3,4,5,0]⟩,⟨62521,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame219_checked : validFrame frame219 = true := by decide +kernel

def groups226 : List Group :=
  [⟨.face 43,[⟨939,7628,4,false,true,489415⟩]⟩,
   ⟨.face 47,[⟨940,7631,6,false,false,62096⟩]⟩,
   ⟨.face 49,[⟨941,7635,1,false,false,489460⟩]⟩]

theorem match226 : passed cols frame219 groups226 = true := by decide +kernel

theorem cover226 : Covers (List.range' 939 3) :=
  (batch columns_checked frame219_checked match226).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover204, ``cover205, ``cover206, ``cover207, ``cover208, ``cover209, ``cover210, ``cover211, ``cover212, ``cover213, ``cover214, ``cover215, ``cover216, ``cover217, ``cover218, ``cover219, ``cover220, ``cover221, ``cover222, ``cover223, ``cover224, ``cover225, ``cover226] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section SumComplete1041
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1041_00
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1041_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1041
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
  (Covers.append (Covers.append (Covers.append cover216 (Covers.append cover217 cover218)) (Covers.append cover219 (Covers.append cover220 cover221))) (Covers.append (Covers.append cover222 (Covers.append cover223 cover224)) (Covers.append cover225 (Covers.append cover226 cover227))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered (Covers.append packet3_covered packet4_covered))) (Covers.append (Covers.append packet5_covered packet6_covered) (Covers.append packet7_covered (Covers.append packet8_covered packet9_covered))))

theorem complete : Covers (List.range 947) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1041

-- cert31 section MultiArith1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1041

/-! Interpret the four determinant blocks of the point 1041 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1041 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1041.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1041.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1041.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1041.bindings base B r
  have low' : Trace414.Low (MinorProducts1041.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1041.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1041.truth base B r,MinorProducts1041.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1041.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1041.sound prod
    (SumBatch1041.all SumBatch1041.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section MultiEnd1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1041

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1041
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x6e9928a10,0x641008a00) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1041

-- cert31 section Point1041Section
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1041Keys
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1041

/-! Qualitative permanence for all 4 signed applications of point 1041.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1041Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1041Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1041.required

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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1041Section

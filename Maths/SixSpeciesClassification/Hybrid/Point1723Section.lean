import Maths.SixSpeciesClassification.Hybrid.FrontierRefute1723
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

-- cert31 section MultiRefute1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1723 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section MultiPrefix1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 3936
def cramer : Clauses := (raw.drop 3936).take 182
def walls : Clauses := (raw.drop 4118).take 129
def columns : Clauses := (raw.drop 4247).take 121
def incidence : Clauses := (raw.drop 4368).take 1175
def gains : Clauses := (raw.drop 5543).take 629
def ordered : Clauses := (raw.drop 6172).take 466
def connected : Clauses := (raw.drop 6638).take 1794
def saturation : Clauses := (raw.drop 8432).take 103
def portfolios : Clauses := raw.drop 8535
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 8536 ∧
    weak.length = 3936 ∧
    cramer.length = 182 ∧
    walls.length = 129 ∧
    columns.length = 121 ∧
    incidence.length = 1175 ∧
    gains.length = 629 ∧
    ordered.length = 466 ∧
    connected.length = 1794 ∧
    saturation.length = 103 ∧
    portfolios.length = 1 := by
  have total : raw.length = 8536 := by decide +kernel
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
  refine join 3936 h0 ?_
  refine join 182 h1 ?_
  rw [List.drop_drop]
  refine join 129 h2 ?_
  rw [List.drop_drop]
  refine join 121 h3 ?_
  rw [List.drop_drop]
  refine join 1175 h4 ?_
  rw [List.drop_drop]
  refine join 629 h5 ?_
  rw [List.drop_drop]
  refine join 466 h6 ?_
  rw [List.drop_drop]
  refine join 1794 h7 ?_
  rw [List.drop_drop]
  refine join 103 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section MultiGraph1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1723.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section MultiPortfolio1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1723 excludes subsets of the given
7-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1723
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioFilteredResident.group .p1723))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioFilteredResident.key .p1723) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioFilteredResident.not_saturated .p1723 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioFilteredResident.key .p1723) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioFilteredResident.key .p1723) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1723

-- cert31 section MultiTrace1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1723

/-! One group of 7 faces at point 1723. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62557,517734,565617,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 2822,5342,6602,7862,9122,12902,17942,19222,19262,19302,19322,19342,19362,19382,19462,3102,5622,6882,8142,9402,13182,18222,
    20742,23262,25782,27042,28302,29562,30822,35862,19502,37142,19582,37222,19662,37302,3302,5822,7082,8342,9602,13382,18422,20942,
    23462,25982,27242,28502,29762,31022,36062,38582,43622,48662,3522,6042,7302,8562,9822,13602,18642,21162,23682,26202,27462,28722,
    29982,31242,36282,38802,43842,48882,6122,7382,8642,9902,18722,26282,27542,28802,30062,36362,38882,48962,3682,6202,7462,8722,
    9982,13762,18802,21322,23842,26362,27622,28882,30142,31402,36442,38962,44002,49042,3722,6242,7502,8762,10022,13802,18842,21362,
    23882,26402,27662,28922,30182,31442,36482,39002,44042,49082,303,1563,2823,4083,5343,6603,7863,9123,10383,11643,12903,14163,
    15423,16683,17943,20463,21723,22983,24243,25503,26763,28023,29283,30543,31803,33063,34323,35583,36843,38103,39363,40623,41883,43143,
    44403,45663,46923,48183,366964,366965,366966,287584,287585,287586,208204,208205,208206,128824,128825,128826,49444,49446,49447,50703,51963,53223,
    54483,55743,57003,58263,59523,60783,62043,63303,64563,65823,67083,68343,69603,70863,72123,73383,74643,75903,77163,78423,309,583,
    1843,3103,4363,5623,6883,8143,9403,10663,11923,13183,14443,15703,16963,18223,337004,337005,337006,257624,257625,257626,178244,178245,
    178246,98864,98865,98866,19484,19486,19488,20743,22003,23263,24523,25783,27043,28303,29563,30823,32083,33343,34603,35863,38383,39643,
    40903,42163,43423,44683,45943,47203,48463,49723,50983,52243,53503,54763,56023,57283,58543,59803,61063,62323,63583,64843,66103,67363,
    68623,69883,71143,72403,73663,74923,76183,77443,78703,589,783,2043,3303,4563,5823,7083,8343,9603,10863,12123,13383,14643,
    15903,17163,18423,19683,20943,22203,23463,24723,25983,27243,28503,29763,31023,32283,33543,34803,36063,37323,38583,39843,41103,42363,
    43623,44883,46143,47403,48663,51183,52443,53703,54963,56223,57483,58743,60003,61263,62523,63783,381304,381305,381306,301924,301925,301926,
    222544,222545,222546,143164,65043,66303,67563,68823,386344,386345,386346,306964,306965,306966,227584,227585,227586,148204,70083,71343,72603,73863,
    75123,76383,77643,78903,789,1003,2263,3523,4783,6043,7303,8563,9823,11083,12343,13603,14863,16123,17383,18643,19903,21163,
    22423,23683,24943,26203,27463,28723,29983,31243,32503,33763,35023,36283,37543,38803,40063,41323,42583,43843,45103,46363,47623,48883,
    50143,51403,52663,53923,55183,56443,57703,58963,60223,61483,62743,65263,66523,67783,69043,70303,71563,72823,391604,391605,391606,312224,
    312225,312226,232844,232845,232846,153464,75343,76603,77863,79123,1009,1083,2343,3603,4863,6123,7383,8643,9903,11163,12423,13683,
    14943,16203,17463,18723,19983,21243,22503,23763,25023,26283,27543,28803,30063,31323,32583,33843,35103,36363,37623,38883,40143,41403,
    42663,43923,45183,46443,47703,48963,50223,51483,52743,54003,55263,56523,57783,59043,60303,61563,62823,64083,65343,66603,67863,70383,
    71643,72903,74163,75423,394204,394205,394206,314824,314825,314826,235444,235445,235446,156064,156065,156066,76684,76685,76688,77943,79203,1089,
    1163,2423,3683,4943,6203,7463,8723,9983,11243,12503,13763,15023,16283,17543,18803,20063,21323,22583,23843,25103,26363,27623,
    28883,30143,31403,32663,33923,35183,36443,37703,38963,40223,41483,42743,44003,45263,46523,47783,49043,50303,51563,52823,54083,55343,
    56603,57863,59123,60383,61643,62903,64163,65423,66683,67943,69203,70463,71723,72983,75503,394284,394285,394286,314904,314905,314906,235524,
    235525,235526,156144,156145,156146,76764,76765,76768,78023,79283,1169,1203,2463,3723,4983,6243,7503,8763,10023,11283,12543,13803,
    15063,16323,17583,18843,20103,21363,22623,23883,25143,26403,27663,28923,30183,31443,32703,33963,35223,36483,355264,355265,355266,275884,
    275885,275886,196504,196505,196506,117124,117125,117126,37744,37745,37747,39003,40263,41523,42783,44043,45303,46563,47823,49083,50343,51603,
    52863,54123,55383,56643,57903,59163,60423,61683,62943,64203,65463,66723,67983,69243,70503,71763,73023,74283,75543,78063,79323,1209,
    53,1313,3833,5093,6353,7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,
    29033,30293,31553,32813,34073,35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,
    56753,58013,59273,60533,61793,63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,93,1353,2613,
    3873,6393,7653,8913,10173,11433,12693,13953,15213,16473,17733,18993,20253,21513,22773,24033,25293,26553,27813,29073,30333,31593,
    32853,34113,35373,36633,37893,39153,40413,41673,42933,44193,45453,46713,47973,49233,50493,51753,53013,54273,55533,56793,58053,59313,
    60573,61833,63093,64353,65613,66873,68133,69393,70653,71913,73173,74433,75693,76953,78213,99,113,1373,2633,3893,5153,7673,
    8933,10193,11453,12713,13973,15233,16493,17753,19013,20273,21533,22793,24053,25313,26573,27833,29093,30353,31613,32873,34133,35393,
    36653,37913,39173,40433,41693,42953,44213,45473,46733,47993,49253,50513,51773,53033,54293,55553,56813,58073,59333,60593,61853,63113,
    64373,65633,66893,68153,69413,70673,71933,73193,74453,75713,76973,78233,119,133,1393,2653,3913,5173,6433,8953,10213,11473,
    12733,13993,15253,16513,17773,19033,20293,21553,22813,24073,25333,26593,27853,29113,30373,31633,32893,34153,35413,36673,37933,39193,
    40453,41713,42973,44233,45493,46753,48013,49273,50533,51793,53053,54313,55573,56833,58093,59353,60613,61873,63133,64393,65653,66913,
    68173,69433,70693,71953,73213,74473,75733,76993,78253,139,153,1413,2673,3933,5193,6453,7713,10233,11493,12753,14013,15273,
    16533,17793,19053,20313,21573,22833,24093,25353,26613,27873,29133,30393,31653,32913,34173,35433,36693,37953,39213,40473,41733,42993,
    44253,45513,46773,48033,49293,50553,51813,53073,54333,55593,56853,58113,59373,60633,61893,63153,64413,65673,66933,68193,69453,70713,
    71973,73233,74493,75753,77013,78273,159,213,1473,2733,3993,5253,6513,7773,9033,10293,11553,14073,15333,16593,17853,19113,
    20373,21633,22893,24153,25413,26673,27933,29193,30453,31713,32973,34233,35493,36753,38013,39273,40533,41793,43053,44313,45573,46833,
    48093,49353,50613,51873,53133,54393,55653,56913,58173,59433,60693,61953,63213,64473,65733,66993,68253,69513,70773,72033,73293,74553,
    75813,77073,78333,219,293,1553,2813,4073,5333,6593,7853,9113,10373,11633,12893,14153,15413,16673,19193,20453,21713,22973,
    24233,25493,26753,28013,29273,30533,31793,33053,34313,35573,36833,38093,39353,40613,41873,43133,44393,45653,46913,48173,49433,50693,
    51953,53213,54473,55733,56993,58253,59513,60773,62033,63293,64553,65813,67073,68333,69593,70853,72113,73373,74633,75893,77153,78413,
    299,333,1593,2853,4113,5373,6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,26793,
    28053,29313,30573,31833,33093,34353,35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,54513,
    55773,57033,58293,59553,60813,62073,63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,373,1633,
    2893,4153,5413,6673,7933,9193,10453,11713,12973,14233,15493,16753,18013,19273,20533,21793,24313,25573,26833,28093,29353,30613,
    31873,33133,34393,35653,36913,38173,39433,40693,41953,43213,44473,45733,46993,48253,49513,50773,52033,53293,54553,55813,57073,58333,
    59593,60853,62113,63373,64633,65893,67153,68413,69673,70933,72193,73453,74713,75973,77233,78493,379,413,1673,2933,4193,5453,
    6713,7973,9233,10493,11753,13013,14273,15533,16793,18053,19313,20573,21833,23093,24353,26873,28133,29393,30653,31913,33173,34433,
    35693,36953,38213,39473,40733,41993,43253,44513,45773,47033,48293,49553,50813,52073,53333,54593,55853,57113,58373,59633,60893,62153,
    63413,64673,65933,67193,68453,69713,70973,72233,73493,74753,76013,77273,78533,419,433,1693,2953,4213,5473,6733,7993,9253,
    10513,11773,13033,14293,15553,16813,18073,19333,20593,21853,23113,24373,25633,28153,29413,30673,31933,33193,34453,35713,36973,38233,
    39493,40753,42013,43273,44533,45793,47053,48313,49573,50833,52093,53353,54613,55873,57133,58393,59653,60913,62173,63433,64693,65953,
    67213,68473,69733,70993,72253,73513,74773,76033,77293,78553,439,453,1713,2973,4233,5493,6753,8013,9273,10533,11793,13053,
    14313,15573,16833,18093,19353,20613,21873,23133,24393,25653,26913,29433,30693,31953,33213,34473,35733,36993,38253,39513,40773,42033,
    43293,44553,45813,47073,48333,49593,50853,52113,53373,54633,55893,57153,58413,59673,60933,62193,63453,64713,65973,67233,68493,69753,
    71013,72273,73533,74793,76053,77313,78573,459,473,1733,2993,4253,5513,6773,8033,9293,10553,11813,13073,14333,15593,16853,
    18113,19373,20633,21893,23153,24413,25673,26933,28193,30713,31973,33233,34493,35753,37013,38273,39533,40793,42053,43313,44573,45833,
    47093,48353,49613,50873,52133,53393,54653,55913,57173,58433,59693,60953,62213,63473,64733,65993,67253,68513,69773,71033,72293,73553,
    74813,76073,77333,78593,479,493,1753,3013,4273,5533,6793,8053,9313,10573,11833,13093,14353,15613,16873,18133,19393,20653,
    21913,23173,24433,25693,26953,28213,29473,31993,33253,34513,35773,37033,38293,39553,40813,42073,43333,44593,45853,47113,48373,49633,
    50893,52153,53413,54673,55933,57193,58453,59713,60973,62233,63493,64753,66013,67273,68533,69793,71053,72313,73573,74833,76093,77353,
    78613,499,573,1833,3093,4353,5613,6873,8133,9393,10653,11913,13173,14433,15693,16953,18213,19473,20733,21993,23253,24513,
    25773,27033,28293,29553,30813,32073,33333,34593,37113,38373,39633,40893,42153,43413,44673,45933,47193,48453,49713,50973,52233,53493,
    54753,56013,57273,58533,59793,61053,62313,63573,64833,66093,67353,68613,69873,71133,72393,73653,74913,76173,77433,78693,579,613,
    1873,3133,4393,5653,6913,8173,9433,10693,11953,13213,14473,15733,16993,18253,19513,20773,22033,23293,24553,25813,27073,28333,
    29593,30853,32113,33373,34633,35893,37153,39673,40933,42193,43453,44713,45973,47233,48493,49753,51013,52273,53533,54793,56053,57313,
    58573,59833,61093,62353,63613,64873,66133,67393,68653,69913,71173,72433,73693,74953,76213,77473,78733,619,693,1953,3213,4473,
    5733,6993,8253,9513,10773,12033,13293,14553,15813,17073,18333,19593,20853,22113,23373,24633,25893,27153,28413,29673,30933,32193,
    33453,34713,35973,37233,38493,39753,41013,42273,44793,46053,47313,48573,49833,51093,52353,53613,54873,56133,57393,58653,59913,61173,
    62433,63693,64953,66213,67473,68733,69993,71253,72513,73773,75033,76293,77553,78813,699,773,2033,3293,4553,5813,7073,8333,
    9593,10853,12113,13373,14633,15893,17153,18413,19673,20933,22193,23453,24713,25973,27233,28493,29753,31013,32273,33533,34793,36053,
    37313,38573,39833,41093,42353,43613,44873,46133,47393,49913,51173,52433,53693,54953,56213,57473,58733,59993,61253,62513,63773,65033,
    66293,67553,68813,70073,71333,72593,73853,75113,76373,77633,78893,779 ]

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

theorem portfolio_checked : MultiPortfolio1723.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x58ac11a14,0x580400004) t arithmetic) :
    WallInput.Required (0x58ac11a14,0x580400004) :=
  MultiPortfolio1723.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section MultiCramer1723
-- Generated by generate.py from the portfolio core at 1723 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1723
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x58ac11a14,0x580400004)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92abc2490509923c314895788c91d442eb1b91cca04825e7915d0f47b65692a32d48fc7492339c488ce391c40b481d5290e4e9473e30929a9848f3df922b0748844e91bb764814bd914be547a52c90dc5447359b906cc346c60a92920348eb4a922272487bb991b2e1480c2890d3bf472d068ff49d464de492896e48e2b59219dd48732491aa4c480393913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x92c62a491f7192bd954916dc924e0448a74b92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda48962191cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a8baac642040d80560c36af5390e592473ed97a3c1e309565929b4148f488922bb04884f791bc1f481566914c8e47a5d5906d6c46c6b379c3f8301d3f9292ac48ebf391b38a480cd19143f9479d4090d468472daf9064d746be1e8ff546464e8d92c581491ec892bcec491633
        else
          if p < 3 then
            0x92adbd490704923e2c48977391ce9b4827e2915f0a47b85192a52848fe6f923597488ede91c606481f4d91567547afbc8601bb3c5b0280575e36b0a590e6e447402b7a3d703096b792c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a892a47f48fdc69234ee488e3591c55d481ea490e63b473f82929bea48f531922c594885a091bcc848160f914d3747a67e90dda64736ed906e1546c75c
          else
            0x92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a8c9db642f6fd91d8824831c992c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b18c9d0d42f65491d7d94831208c2d7c4286c386831f3cdc6692ae664907ad923ed548981c8c947842edbf91cf4448288b915fb347b8fa8bb556420e9d860af93c644080609c36b9e392c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d730483077
      else
        if p < 6 then
          if p < 5 then
            0x929bf748f53e922c664885ad91bcd548161c90ddb34736fa92c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec391d5eb482f3292ac784905bf923ce748962e91cd5648269d86789c3cd1e3915dc547b70c92a3e348fd2a923452488d9991c4c1481e0890e59f473ee6929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a473651906d7946c6c09292b948ec00922328487c6f91b397480cde90d475472dbc8ff553464e9a92ca2049236792c9774922be
          else
            0x92b7b14910f892482048a16791d88f4831d692c83249217992bf9d4918e492500c48a9538ca5af42fef692ae734907ba923ee248982991cf5148289892c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a01591d73d48308492adca490711923e3948978091cea84827ef8c244b427d92915f1747b85e92a53548fe7c9235a4488eeb91c613481f5a90e6f147403892c6e049202792be4b491792924eba48a8018ca45d42fda492ad21490668923d904896d791cdff482746
        else
          if p < 7 then
            0x91568f47afd68bac324205798601d53c5b1c90e6fe4740457a3d8a3096d192c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7991d6a1482fe892ad2e490675923d9d4896e491ce0c482753915e7b47b7c292a49948fde0923508488e4f91c577481ebe90e655473f9c929c0448f54b922c734885ba914d5147a69890ddc0473707906e2f46c77692ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc
          else
            0x91d89c4831e38683e23cdd2992c83f49218692bfaa4918f192501948a96092b71549105c92478448a0cb8c9d2742f66e91d7f348313a8c2d964286dd8683393cdc8092ae804907c7923eef48983691cf5e4828a5867aa43cd3eb915fcd47b9148bb570420eb7860b133c645a8060b636b9fd92c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe899235b1488ef891c620481f67
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x91d8a94831f092c84c49219392bfb74918fe92502648a96d8ca5c942ff1092ae8d4907d4923efc48984391cf6b4828b292c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892a54f48fe969235be488f0591c62d481f7490e70b47405292ca3a49238192c9914922d892c0fc491a4392516b48aab292c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be49110592482d48a174
          else
            0x9250dc48aa2392b7d849111f92484748a18e91d8b64831fd8c2e594287a092c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e58c9d4142f68891d80d4831548c2db04286f78683533cdc9a92ae9a4907e1923f0948985091cf784828bf8c251b427e62915fe747b92e8bb58a420ed1860b2d3c64748060d036ba1792ca4749238e92c99e4922e592c109491a5092517848aabf8ca71b43006292c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a181
        else
          if p < 11 then
            0x906d7a46c6c19292ba48ec0191b398480cdf914407479d4e90d476472dbd9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b8c9df742f73e91d8c348320a8c2e664287ad8684093cdd5092ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b4
          else
            0x92ad22490669923d914896d891ce00482747915e6f47b7b692a48d48fdd49234fc488e4391c56b481eb290e649473f90922c674885ae91bcd648161d914d4547a68c90ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a75992b50e490e5592457d489ec491d5ec482f3392ac794905c0923ce848962f91cd5748269e915dc647b70d92a3e448fd2b923453488d9a91c4c2481e0991553147ae7890e5a0473ee7929b4f48f496922bbe48850591bc2d481574914c9c47a5e3
      else
        if p < 14 then
          if p < 13 then
            0x92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92ae744907bb923ee348982a8c948642edcd91cf52482899915fc147b90892c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a01691d73e48308592adcb490712923e3a48978191cea94827f0915f1847b85f92a53648fe7d9235a5488eec91c614481f5b91568347afca90e6f247403992c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc
          else
            0x92c7974920de92bf0249184992b66d490fb49246dc48a02391d74b48309292a54348fe8a9235b2488ef991c621481f6891569047afd792be594917a092b5c4490f0b91d6a2482fe992ad2f490676915e7c47b7c392a49a48fde191c578481ebf9155e747af2e90e656473f9d929c0548f54c914d5247a699906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa692c8dc49222392c04749198e9250b648a9fd92b7b24910f992482148a1688c9dc442f70b91d8904831d7
        else
          if p < 15 then
            0x915fdb47b92292c7a44920eb92bf0f49185692b67a490fc19246e948a03091d75848309f92ade549072c915f3247b87992a55048fe979235bf488f0691c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab392c8e949223092c05449199b92b7bf49110692482e48a17591d89d4831e492c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b92ae814907c8923ef048983791cf5f4828a6915fce47b915
          else
            0x92c06e4919b592b7d949112092484848a18f91d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac092c8f649223d92c0614919a892b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x91ce0e482755915e7d47b7c492a49b48fde292350a488e5191c579481ec090e657473f9e929c0648f54d922c754885bc914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae792ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa3192b7e649112d92485548a19c8c9df842f73f91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd92c90349224a
          else
            0x92501b48a96292b71749105e92478648a0cd91d7f548313c92ae824907c9923ef148983891cf604828a7867aa63cd3ed915fcf47b91692c7984920df92bf0349184a924f7248a8b992b66e490fb59246dd48a02491d74c48309392add9490720923e4848978f91ceb74827fe915f2647b86d92a54448fe8b9235b3488efa91c622481f6991569147afd890e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b91d6a3482fea92ad30490677923d9f4896e6
        else
          if p < 19 then
            0x92502848a96f8ca5cb42ff1292ae8f4907d6923efe48984591cf6d4828b492c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b915f3347b87a92a55148fe989235c0488f0791c62f481f7690e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab492c8ea49223192c05549199c9250c448aa0b92b7c049110792482f48a17691d89e4831e58683e43cdd2b92c84149218892bfac4918f3
          else
            0x92518748aace92c90449224b92c06f4919b69250de48aa2592b7da49112192484948a19091d8b84831ff8c2e5b4287a292c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c18c251d427e64915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18391d8ab4831f292c84e49219592bfb9491900
      else
        if p < 22 then
          if p < 21 then
            0x92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92b67c490fc39246eb48a03292ade749072e915f3447b87b92a55248fe999235c1488f0891569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae892ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c92ca5649239d92c9ad4922f492c118491a5f
          else
            0x92c119491a6092518848aacf92c90549224c92c0704919b792b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e891d81048315792ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac292c8f849223f92c0634919aa92b7ce49111592483d48a18491d8ac4831f392c84f49219692bfba49190192502948a97092b72549106c92479448a0db91d80348314a
        else
          if p < 23 then
            0x92484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc92c91249225992c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d86840c3cdd5392ca5749239e92c9ae4922f5
          else
            0x92c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f8c2e6b4287b292ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea92ca654923ac92c9bc49230392c127491a6e92519648aadd8ca73943008092c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b892b7dc491123
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x8b3a8c85902f363f198c80aa426a6085f72b36a6158b31f785879a7fdd3d308c2785180935c6f37418f242d15c3cb76e4182a93bd84c7fd4a8849fe373a0cc4259363caed98b905e3694eb417a143bcfb736255a7a21b68ab13c35b5c92a610f8a41ab7eecf12f9bdb2447217e7d607328a692ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb92ca664923ad92c9bd492304
          else
            0x3641148ca4508c9bbb8681cd8c9326427cdc420d4b3c62ee805f4a8c8a914274478670a38b3bde85918136406b42db438c126b85f87d418c90308d7985195b35c845741a448ca3a78c2b818681248c927d8c22ec420ca23c624536b7e88c89e88c1a57866ffa8b3b358590d87fe67b42da9a426b098ba231804d778ac30f8518b27f6e554262748044e241835230843b4113c17f65c07411068a4ae96df7188c9a6942841f86807b8c22438677e6420bf93c619c805df88c893f4272f5866f51
        else
          if p < 27 then
            0x8c8b474274fd8671598b3c943beb7e7fe7da42ec7a3cd28c8c8209426bbf86681b8b33563be24042fcfb8c9b1f4284d5868131427c408bb3683c625236b7f58c89f54273ab8670074194898590e57fe6888c81608c11cf3cc0b941fb8585f7e1418bf436373a7a3396411c638518bf2a72ef42d2128c093a3cb8243bd902362ea540a43d84a09942ff9242876c3cdd0f42fee98c24e7867a8a8ca4f942f5ab8c2cd342ed16427d858bb4ad860a50805ff342e4818c1ba986714c4195ce3beb71
          else
            0x42ed3d8c2465420e1b860a778c8b614275178671738b3cae3beb987fe7f48ca70e4287868ca5bc8c94928c250142fe5a8c9c7e8c2ced3cdbd742ed30427d9f8bb4c780600d8c8b548c1bc33ccaad4195e83beb8b36412e42fdb142f51c8c2c443cdb2e42ec87427cf68609c1805f6442e3f28c1b1a3cca048b3bf83beae23640858c82168ba2f43c51de418caa8ac3d23b72bc741a5e42f70a8c2e323cdd1c8c9485427e3b867a9742fe4d8c9c714286278682838c93dc420e01860a5d36b947
      else
        if p < 30 then
          if p < 29 then
            0x80576c4195dc3beb7f3641227a3d7e42f5108c2c383cdb228bb4128609b536b89f8c8a9f8670b18b3bec85918f3640793c51d2804e2e7a3440851969741a5242f4674284d63cda798bb36986090c805eaf8c1a6586700842041b80561a8b3b438590e67fe68930957341fb863c512936a6cc8ac31d7f6e63301d4d8b99aa369e377a2b027f65ce7411142fa5278ca68c8ca72842ffc68c9dea8ca5d642edf3867abe42ffb942f7243cdd368c949f427e55867ab18ca5208c9c8b42864186829d
          else
            0x4300638c9dde4287948ca5ca8c9d358683478c94a0427e56420ec53c64688060c442f5d38c2cfb8bb4d58c8b624275183c5b2a8b3caf7a3d984300568c9dd18c2e408ca5bd8c2d9786833a8c94938c2502420eb83c645b36b9fe42f5c64286358c8b558c1bc442057a36b0c042858c8bb41f8c1b1b36b0178b3bf97a3ce241fc3c8ac3d38ca7028c2e338683d68c9d1b4286d186832d8c24f5867a98420eab3c644e8060aa8c9c724286283cdbcb420e023c63a536b94842e48f8c1bb73c5b10
        else
          if p < 31 then
            0x420e1d860a7936b96342e4aa8c1bd23ccabc4195f78592538ca71042f71942878842ff058c9d294286df86833b427e4a8bb5723c645c36b9ff8c9c808c2cef3cdbd98bb4c9860a6c80600f42e49d42750c8671688bac343c5b1e8b3ca37fe7e93096d342f51e8c2c463cdb30420d678609c3805f668c8aad4274638670bf85919d7fe7408ba2f63c51e0308d95411d1b8519778ca7438ca68d8c2e6786840a43007042f7324287a18ca5d742f6898c2db142edf4427e638bb58b860b2e8060d1
          else
            if p < 32 then
              0x43007342f7358c2e5d8ca5da8c9d454286fb86835742edf78c251f420ed5860b3143007f8c2e698ca72b42f7344287a342ff208c9d448c2db33cdc9d42edf6427e658bb58d8060d38ca71e42f72742879642ff1342f67e8c2da63cdc9042ede9427e58860b238060c68c9c8e8bb4d742e4ab4205898601e58b3cb143008b8c9df94287af86840b8ca72a8c9dec3cdd4542ff1f8c9d434286f98683558c94ae420ed3860b2f36ba1942f7268c2e4e3cdd3842ede83cd3fa8c9c8d42864386829f
            else
              0x8ca7474300818ca69142f7438ca7468ca6908c9dfb86840d

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62556 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62556 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1723

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1723 (table)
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

theorem cramer_checked : cramer.length = 182 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section WallGroup1723
-- Generated by generate.py from 1723 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1723

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1723
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1723 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4119 through 4148.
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
   ⟨5,[(838,false),(60501,false)]⟩,
   ⟨6,[(839,false),(60501,false)]⟩,
   ⟨7,[(840,false),(60501,false)]⟩,
   ⟨8,[(841,false),(60501,false)]⟩,
   ⟨9,[(842,false),(60501,false)]⟩,
   ⟨10,[(843,false),(60501,false)]⟩,
   ⟨11,[(844,false),(60501,false)]⟩,
   ⟨12,[(845,false),(60501,false)]⟩,
   ⟨13,[(846,false),(60501,false)]⟩,
   ⟨14,[(847,false),(60501,false)]⟩,
   ⟨15,[(848,false),(60501,false)]⟩,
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

-- Optional core positions 4149 through 4178.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60517,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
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
   ⟨54,[(887,false),(60517,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4179 through 4185.
def bundle2 : Bundle :=
  ⟨(![0,1,3,4,8],false,5), ⟨60575,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨6,[(839,false),(60575,false)]⟩,
   ⟨14,[(847,false),(60575,false)]⟩,
   ⟨16,[(849,false),(60575,false)]⟩,
   ⟨20,[(853,false),(60575,false)]⟩,
   ⟨22,[(855,false),(60575,false)]⟩,
   ⟨24,[(857,false),(60575,false)]⟩,
   ⟨28,[(861,false),(60575,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4186 through 4189.
def bundle3 : Bundle :=
  ⟨(![0,2,4,5,10],false,3), ⟨60817,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62081,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨22,[(855,false),(60817,false),(62184,false)]⟩,
   ⟨50,[(883,false),(60817,false),(62184,false)]⟩,
   ⟨51,[(884,false),(60817,false),(62184,false)]⟩,
   ⟨54,[(887,false),(60817,false),(62184,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4190 through 4190.
def bundle4 : Bundle :=
  ⟨(![0,2,4,7,10],true,3), ⟨60824,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62083,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨50,[(883,false),(60824,false),(62187,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4191 through 4191.
def bundle5 : Bundle :=
  ⟨(![0,2,4,9,11],true,1), ⟨60832,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62219,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60827,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨60,[(893,false),(60832,false),(60827,true)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4192 through 4192.
def bundle6 : Bundle :=
  ⟨(![0,2,8,10,11],true,1), ⟨60898,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62111,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62235,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60892,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨60,[(893,false),(60898,false),(62111,false),(60892,true)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4193 through 4193.
def bundle7 : Bundle :=
  ⟨(![0,4,7,8,10],true,3), ⟨61078,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62157,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62289,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨50,[(883,false),(61078,false),(62257,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4194 through 4194.
def bundle8 : Bundle :=
  ⟨(![0,4,8,10,11],true,1), ⟨61094,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61088,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨60,[(893,false),(61094,false),(62162,false),(61088,true)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4195 through 4195.
def bundle9 : Bundle :=
  ⟨(![0,6,8,10,11],true,1), ⟨61178,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨60728,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60998,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61120,![0,2,3,4,5,1]⟩],
   ![⟨0,id⟩,⟨60727,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60997,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61119,![0,2,3,4,5,1]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61172,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨60,[(893,false),(61178,false),(60728,false),(60998,true),(61120,true),(61172,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4196 through 4196.
def bundle10 : Bundle :=
  ⟨(![0,8,9,10,11],false,1), ⟨61189,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨60891,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61087,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨60892,![0,2,3,4,5,1]⟩,⟨62282,![0,2,3,4,5,1]⟩,⟨61088,![0,2,3,4,5,1]⟩,⟨62308,![0,2,3,4,5,1]⟩],
   ![⟨61171,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨60,[(893,false),(61189,false),(60891,true),(61087,true),(61171,true)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4197 through 4200.
def bundle11 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61192,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨50,[(883,false),(61192,false)]⟩,
   ⟨54,[(887,false),(61192,false)]⟩,
   ⟨58,[(891,false),(61192,false)]⟩,
   ⟨60,[(893,false),(61192,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4201 through 4201.
def bundle12 : Bundle :=
  ⟨(![1,2,4,5,6],false,3), ⟨61243,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨51,[(884,false),(61243,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4202 through 4231.
def bundle13 : Bundle :=
  ⟨(![1,2,9,10,11],true,0), ⟨61354,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨2,[(835,false),(61354,false)]⟩,
   ⟨4,[(837,false),(61354,false)]⟩,
   ⟨6,[(839,false),(61354,false)]⟩,
   ⟨8,[(841,false),(61354,false)]⟩,
   ⟨10,[(843,false),(61354,false)]⟩,
   ⟨12,[(845,false),(61354,false)]⟩,
   ⟨14,[(847,false),(61354,false)]⟩,
   ⟨16,[(849,false),(61354,false)]⟩,
   ⟨18,[(851,false),(61354,false)]⟩,
   ⟨20,[(853,false),(61354,false)]⟩,
   ⟨22,[(855,false),(61354,false)]⟩,
   ⟨24,[(857,false),(61354,false)]⟩,
   ⟨26,[(859,false),(61354,false)]⟩,
   ⟨28,[(861,false),(61354,false)]⟩,
   ⟨30,[(863,false),(61354,false)]⟩,
   ⟨32,[(865,false),(61354,false)]⟩,
   ⟨34,[(867,false),(61354,false)]⟩,
   ⟨36,[(869,false),(61354,false)]⟩,
   ⟨38,[(871,false),(61354,false)]⟩,
   ⟨40,[(873,false),(61354,false)]⟩,
   ⟨42,[(875,false),(61354,false)]⟩,
   ⟨44,[(877,false),(61354,false)]⟩,
   ⟨46,[(879,false),(61354,false)]⟩,
   ⟨48,[(881,false),(61354,false)]⟩,
   ⟨50,[(883,false),(61354,false)]⟩,
   ⟨52,[(885,false),(61354,false)]⟩,
   ⟨56,[(889,false),(61354,false)]⟩,
   ⟨58,[(891,false),(61354,false)]⟩,
   ⟨60,[(893,false),(61354,false)]⟩,
   ⟨62,[(895,false),(61354,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4232 through 4246.
def bundle14 : Bundle :=
  ⟨(![2,3,7,10,11],true,0), ⟨61670,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨8,[(841,false),(61670,false)]⟩,
   ⟨10,[(843,false),(61670,false)]⟩,
   ⟨12,[(845,false),(61670,false)]⟩,
   ⟨18,[(851,false),(61670,false)]⟩,
   ⟨24,[(857,false),(61670,false)]⟩,
   ⟨26,[(859,false),(61670,false)]⟩,
   ⟨28,[(861,false),(61670,false)]⟩,
   ⟨30,[(863,false),(61670,false)]⟩,
   ⟨34,[(867,false),(61670,false)]⟩,
   ⟨40,[(873,false),(61670,false)]⟩,
   ⟨44,[(877,false),(61670,false)]⟩,
   ⟨54,[(887,false),(61670,false)]⟩,
   ⟨56,[(889,false),(61670,false)]⟩,
   ⟨58,[(891,false),(61670,false)]⟩,
   ⟨60,[(893,false),(61670,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4247 through 4247.
def bundle15 : Bundle :=
  ⟨(![2,4,7,8,10],true,3), ⟨61724,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62347,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨54,[(887,false),(61724,false),(62447,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1723

-- cert31 section WallGroups1723
-- Generated by generate.py from 1723 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1723

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1723
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1723 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1723.free] at h
  exact active s h

theorem rows_length : rows.length = 129 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1723

-- cert31 section MinorProducts1723
-- Generated by generate.py from 1723 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 720 product atoms used by the optional
point-1723 core. A second packed table selects 722 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1723
open Maths.Counterexample
open MinorDictionary1723 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 162535 then
    if x < 96033 then
      if x < 84830 then
        if x < 69729 then
          0xf26fee2e1105f0000ee2e1105ef2e8ecc810ee90000ecc810ee8f2e8ecc710ee70000000010975f2a1f2eb10972f270edb11078d0000edb21078a0000ed9710789f273ed9810786f273ed91105740000ed921057300000000103a4f281f2ed103a30000f2ea10338f281000010337f2e8f282103350000ec5610105f2e9ec55101020000ed59100f8f26fed5a100f7f281ec990f9410000ec9a0f93ef280ec990f93d0000ec9a0f93a0000ec580f538f281ec570f537f270ec650f4e10000ec660f4def27000000f4c10000f2800f4be
        else
          0x1498df2a1f3ef1498a0000eed011cb0f270eecf11caff273ee9611cac0000ee9511cab0000ed3811b05f2e9ed3711b02f281ee4611b010000ed3811afcf2e8ed3711afbf281ee2e119190000ee2d11916f2e8ed20119150000ed1f119120000ee7c11849f273ee7b11846f272ee761175d0000ee751175af2a1ed911117af2e9ecde111780000ecdd11177f2e8f2c4111350000edea11120f281ede91111f0000ecda1111cf2e8ecd91111bf281ede8110f50000ede7110f2f2e8ecd8110f10000ecd7110eef26fee2d11061
      else
        if x < 91189 then
          0x12000016432001cf273163a4019c0000163a300330000163a001b3f2721639f000f00001637c018ff2721637b00030000163700183f2721636f025af26f162f100da0000162ee007cf270162d001fc0000162cf006af270162bc01ea0000162bb0062f26f162a801e20000162a7f281f1d615e1bf2e8f05b15e190000f05c15e16f2a1f41a157480000000015747f26ff1d6152810000f1d51527ef2e8efed1517d0000efee1517af2e8efe114fe90000efe214fe6f2e8efdb14ee90000efdc14ee6f2e8efc314b610000efc414b5e
        else
          0x4af2821771e00f5f2811743802750000174370263f2811742500e3000017422025df2811742100ddf28117420025d00001741f00dd00001741e0245f2811740900c500001740600e0f280173f402600000173f3025af280173f100da0000173ee00c2f280173e802420000173e701a3f281173a500230000173a2019df281173a1001d00001739e0185f28117389000500001738602a2f27b172ed01220000172ea00c4f27f17298024400001729700c30000172780243f27d1727701f2f274164d500720000164d20192f27416435
    else
      if x < 126612 then
        if x < 110124 then
          0x20a00001ae2b0072f2a11ae1401f200001ae1302d3f29f1ad49015300001ad4602a9f29f1ad21012900001ad1e02b9f2971ad1d013900001ad1a02a3f29f1ad190123f29f1ad1802a300001ad17012300001ad160219f29d1a711009900001a70e0229f2951a70d00a900001a70a0213f29d1a709009300001a70600690000185a001e9f28f1859f007900001859c01f9f2891859b006300001859801e3f28f1859702900000177e50110f282177e2005300001779401d3f2851779301cd000017791004df2851778e01ca000017721
        else
          0x1f200001ee930263f2c31eda500e300001eda201a3f2c31ed25002300001ed22019df2c31ed21001d00001ed1e0185f2a61d76b0183f27b1d769000300001d766022ef2ad1bc4500ae00001bc4202bcf2ac1bc41013c00001bc3e020af2ad1bbfd008a00001bbfa02cef2a81b765014e00001b76202f0f2a61b761017000001b75e02f5f2a41b75d017500001b75a013af2a61b71c02ba00001b71b0122f2a61b70c02a200001b70b0240f2a11ae6500c000001ae6202f5f2a01ae61017500001ae5e020af2a11ae2d008af2a11ae2c
      else
        if x < 159417 then
          0xf3000026eb602eaf2e526cdd016a000026cda0142f2af2386802c2000023867012900002386402a9f2e023863013900002386002b9f2d92385f0124f2af2382c02a400002382b012300002382802a3f291238270082f2af236a802020000236a700690000236a401e9f2e0236a300790000236a001f9f2d92369f0064f2af2366c01e400002366b006300002366801e3f29123667011f000020ee4029ff2d320ee30170000020ee002f0f2cf20edf0175000020edc02f5f2ca20edb025d000020a2100ddf2d220a1e0072f2c41ee94
        else
          0x1070000276bc0287f2eb276bb01360000276b802b6f2ea276b7026e00002766500eef2ea27662002f0000275d401aff2eb275d301e00000274e50060f2e9274e2005a0000274e001daf2e9274df01860000274a90006f2e9274a6005ff2e8274a401df0000274a301cdf2e827499004d00002749601bbf2e82748d003b00002748a018bf2e82746d000b00002746a02f0f2e727465017000002746202f5f2e427461017500002745e02b9ed37271a90139ed37271a80139ed38271a6016af2e626f5c02ea000026f5b0273f29e26eb9
  else
    if x < 187463 then
      if x < 176398 then
        if x < 171495 then
          0xc4f30329d9c0244000029d9b00f2000029d980272f27b29d9700cf000029d8c024ff30229d8b00c3000029d7c0243f30229d7b00da000029d78025af27b29d7700c2000029d680242f27b29d670072000029cbc01f2f2f429cbb01f5f30129a550075000029a520205f2fb29a510085000029a4e01f2f2f9286550072000028652006300002851001e3f2f52850f00e8000027c000268f2ed27bff0250000027bf100d0f2ed27bee0244000027be900c4f2ed27be6001ef2e927af8019e000027af70006f2e927ae80186000027ae7
        else
          0x18400002b0ed0004f2e82b0ea0182f2812b0e9000200002b0e600c000002b0e40240f30b2b0e3011ff30a2b0e0029f00002b0df01daf3092af41005a00002af3e01c8f3092af2d004800002af2a01c2f3092af29004200002af2601df00002aee5005ff3082aee20020f2802ae7401a000002ae7302a400002ae290124f3072ae2602a3f3062ae11012300002ae0e01f2f2f92acd5007200002acd202b0f30329e2d0130000029e2a0123000029dfc02a3f30229dfb013a000029df802baf27b29df70122000029de802a2f27b29de7
      else
        if x < 178485 then
          0xa2f30e2b93202b0f30d2b9310130f30d2b930013000002b92e0042f30e2b89200d0f30d2b890025000002b88f00eef2ea2b654026e00002b65301df00002b625005ff30d2b6220088f30a2b1da00aaf3082b1d8022a00002b1d70076f30a2b1c20098f3082b1c0021800002b1bf0070f30a2b1ba0092f3082b1b8021200002b1b7020200002b1950082f2e82b1920200f2812b191008000002b18e01a200002b1550022f30a2b15201d0f2812b151005000002b14e01a200002b1150022f2e82b11201a0f2812b111002000002b10e
        else
          0x1f2f3182d15d007200002d15a006f00002d02c01eff3162d02b01c5f3152cd65004500002cd6201d5f30f2cd61005500002cd5e00e200002be7c0262f2ed2be7b00c0ed9b2bd62017000002bd6002f0f30d2bd5f022ef30a2bc0d00ae00002bc0a022a00002bc0900aaf2852bc060101f30e2bac8028100002bac700eff30e2bab4026f00002bab3025a00002ba7100daf2842ba6e01daf3092b9c1005af3092b9c001da00002b9bf005a00002b9be01c8f3092b9ad004800002b9aa0042f3092b9a801c200002b9a7022200002b935
    else
      if x < 204897 then
        if x < 197123 then
          0x720000301dc01f2f318301db009f00002fd1c021ff3202fd1b0041f30d2fc6c01c100002fc6b00f5edc72f1ac02d200002f1a90152f2962f1a600e2f2fe2f114026200002f11300e000002f1100260f2962f10f00c4f2fe2f0ec024400002f0eb00c200002f0e80242f2962f0e70096edc72ef2a0152f2952ef2802d200002ef2701a400002ed2d0024f3122ed2a01a200002ed290022f2fd2ed2601a0f2952ed25002000002ed220213f3192dcd1009300002dcce0064f2f72dc8801e400002dc87003500002dc4801b5f30a2dc47
        else
          0xe800003205e01c2f328310d100420000310ce0159eddb30d5802d9eddc30d570169edc730d5402e9edc830d5302c2000030a950142f30630a920140f29f30a9000f5eddb3082c02d20000308290152f29e3082600c4f3053076c024400003076b00c20000307680242f29e307670096eddb305aa0152f29d305a802d20000305a701a40000303ad0024f319303aa01a20000303a90022f304303a601a0f29d303a500200000303a2015f00003035c02dff3223035b008a000030208020af31830207006f00003020401eff32230203
      else
        if x < 229834 then
          0x2ea0000381c9016af2b8381c6013a00003818802baf2b838187024ff302380fd00cf0000380fa008a00003806c020af33f3806b006f000037dbc01eff30137dbb012ff34435ae802af000035ae7013a000035ae402baf34135ae3020af34434efd008a000034efa01e3f2f534d890063000034d8600d6000032c740256f33532c73029ff33332765011f00003276202cef33232761014e00003275e02f5f32c3275d017500003275a0269f333326fd00e9f333326fc02690000326fb00d1f333326dc02510000326db0268f33032061
        else
          0x148f3583b5d402dff3573b5d1015f00003b5ce02ea00003b5cd016af3543b5ca013cf3583b5b802d3f3573b5b5015300003b5b202ea00003b5b1016af2c53b5ae02a3f306393090123000039306008a0000391fc020af344391fb014eee5a389e402ceee59389e3014eee59389e201750000389e002f5f347389df02b0ee5a389bd0130ee5a389bc02b0ee59389bb0090f34138884021000003888300850000388800205f3473887f007ef3413886c01fe00003886b007af2ba3886801fa00003886702bcf349381cd013c0000381ca

private def productPage1 (x : Nat) : Nat :=
  if x < 359902 then
    if x < 278991 then
      0x2f5f36543ee50175000043ee2020af36243b0d008a000043b0a01d900004359d0059f35c4359a02c2ee46431150142ee45431120140ed384311000baf36440d5c023a000040d5b01aaf36440c55002a000040c520269f35540c5100e9000040c4e0268000040c4d00e8f34240c4a019df35540b25001d000040b22019c000040b21001cf34240b1e02c200003d8950142f3363d8920140f2d23d890029ff35e3cee5011f00003cee202f5f35a3cee1017500003cede010100003c6480281f35c3c64701d900003c5a10059f35c3c59e
    else
      if x < 325214 then
        0x14e00004eee402cef3ae4eee3017000004eee002f0f3ac4eedf00c000004e6640240f3aa4e663021000004e6350090f3aa4e6320240f3a94e56500c000004e56202a9f3a54ca21012900004ca1e0219f3a34c411009900004c40e009c000049920021cf3974991f01e9f395497a1006900004979e00c8f3804716c024800004716b01a0f380470f500200000470f20135f37745c9402b5000045c930140000045c9002c0f37545c8f024a000045c2100caf37945c1e01f8f36e449dd00780000449da012f0000441d002aff366441cf
      else
        0x50f3d557be401d0000057be3029ff3d456ce5011f000056ce202f0f3d256ce10170000056cde011f000055ae4029ff3d155ae30170000055ae002f0f3cd55adf00c20000555e80242f3cc555e7001a000055570019af3cc5556f00020000555680182f3cc5556700e00000536f40260f3c2536f3014e0000519e402cef3bd519e301700000519e002f0f3b9519df00c000004f9e40240f3b24f9e3014e00004f9e002cef3b14f9df01ae00004f845002ef3b14f84202cef3b04f665014e00004f66202f0f3af4f661017000004f65e
  else
    if x < 464222 then
      if x < 427965 then
        0xa8f424687ba023a00006639d00baf4136639a0088f41a6639801e0000063cc50060f40e63cc201f8f3fb6205d007800006205a02b50000611950135f4046119200d6f40561134025600006113302f0f3e35c865017000005c862017000005bb6402f0f3e25bb63017000005b66402f0f3e15b6630219f3a35b281009900005b27e02c2000059bed0142f3b659bea02b9f3db59be90139000059be60202000059a2d0082f3b659a2a01f9f3db59a290079000059a260240f3da57de500c0000057de202f0f3d557de10170000057dde
      else
        0x29ff43b6fc65011f00006fc6202cef43a6fc61014e00006fc5e00e9f43b6fc00026900006fbff029ff4356e865011f00006e86202cef4346e861014e00006e85e01aff4336e0d5002f00006e0d200fbf1686bcb20158f3a46bcb002d800006bcaf0110f3a46bc3c0278f3a46bc2d00f800006bc2a0272f3a46bc2900f2f3a46bc2800f200006bc26026200006bc1500e2f4076bc120260f3a46bc1100e000006bc0e024400006bbed00c4f4076bbea0242f3a46bbe900c200006bbe601f8f4206b665007800006b66202280000687bd
    else
      if x < 500766 then
        0x11f000079264029ff4577926301c8000078cad0048f44b78caa01480000786d802c8f454786d7016af453786d402ea0000786d301750000786d002f5f357786cf013c0000786c002bcf454786bf016af3c9786bc02ea0000786bb01690000786b802e9f357786b7004800007675401c8f44f76753004200007675001c2f44f7674f002a00007674001aaf44f7673f00120000767300192f44f7672f014e000074e6402cef44974e63014e000073ce402cef44873ce30240f4437156500c000007156202cef44171561014e00007155e
      else
        0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff02d9f1677e3d10159f1687e3ce02b500007dea50135f42a7dea201df00007d825005ff4557d82200c000007bfe40240f45b7bfe300c000007b1e40240f4597b1e3011f00007a464029ff4587a463026f00007a42500eff4587a42202cef43a7a421014e00007a41e

private def productPage (x : Nat) : Nat :=
  if x < 247198 then
    productPage0 x
  else
    productPage1 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x19531a4690ca80d185c653a68c1e329733470194a19a340ca44cd1986516667423285333611941199ae8c9fcccd5464f8666a23276332df19399996b8c9c0ccb4c64da6659632643312419309988f8c978cc46c64aa6597a325232cb919279965b0c924c717c648c638ac323a316a7191b98b4f8c8d0c5a70646262d24322b3105c19141882d0c888c2bb0643e615d43219309a9190b184d28c84cc26846414606203207303061900981748c7f8c0b9463f05d78631f52ebbb18f6175db8c7a4baebc63ba5bf5231da2dfa518ea16f518c744b7a6c63965bc8631c82de3b
        else
          0x19cb2164b0ce410abb4671a855d2338a42ae019c3a156f0ce050a9d066fc854e4337542a5019b9215270cda50a35066cc8519433604287119aea14368cd5d0a0d466a8850623348427f919a2a13fa8ccb50694c665483496332741a431990a02ec0cc790175466307ef0633153f77b19879fa3c0cc30fd1bc660c7df7833033efb3197e9f65e0cbe8fb2cc65e87c44832f13e21b19759ee538cba0f727865b86ac2232d93560d196b1ab020cb4cd5808659a6a22032ca3510619621a8828cb04d43d4657c6a1e232b834b4b195a9a5a18cac8d2cfc655e6966e32a9348dc
      else
        if x < 3 then
          0x1a4c27a8e0d2553d448691e921c0348c490de1a44a486a0d21924348690092190347d490c61a3ba33d78d1d119e9c68dc8cd78346b466ba1a32a33598d18919aac68b88cac634594655b1a26a2e548d1291729468888b8e0344145c661a1c22e320d0d51718468648b8c0342f45c5d1a1622e2d0d0991707068468b824341d45bdd1a0d22dec8d05116f5068228b79433ff45bb919fe22dda8cfb516bc067d48b5cc33e445ae419f0a2d6d0cf6d16a7067b08b52433c0458c819dea2c5f0cedd15f2467688af8a33ae4576819d5a2bb30ce890ba00673e85cec339942ca0
        else
          0x1ad1ae4730d65171dc06b22b8ecc358b5c7641ac42e3ad0d5f16190c6af2b0c783576586321ab829a680d5b54d3186ad4a69883567534ba1aaf299fc0d56d4cfb86aa4a4c60354f526261aa6293120d525498686a8ca4c3035435260e1a9ea92aa8d4e9495446a68a4a4a3531525241a97292908d48942cc06a3ea164c351c50b241a8ca858d0d44142a246a1aa150a350a50a811a822851e0d405428e469a2a0fb834ce507d21a64283b20d31541d686984a0eb034bf5074e1a5b283a60d2cd41d206960a0e8a34ad507421a53a7a9a0d2913d4a869429ea50349e4f51e
    else
      if x < 6 then
        if x < 5 then
          0x1b49baed40da41d76786d14eba90368775d3e1b2ebae980d969d74986caeeba48365475d1a1b25baa7e0d921d53e86c8aea9e4363f74e151b1e3a7088d8d9d30b06c66e9844362d746981b153a3470d891aa4e46c42d526a361e6a92c1b0db54950d861aa4806c2ad523c360f6a8851b06354408d825aa1e06c0cd50ec36006a3f91afeb51fa8d7e9a8fb06beed47d435f46a3e01af8b51ef0d7ada8d146bd0d468235e56a3381af13519b0d7718b2b06bb2c595435d662ca01ae9b164f0d7418b2506b9ac592435c761e631ae230f2d0d6bd72ef06b58b977235a65c8f0
        else
          0x1bc03ec640ddf5f63186eeefb14837747d8a21bb73ec3a0ddadf61c86ed0fb0d037657d8661bafbec1c0dd71f60d86eacfac6837537d6321ba6be7800dd29f3bd86e8ef9de837447ceea1b9f3c9800dcede4bd86e6af1e60373278f2e1b963ba000dca5dcff86e46ee7a63720773cb1b8bbb9dd8dc51dcecc6dfeee1d236fc770e51b7b3b85c8dbcddc2d46ddaec86836ea764321b73bb2140db91d90986dbcec65e36db763271b6abb0be0db49d85e86d80ebd5e36bd75ea71b5bbaf500dad1d7a786d5cebbf636ab75df31b52baef68da89d77a46d38ebb98369975dc2
      else
        if x < 7 then
          0x1c2c40a948e15605494709f0297e384c814b71c24c0a5a0e11a052a87081027fe383d813f71c1d409fa0e0de04fa870630267e382e813371c15c099a0e0a204ca870450258e381f812bf1c0e4095e0e06604ac87027025583810812aa1c06c09500e02a04a74700301b8837fe80dba1bfc406c40dfd6035f86fdf01af837ec80d721bf3406578df8e0329c6fa3016ba37ce80b591be2c053d8df0a029cc6f790146837b980a2a1bd9c03400dec2019d86f54fb51037a77da7e1bd0becfa0de79f67c86f36fb3d037987d9e61bc7becdc0de31f66d86f0cfb1aa37837d8d1
        else
          0x1ca2c38420e50a1c20872790d0603939868261c9b434120e4ce1a0687243076e8391e83b721c8c41c140e4560e08072250703c390c834281c84c1a0f0e41a0d06c72070682638fd830591c7d4182a8e3d20c07071e30603238df82f531c6e417a58e3420b510719b05a8238ca82d3d1c63c169d0e3060b420717d059fc38b882cf91c5ac167a8e2b20ae7c71530572e38a682b941c51c15c90e2820ae287135053703897829b11c4a414d68e23a08bf47117045f238858226f1c41411338e1ce0564070e102b12386d815851c33c0aa40e1920550470c302a7a385b81530
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1d044887c8e816443d473ff2160e39fc90aff1cfcc857d8e7da42bcc73e7215e039f090ae61cf54850a0e79e4284873c320c3039de906161cedc83060e7624182873a520b2839cf905921ce4c7baa0e71a3dd4873811ea8a39bd8f5411cdbc6a830e6d2353ec73631a9e639ab8d33d1cd44699c8e69634cc073451a65c399c8d2c51cccc69608e65a34ae073271a56c398d8cd801cc5466bc8e61e335d4730318f0e397e8c77f1cbdc63bd8e5e231dcc72eb18ee039728c7661cb644b3a0e5a6259a872c712b323960895951cad44a6c0e55e25358729d0e830394b8740e
        else
          0x1d71d424c0eb82a125875b5505f03ad7a82ee1d68d40a20eb3aa050875914f2683ac5a79321d5fd085c8eaf2842d47573421583ab6a10aa1d584f67c0eab67b3b8754f3d1383aa49e8921d4f4c2ae0ea6e61568750d2ec603a83976261d404bb120e9f65d86874f52ec303a779760e1d374ba7c8e9ae5d3d474d12e9e23a62974941d2fcba488e9665849074ad2c2343a50932741d26c99350e9064a020747d2500c3a3b927fc1d1c493fd0e8ca47efc745f23f6e3a2c91fb21d1348c430e88e461ec7441230e63a1a916451d0bc8b208e852458e0742322c6c3a0b91100
      else
        if x < 11 then
          0x1de0e10b30eefb0858c7777842b63bb5b89bf1dd95c4db8eebee26c8774d6d9603ba3b6ca61dd05b6520ee76db26877176a5b03b88b52d61dc15a8718edfed436c76e1642fc3b6db21741db5590b50ed9ec859c76c9642be3b5eb212a1dadd90900ed62c845876ab642263b52b210b1da4d5c8e0ed1aae448768156be83b3dab5f21d9a54ed60ecc6a76a8765d53b503b2ba9da01d9454ecf0ec7ea74e4763953a6a3b19a9d311d89d4cc68ec42a6624761b533003b0aa997e1d8254ca28ec06a650475fd532723afba99351d7ad42b40ebcaa157875df50ab63aeca8553
        else
          0x1ed5766500f69fb32787b37d66583d98eb32a1ec97594f8f63faca5c7ad1d60603d65eb0261e6f72f320f36f9796879abc98683cd2e4c2a1e666e5b00f32772d787987b8dc83cc0dc6da1e58eaa228f2bb551047951aa5c03ca5d52d61e4ce8ade8f25b456e47927a2b603c90d15ae1e4568a318f21f4516c78f79bb303c78cdd8e1e30662b80f177315b87813979603c06cbca61e00658940eff72c47877ef941ae3bf4ca0cf1df76499f8efaf24cdc77d1926643be2c28151defe14088ef670940077ad849ec3bd3c24f41de8612750ef370939c7795849be3bc4c2170
    else
      if x < 14 then
        if x < 13 then
          0x1f4308bc20fa0c45de87cfa1a78e3e7a0d3bf1f3b869de0f9d034ec87cdc19d0e3e6b0ce7f1f340673e0f994339c87cbe0f3603e5c079a61f2c83cd20f9581e6687ca00e75a3e4d073a91f23823580f91011a987c8208d483e3e0469a1f1c008560f8d4042a87c64021403e2f0109e1f13000dc0f88c006d87c3a000a03e1a0004e1f088001c0f838000d87c09f49b83e01fa4da1ef97a6d60f7bfd36a87bd9e9b403de9f4d9e1ef1f76d60f783bb6a87bbbddb403ddaeed9e1eea774678f747ba31c7b8bdc6603dc2ee3261edff71920f6f3b8c687b61d99583dadeccaa
        else
          0x1ffea7a920ffe93d4687fe89e8003ff14f3fd1ff425c980ff952e4987fc4972483fdf4b91a1feca51400ff59289d87f7686c303fb8436111fdaa1b068febd0d2d87f52869103fa64347e1fcea1a3d8fe690d1e87f2e868e43f914343f1fc721a1b8fe2d0d0d07f10868543f82433c71fbfa19df8fdf10cef07ef2867643f73423301fb8211930fda8e5cdc7ece72e5e3f3d32ad71f9d195678fcdccab287e2656c9e3f102b6471f5e1308c0fae4984387d664697e3eb0234b71f55119ce8fa9c8ce647d422b2603e9e159261f4c099160fa544c8a87d1e246583e8c1232a
      else
        if x < 15 then
          0x20753cdf79039de6f9c81c2f10de40de78867206c39fd610355cfea8819ee2b5840cc715aa2063376961030dbb4a8817add8de40ba6ec66205bb7632102d1bb168815cd6e5840ab6b72a204cb530390259a97fc810ed29104084694862040b4a3e901f9a51e480f6d28e040786946e203934a20101bda50f880d8d286a406969431203334a141018da509880bac6bf8405a635fa202a31af8101458d7b88096c6b804048635be202131ac8100fd8d6388048bd65840215eb2a200dadb56100616daa88024a8060400f5402620062a012100255006880069ea6040004f526
        else
          0x81e6f56e840f07ab6a

private def refPage (x : Nat) : Nat :=
  refPage0 x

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

def db : Database := MinorProducts.database 62558 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 722).map item

theorem count : rows.length = 722 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 4,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4248,[(62654,false)]) ∧
    item 3 = (4252,[(62689,false),(60517,true)]) ∧
    item 14 = (4273,[(66357,true),(62082,false),(62184,false)]) ∧
    item 17 = (4277,[(66467,false),(62081,true)]) ∧
    item 320 = (4789,[(176362,false),(4,true)]) ∧
    item 721 = (5542,[(517073,false),(729,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62558 by omega),
    MinorLinks.extend,MinorDictionary1723.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62558 := by
    by_contra! h
    rw [MinorDictionary1723.outside _ (Or.inr (show 62556 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1723

-- cert31 section ProductTrace1723
-- Generated by generate.py from 1723 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1723

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4248. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1723
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1723 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 5 then
    if x < 2 then
      if x < 1 then
        0x13c3010c002ff0bf82fd0bf02fb013804d01302fa012c04a0be404901202f8011c0460bdc04501102f6010c0420bd404101002f400fc03e0bcc2f20bc403d00f003b00e82f000e40380bbc03700d80350bb803400cc03200c42ed00c002f0bb002e00b42eb00b002b00a82ea00a42e900a002700980250ba0024008c02200842e70b98020007c01e0b942e4007401c006c2e300680190b882e10b80018005c01600542df00500130b7801200442dd004000f00382dc0b6c00d00302da002c00a0b6400900202d80b5c00700182d60b542d400140040b4c00300082d20004000
      else
        0x26809902603360cd409702580950250334024c09202440900ccc08f0238332023408c022c08a0cc40890220330021c0860cbc085021032e020c0820cb4081020032c0cac32a01fc07e0ca407d01f03280c9c07b01e807901e00770c9807601d432501d00730c9007201c43230c883210c8031f01c006f0c7831d0c7031b01b806d0c6806c01ac31901a80690c603170c583150c503130c48068019c31101980650c40064018c30f0c38062018430d018005f0c3005e017405c016c30b01680590c2830901600570c2030701580550c18054014c30501480510c103030c08050
    else
      if x < 3 then
        0x39436b03900e30da80e2038436903800df0da00de03740dc036c0da036436703600d703580d50d980d4034c0d203440d0033c36503380cd03300cb0d900ca03240c8031c0c6031436303100c30d883610d8035f0d7835d03080c10d700c002fc35b0d683590d600be02f435702f00bb0d583550d500ba02e40b80d4c0b702d80b502d03520d440b302c83500d3c0b102c00af02b80ad02b034e02ac0aa0d340a902a00a70d3034b0d280a602940a4028c3490d200a202840a00d1c09f02783460d143440d0c3420d043400cfc33e0cf433c0cec33a0ce4338027409c0cdc09b
      else
        if x < 4 then
          0x4bc12e0e8412d04b03a004ac12a0e7c12904a039e049c12604941240e7439c048c1220e6c121048011f047839a047411c0e6411b04681190460398045c1160e5c1150450396044c11204441100e5410f0438394043410c0e4c10b042839204241080e44390041c1060e3c38e0e3438c0e2c38a04141040e241030408388040410003fc0fe0e1c0fd03f038603ec0fa0e143840e0c3820e040f903e038003dc0f60dfc0f503d037e03cc0f20df40f103c037c03bc0ee0dec0ed03b037a0de43780ddc3760dd43740dcc3720dc43700dbc36e03ac0ea03a40e80db436c039c0e6
        else
          0x5fc17e0f4417d05f017b05e83d00f3c3ce0f343cc05e41780f2c17705d81750f2817405cc17205c43c905c016f0f2016e05b43c70f183c50f103c305b016b0f083c10f0016a05a4168059c3bf05981650ef8164058c3bd0ef01620584160057c15e0eec15d057015b0ee815a05643b905601570ee03b70ed83b5055815505503b4054c15205443b3054014f05383b2053414c052c14a0ec4149052014705183b00514144050c1420ebc141050013f04f83ae04f413c04ec13a0eb43ac04e41380eac13704d83aa04d41340ea413304c83a80e9c3a60e943a404c41300e8c3a2
  else
    if x < 8 then
      if x < 6 then
        0x7603f8075c1d607541d40fdc1d307483f607441d00fd41cf07383f40fcc3f20fc43f00fbc1cd07301cb07281c907203ee0fb41c707181c50fb01c4070c3eb07081c10fa81c006fc3e90fa03e706f81bd06f01bb0f981ba06e41b80f941b706d81b50f901b406cc1b206c43e306c01af06b83e206b41ac06ac1aa06a41a80f841a706983e006941a4068c1a20f7c1a106803de067c19e0f7419d06703dc066c19a06643db066019706581950f68194064c19206443d9064018f06383d8063418c062c18a06241880f5c18706183d606141840f5418306083d40f4c18106003d2
      else
        if x < 7 then
          0x10bc42e10b442c10ac42a10a4428109c4261094424108c4221084420107c41e107441c0884220106c21f087841a087421c106421b08682191060218085c4170858215085021308482111058210083c20e0834415083020b0828414104c209082020708184121044410103c40e08142041034203080840c102c40a102420108001ff07f81fd10201fc07ec1fa07e41f8101c40607dc1f610141f507d0404100c1f307c81f107c01ef100840107b81ed07b040007ac1ea07a41e80ffc1e707981e507903fe078c1e207841e00ff43fc077c1de0fec1dd07703fa076c1da0fe41d9
        else
          0x914244090c242122c48a1224241090023f08f8488121c48608f423c121423b08e8484120c482120448011fc47e11f447c11ec47a11e423908e047811dc47611d447411cc47211c447011bc46e11b446c11ac46a11a4468119c4661194464118c4621184460117c45e117445c116c45a1164458115c4561154454114c4521144450113c44e113423708d844c08d4234112c23308c844a08c42301124448111c44608bc22e111422d08b0444110c44208ac22a08a42281104227089844010fc43e089422410f443c10ec43a10e443810dc223088843610d443410cc43210c4430
    else
      if x < 9 then
        0x13404cf133828009fc27e13344cc132c4ca13244c8131c4c613144c4130c27d09f04c213044c012fc4be12f44bc12ec4ba12e44b812dc4b612d44b412cc4b212c44b012bc4ae12b44ac12ac4aa12a44a809ec27a129c27909e04a609dc276129427509d04a409cc272128c27109c04a209bc26e128426d09b026b09a84a009a4268099c266127c2650990263098849e0984260127425f097825d097049c096c25a0964258126c49a095c25612642550950498125c253094849612542510940494124c492124424f093824d0930490092c24a0924248123c247091848e123448c
      else
        if x < 10 then
          0xb1c2c614242c50b102c30b085080b042c0141c5061414504140c2bf0af8502140450013fc2bd0af02bb0ae82b90ae04fe0adc2b60ad42b40acc2b213f42b10ac04fc0abc2ae13ec2ad0ab04fa0aac2aa13e44f813dc4f613d44f413cc4f20aa42a813c42a70a984f00a942a40a8c2a213bc2a10a8029f0a784ee0a7429c13b44ec0a6c29a0a6429813ac2970a584ea13a44e8139c4e613944e4138c2950a50293138829213842910a404e0137c28f0a3828d137828c0a2c28a0a244dd0a202870a1828513702840a0c4db0a0828113684d913604d713584d513504d313484d1
        else
          0x143c2d10b4050e0b3c2ce14342cd0b3050c0b2c2ca142c2c90b2050a

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 3 then
    if x < 1 then
      0x4e50135404c5012d404a501272049481214047501194045501114043501094041c81052040c8101203f500fb203e480f7203cd00ef403ad00e92039c80e52038c80e12037c80db4035d00d34033d00cb4031d00c1602f500b9402d500b3202bd00ab4029d00a52028c809f40274809b2026480972025480932023d008c30221008440201007c401e10075301cc8071201ad806830194c06050171005840151005220135404850114c041400f5003a300dcc035200cc802d600a5002630089002020071001840054c01320040c00e2003080084001100004
    else
      if x < 2 then
        0x9d50271409bc826d209ac82692099c82634097d02596095502514093c824d2092c8249209150241408f50239408d50231408b5022b208a4822720894822320884821f20874821b20864821720854820f6082d0208308110200407f101f5707c141e97079141dc8076101d62075081d22074081ce2072901c64071081c22070081bc406e101b6206d081b0406a981a64068901a020662019440641018e20630818660609017f305ed0179205dc8175205cc8171205bc816d205ac81692059c81652058c81612057c815b4055581514053501476050d013d6
      else
        0xfb483eb20f8e03df40f70c3d840f5103d040f3883cc20f1983c240ef903b950ed503ae70ea903a460e81039c40e61039440e3d438a50e19037f70ded037740dcd036f40dad036740d85835f20d74835b20d64835540d45034c50d21034440d08834020cf8833c20ce1033620cc9032e40ca9032640c85431d40c65031540c45030f20c34830b20c1d030340bfd02fa50bd542f050bad42e560b8c82df40b6d02d740b4d02d120b3c82cd20b2c82c740b1482c140af502b940ad502af60aad02a740a85829d40a5d829340a3d028960a150281409f502794
  else
    if x < 4 then
      0x14588514214488510214310508414110500413f884fc213e884f6413c904f0213b884e86139104e22138084dc4136884d82135884d42134884d02133104ca2132084c62131084c22130084be212f084ba212e084b6212d084b2212c084ae212b084aa212a084a62129084a221280849e21270849a21260849441241048c412210484411f20476611c90470211a9846821198846421188845e411690458211588454211398448611188442410f90439510cd8430310b1042661081841a61059041241039040a41019040150ff503f940fd503f320fc483ef2
    else
      if x < 5 then
        0x1860861621850861221840860e21830860a2182086044180105fc417e105f4417c105ec4179d45e25177185d84174985cc6172885c64170905c0216f105ba216d905b4216c885b0216a985a461681059e21670859661650859221631858a21620858441601057e215f0857a215e08576215d08572215c0856e215b0856a21599056421588856021578855c21568855821558855421548855021538854c215288548215188544215088540214f8853c214e88538214d88534214c88530214b8852c214a8852821498852421488852021478851c2146885182
      else
        0x1c79071a41c59071241c39070a41c11870041bf886fc21be886f821bd106f221bc086ee21b9dc6e071b7106d841b5106d041b3886cc21b2886c821b1886c421b0886be41ae906b461ab986aa41aa086a261a79069c21a68869821a58869421a48869021a31068a21a1cc68431a08867d519e14674419c1066e219b0866a219a0866621990866221980865e21970865a21960865441948865021938864c219288648219188644219088640218f1063a218e08636218d08632218c0862e218b0862a218a0862621890862221880861e21870861a2

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1111c8888dc3b9ec221eb110f288878c443ba1dcec0ee5f87669c4417c1dcbf110618882f43b3501dcbf10ee888773c3b7f81dcbf0edfd887748425d6212e50f33307998c3cbac1d9330ede8076eb441e3620f1510789883c343b5f41db7710574882b9c3b5b020749103a3876cd83cc3620671103378819a83cc2a1e5d00ed6188082c4040a1dab20ed5c8807c4403de1d8aa0f94187c9f43b3781d9b90ec9a07c9ec3e4ea1d9b00eca38766983b3521d9480ec7887a9c43d4de1d8ca0f4e187a6f43b1561d8d40f28287a60c3d2fa1e4de
        else
          0x720762ac001b01d8ab000660762ac000900003d0ec550762ac000781d8ab0000c079104578662bc2d15e1b0aba4455d1e1e8b00f1f88a940c549fa1dfee0f1f88a8bec545ea1e34c0f1998a7f4c53f9a1e3da0f1e88a774c53b9a1e3280f17d8a5b0c52d7a1e37c1498d8a4c543d0ec1e0410effe077fbc3bf001ddfb11cb088e57c472b2239570ee5508d82c46c0a1dd8011afc88d7dc46c04232331191688c8ac4644a1dd080eeda88c24c4611a1dc4c1175d88bad43b6c61dd9e0ee84888bc4445de222f40f3588889a8444822223f
      else
        if x < 3 then
          0xec650b9c4c5ce1a000c90ec650001143b1941d8cb000220000e43b1941d8cb0001c0000543b1941d8cb0000a0763245cbb62e5d5000d10007ac5ca622e52f0ec640006ec5c9e22e4ef0ec640b26ac5934a004a30ec570762c4593562c9a5000d10762c4590d62c865000d10762bc58e922c747163a08b1cfc00734000531637c8b1bdc3b1600003b163708b1b7c3b1601d8af163708b1b7c00674000230ec5800015458bc62c5dd0ec550762ac58b422c59f000ae0762ac58af22c5770009c0762ac002101d8ab0007e0762ac58aa22c54f
        else
          0x1859c8c2cdc3b1e0000f9185988c2cbc3b1e01d8d5177e58bbf140018000169177948bbc9c3b1a81d8d5177918bbc74002b81d8d5177218bb8f4001681d8d50004e076354000f01d8cb174388ba1bc004902e84b17422800a143b1942e8431741e8009e43b1941d8cb174208ba0fc004f02e813174068009243b1941d8cb173f48b9f9c003b8001d1173f18b9f743b194001c50ec6507632c00388001b90ec6507632c003701d8cb173e88b9f3c00340001950ec6507632c003281d8cb000c40b9d2c5ce8a001050ec650b9d0c5ce7a000f9
    else
      if x < 6 then
        if x < 5 then
          0x1238765203b28e005460ec9a8d732c6b98a35cc31ae5e800b286b8b235c570012f8764d03b2660025f1ae2d0d70a46b84e0025f0ec9a0004fc3b2681d9330021f00049c3b2681d9330021300037c3b2681d933001ef00031c3b2681d933001e30001fc3b2681d933001bf00019c3b2681d933001b300007c3b2681d9330018f0009e46b52635a8d0ec97000a146b48635a3d1ad1d8d68d43b25c002791ad198d68b43b25c1d92f1ad188d68bc004f0001691a7118d387469c3634e150ec9300057469c2634e0d0ec930004146168230b3f
        else
          0x20edf9076e483b6e002ca0ecf690510c8287a00278000e28767b0003121d9ec000228767b0000721d9ec000048767b07ba523dd270012f8766e07b6963db45001428766c80038a1d9b2000dc8766c8003121d9b21ed258f69140020a1d9b21ed218f68f4001f21d9b2000228766c8000121d9b20ecc88ebb4c75d9a3aed60ecaa8de22c6f10a378831bc3e8008686eff6377f5002698765483b2aa377fb1bbfa800748000a61d9540eca48dbb2c6dd8a36ec31b75e8dbaec6dd6a002ca0012f8db8e46dc6e1d9480012f8db8646dc2e1d948
      else
        if x < 7 then
          0x2746a8003443b564000a10ed59076acc001401dab30004a076acc000e0000650ed59076acc000c8000410ed59076ad4006801dab3000200000d43b5641dab30001a076acc000201dab12746593a3149d1864e8bd00165000a149c6a64e34d0ed55076ab40050a4e35000119937ae49bd6e1daa80ed549375cc9bada001ea000ba9366ec9b36a1daa22386891c33c8e192470c72386091c2fc3b480470592382b91c1448e09e1da40236a891b53c8da9246d47236a091b4fc3b48046cd92366b91b3448d99e1da400ecf990772483b8e41dc1
        else
          0x27c0093dffc004284f7e327bee8007943b5844f7d327be68007943b5841dac527be993df34009c8001c10ed61076b0c00380001b50ed61076b0c003681dac3000c8076b0c9ebe24f5ef0001a076b0c9eba24f5cf000020005449daf24ed77276b893b5bc3b5701dab92766593b3140018000121275d493ae9c3b5701dab9000300001543b5701dab7001aa0000c43b5704e9cb274e28008843b5641dab3274e093a6fc004284e953274a68006143b5641dab3274a493a51c002c04e933274968005543b5644e91b2748a8004c43b5644e8db
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x2e0001443b6381db1d00028000114ab9d255ce70ed8e0000b43b63855c532ae26800a943b62c55c232ae0e8009d43b62c559ab2acd28003143b62c1db0129e2d94f154004041daff29dfc94efdca77e253bef0025d00062ca77a253bcf0ed80076bfca77a253bcf002450007aca767253b3729d9894ecbc3b600001d329d8c94ec5c3b600001bb29d7c94ebdca75e253aef0ed8000062ca75a253acf0ed8014e5e4a72ee000230ed80000484a6956534a529a5194d2743b5f41dad9286559432940048850a212850f8003d43b5b01dac3
        else
          0x2b93595c994ae4c01db2f2b89095c47cae248000612b65495b29c3b6581db2d2b62595b11400300000c10ed960002d43b6581db2d0005a076c8cac762563af2b1da076c8cac7025637f2b1c2076c8cac6e25636f2b1ba158cacac64a563232b18e876c88ac556562a52b151958a743b6445622b2b11295888cac43a1db222b0ed958754ac3a6561cd0ed91076c7cac392561c72b0e09586fc005c0000350ed8f076c74abd0655e7d000e8076c74abcb655e55000d6076c74abca655e4d000d0076c74abb9655dc50008e0001743b6381db1d
      else
        if x < 11 then
          0xedb1076d94b45765a2b500130000444b40b25a0570edb20002fcb359659ac52cd61966af43b6bc002210eda00008543b6801db410010a076d04003e057cf92be7b8007043b6801db3b2bd6095eafcaf5885781b2bc0a95e04caf01a1db3a0ed9995d644aeb1e002600ed9995d5a4aeace0029c000ee876cc83b666001dc000e8876cc83b666001d0000dc95d38cae9ba1db32000d6876cc8ae7065737d00028876cc83b666573812b9bf800140ae6b65735500016876cc83b666573512b9a7800080ae4d6572652b93195c9743b65c1db31
        else
          0x30826984160c1db260ed730768983b3c3b7801dbbb305a8982d3cc16a86075b303aa981d4cc0e9a6074b303a2876ee800522606b93035b876ed0c08226040f00088981024c080e1dbb4301dc980edc001c21dbb4000ba97e8e4bf46e1dbac0004297e364bf1ae1dbac0edcc978d4cbc69a5e3582f11497889cbc4425e21f0edcc178764bc3ae5e1d12f0e7876e603b7265de512ef27977950bb4b65da552ed29976934bb4965da450edc916e68cb733a001550edbb076ddcb72225b90f00062076ddcb71225b88f00032168aecb456a00561
    else
      if x < 14 then
        if x < 13 then
          0x380fa800688e01b2700d7000298772c03b9566fb7937dbb800390d6ba26b5cf35ae49ad71c3b8b81dc4d34efd9a77d4004e81dc4d34d899a6c34001881dc0732c7499639c003e0001c10ee0307701c00380001910ee0307701c003201dc07000c2076ff4c9d9664ec532761993af4c9d7664eb5001651937e4c9bee0025f0edfe076fec004be64dfa326dc9936dc004be1dbfc0005a99030cc817a1dbee310d1988674009ca1dbd20edea8001003b7aa000040ede3986ac4c355e61aa930d53800b803b78a6152b30a929854803b78261053
        else
          0x3c6478774a03ba5278b433c59e8005d0001821dd28000428774a03ba52000840ee849dae8ced73a76b9b3b5ca9daea03ba1276b6b3b5b29dad8ced6ba76b700002e8773883b99a7261339306800910e47f2723f70007a8773303b97e005cb389e09c4efce27881dcbf389e49c4f1ce2782713bf001650772fc00b7e7137a0ee5f9c4de4e26ee002be0ee5f9c4424e220e711013887f8003a83b97e710d93886b9c4344e219e000c60ee589c0e6ce072a70393381c68008680037670311381878772c03b95e70311381878012e83b962701fb
      else
        if x < 15 then
          0x918778403bc22001220006d8778403bc22000da000618778403bc22000c20003d8778403bc220007a000318778403bc22000620000d8778403bc220001a0ef04a1f72d0fb8a002ca43b0da1d854002221de020005aa1aced0d66a1ddfa0eefaa188ad0c44a8622040d5ca06adc005aa1ddb40eedaa062ad0314a818a340c4ea0626d0312a001b40eedaa0592d02c8a8164340b1e8000d03ba9a7b12b3d8929ec480004421dd460ee9c9e772cf3b8a79dc33cede800b28003ba1dd2e0ee978006b0003421dd2e0ee978006800028a78c91
        else
          0x151877ae8005461de840ef3b8006e03bcee8e2d94716b8006b0000ba8e1eb470f28779d80008a1de760ef3b8000203bc968b92945c93a2e4851723e001de000fba2e10d1707a1de4a0ef19800788000061de320ef14a24eed1276a001ae000178778a0005461de240015d8778403bc22002ba001518778403bc22002a2441d0a20e7c005161de100012d8778403bc220025a001218778403bc2200242000fd8778403bc22001fa000f18778403bc22001e2000cd8778403bc220019a000c18778403bc22001820009d8778403bc220013a

private def payloadPage1 (x : Nat) : Nat :=
  if x < 19 then
    if x < 17 then
      0xefab800dc8000561df580efab800ca8005761df540efaa800ae8004b61df540efaa800968004861df540efaa800908003f61df540efaa8007e8003c61df540efaa800788003361df540efaa800668003061df540efaa800608002761df540efaa8004e8002461df540efaa800488001b61df540efaa800368001861df540efaa800308000f61df5400031877d503beaa000620000d877d503beaa0001a00001877d503beaa0000200142a6510d3287a1df26000b4a6208d3103a1df1e0ef67a4c9052647e0025400082a4bd0d25e7a1dece
    else
      if x < 18 then
        0x2f877e183bf120035e0efc0a7b32d3d98a9ecc34f65e800ba8004e61df800efbf8015c83bede9ddc94eee3a777053bb7e002ca00129877db83bee2005520efada733253998e002ea4e635a73194005161df5a000b5877d68002a61df5a0efae801148002161df5a0efae801028001e61df5a0efae800fc8001561df5a0efae800ea8001261df5a00025877d683beb29cacb4e562800b28002961df580efab801128002661df580efab8010c8001d61df580efab800fa8001a61df580efab800f48001161df580efab800e28000e61df58
      else
        0xf06ead940d6c9fa0013859bedacdf5566fa6b37cd0f05b2cd16d668aab345359a268782d83c10aafbcb57de2abef0d5f77a0023e0005fabdf255ef8e1e0840f034ab672d5b38aad9c356cde800ba83c08eab5c955ae3aad70556b7e002ca0f0208006e000342aabd1555e7878100000a2aaae15556f8781003c0820004400010aaab455559e1e0400f020800020003baa6de9536f3877ff03bffa001b80effe8000e03bffa000080efe1a8cf254678ea33c1519df8008f83bf0e9f3c94f9e3a7cf053e77e0023e0005fa7c22d3e10a1df86
  else
    if x < 21 then
      if x < 20 then
        0x63cc5b1e614003ba1e1de0002e878778000421e1de0015d8787303c39a002ba001518787303c39a002a200121878730003f61e1cc000cd8787303c39a0019a000c1878730002761e1cc0f0e68004e8002461e1cc0f0e6800488001b61e1cc0f0e6800368001861e1cc0f0e6800308000f61e1cc0f0e68001e8000c61e1cc0000d8787303c39a0001a000018787303c39a000026205db102d4001a21e1ae0026fb08cad8464a1e1960f0cbb089a5844ce0050e0f07eae432d7218a002ea0f073addb256ed8e002ca0f06fadb3256d98e0023e
      else
        0xf16bb5e585af2bed79640f16cb5e1e1af0b6d78550f16b35e14daf09a1e2d60f16cb5e141af056d78256bc11b5e0743c5acd77db6bbeab5df4daef9a1e2d66b665b5b314001da1e2ca687bdb43dd4005621e27e0015d878908005461e2420012d878908004861e242000cd878908003061e2420009d878908001b61e24200061878908000f61e2420000d878908000061e2420f11cb31ced98e6acc730001108788b0003ba1e21e0f10f800740003421e21e0f10f8006800010a1e2180f0f2800280000821e1e40f0f2800100000221e1e4
    else
      if x < 22 then
        0xf205bb3aa5d9d4e001f00f205bb3a85d9d3e001e40f205bb3a05d9cfe001b40f205bb3985d9cbe001840004a879028000e21e40a000208790280006a1e40a000088790280000a1e40a00016878fe83c7b6e9cc974e63800b803c77ee79c973ce38008f83c6fae2acb71562b8ab0dc557a002e00f1a6b7e32dbf18adf8c36fc5e800ba9bf002df7ff00145878d300030a1e3320f194b7432dba18add0c36e85e800b2800242dc1ab6e0d2878c68001421e2fa0f17d8002503c5f6000700f17d8000d03c5f60001000002878be83c5f600004
      else
        0x1f8f46fc79d00158879358004dafbd4b7dea287933800182fb04b7d8228793183c946f7fc97bfe3800b803c91ef63c97b1e3800a703c8eef48c97a463800ba9e9096f48457a421bd20f4005161e4760f22bbc9325e498e002ca0f2288007400035a1e4500f2288006b03c8a2001a00f228bc656de32aa0002c0005a879118001221e4460f223800211e1b62f0daf786d4bc369de1b42f0d9f0f2203c3605e1afef0d79786bbbc35c5e1ade1e440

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

def leftover : Clauses := (List.range 574).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 722 then (item (selector i)).2
  else remaining ((selector i - 722) % 574)

def suffix : Clauses := (List.range 1296).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 574 ∧ suffix.length = 1296 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 722) % 574,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 574)),rfl⟩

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
    [[(62654,false)],
     [(62657,false)],
     [(62063,false),(62654,true),(62657,true),(62082,true)],
     [(62686,false)],
     [(62689,false),(60517,true)],
     [(60522,false),(60501,true),(62686,true),(62689,true)],
     [(62775,false),(60503,true)],
     [(62776,false)],
     [(60517,false),(62775,true),(62776,true),(60536,true)],
     [(60580,false),(60628,true)],
     [(60627,false),(60579,true)],
     [(63802,false)],
     [(63805,false),(60569,true)],
     [(60632,false),(63802,true),(63805,true)],
     [(60570,false),(60636,true)],
     [(63806,false)],
     [(63809,false),(60569,true)],
     [(60638,false),(63806,true),(63809,true)],
     [(65783,false),(60762,true)],
     [(65784,false)],
     [(60501,false),(65783,true),(65784,true),(60764,true)],
     [(65794,false),(60501,true)],
     [(65797,false)],
     [(60761,false),(65794,true),(65797,true),(60769,true)],
     [(62184,false),(62218,true)],
     [(66357,true),(62082,false),(62184,false)],
     [(66359,false)],
     [(66360,false)],
     [(66357,false),(66359,true),(66360,true),(62221,true)],
     [(66467,false),(62081,true)],
     [(66468,false)],
     [(60827,false),(66467,true),(66468,true)],
     [(66931,false)],
     [(66932,false),(60817,true)],
     [(60780,false),(66931,true),(66932,true),(60859,true)],
     [(67462,false),(60824,true)],
     [(67465,false)],
     [(67466,false)],
     [(67469,false),(60849,true)],
     [(60797,false),(67462,true),(67465,true),(67466,true),(67469,true),(60886,true)],
     [(60904,false),(60569,true)],
     [(62187,false),(62257,true)],
     [(67954,false),(62187,true)],
     [(67957,false)],
     [(62259,false),(67954,true),(67957,true)],
     [(69351,false),(62184,true)],
     [(69352,false)],
     [(69353,true),(60616,false),(62184,false)],
     [(69353,false),(60925,true),(61023,true)],
     [(60926,false),(69351,true),(69352,true),(61023,true)],
     [(69726,false)],
     [(69727,true),(60974,false),(62063,false)],
     [(69729,false),(62063,true)],
     [(60628,false),(69726,true),(69729,true),(61023,true)],
     [(69727,false),(60627,true),(61023,true)],
     [(69870,false)],
     [(69873,false),(60632,true)],
     [(69874,false)],
     [(69877,false),(60904,true)],
     [(61046,false),(69870,true),(69873,true),(69874,true),(69877,true)],
     [(69915,false),(60633,true)],
     [(69916,false)],
     [(69919,false),(60905,true)],
     [(69920,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1723

-- cert31 section SumBatch1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1723 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
open Maths.Counterexample
open MinorDictionary1723 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1723 (db)
open ProductTrace1723 (selector remaining)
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
  4248 ≤ q.core ∧ q.core ≤ 5543 ∧ q.index < 574 ∧
    selector (q.core - 4248) = 722 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4248 ≤ n ∧ n ≤ 5543 ∧ selector (n - 4248) = 722 + k ∧
    ProductTrace1723.row (n - 4248) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1723.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 574))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1723.truth base B r) ProductTrace1723.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1723.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1723.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumOrder1723
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1723

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 1)) ++ (List.range' 3 2 ++ (List.range' 5 3 ++ List.range' 8 2))) ++ ((List.range' 10 1 ++ (List.range' 11 1 ++ List.range' 12 1)) ++ (List.range' 13 1 ++ (List.range' 14 1 ++ List.range' 15 1)))) ++ (((List.range' 16 2 ++ (List.range' 18 2 ++ List.range' 20 2)) ++ (List.range' 22 1 ++ (List.range' 23 1 ++ List.range' 24 1))) ++ ((List.range' 25 1 ++ (List.range' 26 1 ++ List.range' 27 1)) ++ (List.range' 28 1 ++ (List.range' 29 2 ++ List.range' 31 1)))))

def packet1 : List Nat :=
  ((((List.range' 32 1 ++ (List.range' 33 1 ++ List.range' 34 1)) ++ (List.range' 35 1 ++ (List.range' 36 1 ++ List.range' 37 1))) ++ ((List.range' 38 1 ++ (List.range' 39 1 ++ List.range' 40 1)) ++ (List.range' 41 1 ++ (List.range' 42 12 ++ List.range' 54 8)))) ++ (((List.range' 62 3 ++ (List.range' 65 24 ++ List.range' 89 6)) ++ (List.range' 95 2 ++ (List.range' 97 2 ++ List.range' 99 4))) ++ ((List.range' 103 18 ++ (List.range' 121 5 ++ List.range' 126 4)) ++ (List.range' 130 1 ++ (List.range' 131 8 ++ List.range' 139 1)))))

def packet2 : List Nat :=
  ((((List.range' 140 6 ++ (List.range' 146 1 ++ List.range' 147 4)) ++ (List.range' 151 1 ++ (List.range' 152 2 ++ List.range' 154 2))) ++ ((List.range' 156 1 ++ (List.range' 157 19 ++ List.range' 176 7)) ++ (List.range' 183 11 ++ (List.range' 194 2 ++ List.range' 196 1)))) ++ (((List.range' 197 9 ++ (List.range' 206 3 ++ List.range' 209 10)) ++ (List.range' 219 2 ++ (List.range' 221 7 ++ List.range' 228 5))) ++ ((List.range' 233 3 ++ (List.range' 236 12 ++ List.range' 248 2)) ++ (List.range' 250 5 ++ (List.range' 255 1 ++ List.range' 256 3)))))

def packet3 : List Nat :=
  ((((List.range' 259 3 ++ (List.range' 262 2 ++ List.range' 264 3)) ++ (List.range' 267 2 ++ (List.range' 269 3 ++ List.range' 272 2))) ++ ((List.range' 274 2 ++ (List.range' 276 1 ++ List.range' 277 1)) ++ (List.range' 278 3 ++ (List.range' 281 1 ++ List.range' 282 4)))) ++ (((List.range' 286 6 ++ (List.range' 292 2 ++ List.range' 294 1)) ++ (List.range' 295 1 ++ (List.range' 296 5 ++ List.range' 301 6))) ++ ((List.range' 307 2 ++ (List.range' 309 1 ++ List.range' 310 2)) ++ (List.range' 312 5 ++ (List.range' 317 4 ++ List.range' 321 1)))))

def packet4 : List Nat :=
  ((((List.range' 322 1 ++ (List.range' 323 1 ++ List.range' 324 3)) ++ (List.range' 327 1 ++ (List.range' 328 1 ++ List.range' 329 1))) ++ ((List.range' 330 1 ++ (List.range' 331 31 ++ List.range' 362 1)) ++ (List.range' 363 2 ++ (List.range' 365 2 ++ List.range' 367 2)))) ++ (((List.range' 369 5 ++ (List.range' 374 1 ++ List.range' 375 1)) ++ (List.range' 376 2 ++ (List.range' 378 1 ++ List.range' 379 1))) ++ ((List.range' 380 29 ++ (List.range' 409 15 ++ List.range' 424 13)) ++ (List.range' 437 3 ++ (List.range' 440 3 ++ List.range' 443 4)))))

def packet5 : List Nat :=
  ((((List.range' 447 1 ++ (List.range' 448 4 ++ List.range' 452 6)) ++ (List.range' 458 1 ++ (List.range' 459 1 ++ List.range' 460 2))) ++ ((List.range' 462 2 ++ (List.range' 464 1 ++ List.range' 465 1)) ++ (List.range' 466 1 ++ (List.range' 467 1 ++ List.range' 468 2)))) ++ (((List.range' 470 1 ++ (List.range' 471 24 ++ List.range' 495 3)) ++ (List.range' 498 4 ++ (List.range' 502 1 ++ List.range' 503 4))) ++ ((List.range' 507 1 ++ (List.range' 508 1 ++ List.range' 509 12)) ++ (List.range' 521 1 ++ (List.range' 522 1 ++ List.range' 523 7)))))

def packet6 : List Nat :=
  ((((List.range' 530 7 ++ List.range' 537 1) ++ (List.range' 538 1 ++ (List.range' 539 1 ++ List.range' 540 2))) ++ ((List.range' 542 1 ++ List.range' 543 1) ++ (List.range' 544 1 ++ (List.range' 545 1 ++ List.range' 546 10)))) ++ (((List.range' 556 2 ++ List.range' 558 3) ++ (List.range' 561 5 ++ (List.range' 566 1 ++ List.range' 567 2))) ++ ((List.range' 569 1 ++ List.range' 570 1) ++ (List.range' 571 1 ++ (List.range' 572 1 ++ List.range' 573 1)))))

def ordered : List Nat :=
  ((packet0 ++ (packet1 ++ packet2)) ++ ((packet3 ++ packet4) ++ (packet5 ++ packet6)))

theorem partition : ordered = List.range 574 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumColumns1723
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1723

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62065,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62112,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62063,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62310,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62064,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62067,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62184,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨62081,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨62185,![0,5,1,2,3,4]⟩,⟨62113,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨62068,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumPilot1723
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1723

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62063,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62082,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,2,3,4,5]⟩,⟨62084,![0,1,2,3,4,5]⟩,⟨60519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 3,[⟨0,4250,3,true,true,62063⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 3,[⟨1,4253,6,true,true,60522⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 4,[⟨2,4256,4,false,false,60517⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨60592,![0,1,2,4,5,3]⟩,⟨60608,![0,1,2,4,5,3]⟩,⟨60616,![0,1,2,4,5,3]⟩,⟨60622,![0,1,2,4,5,3]⟩,⟨60626,![0,1,2,4,5,3]⟩,⟨60628,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60579,![0,1,2,4,5,3]⟩,⟨60591,![0,1,2,4,5,3]⟩,⟨60607,![0,1,2,4,5,3]⟩,⟨60615,![0,1,2,4,5,3]⟩,⟨60621,![0,1,2,4,5,3]⟩,⟨60625,![0,1,2,4,5,3]⟩,⟨60627,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 4,[⟨3,4257,4,true,true,60580⟩,⟨4,4258,6,true,true,60627⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 3 2) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62063,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62064,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.face 1,[⟨42,4369,5,false,false,12⟩]⟩,
   ⟨.face 4,[⟨43,4370,5,false,false,30⟩,⟨44,4371,6,true,true,60501⟩]⟩,
   ⟨.face 5,[⟨45,4372,5,false,false,36⟩]⟩,
   ⟨.face 16,[⟨46,4373,5,false,false,102⟩]⟩,
   ⟨.face 17,[⟨47,4374,5,false,false,108⟩]⟩,
   ⟨.face 18,[⟨48,4377,5,false,false,114⟩]⟩,
   ⟨.face 20,[⟨49,4378,5,false,false,126⟩]⟩,
   ⟨.face 21,[⟨50,4379,5,false,false,132⟩]⟩,
   ⟨.face 25,[⟨51,4382,5,false,false,156⟩]⟩,
   ⟨.face 28,[⟨52,4385,5,false,false,174⟩]⟩,
   ⟨.face 38,[⟨53,4388,6,true,true,60501⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 42 12) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover3, ``cover34] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumStress1723
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1723

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame99 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61192,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61191,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 2,[⟨331,5125,0,true,true,13⟩,⟨332,5126,6,false,false,61192⟩]⟩,
   ⟨.face 8,[⟨333,5127,0,true,true,49⟩,⟨334,5128,6,false,false,61192⟩]⟩,
   ⟨.face 10,[⟨335,5129,0,true,true,61⟩,⟨336,5130,6,false,false,61192⟩]⟩,
   ⟨.face 16,[⟨337,5131,0,true,true,97⟩,⟨338,5132,6,false,false,61192⟩]⟩,
   ⟨.face 18,[⟨339,5133,0,true,true,109⟩,⟨340,5134,6,false,false,61192⟩]⟩,
   ⟨.face 24,[⟨341,5135,0,true,true,145⟩,⟨342,5136,6,false,false,61192⟩]⟩,
   ⟨.face 26,[⟨343,5137,0,true,true,157⟩,⟨344,5138,6,false,false,61192⟩]⟩,
   ⟨.face 32,[⟨345,5139,0,true,true,193⟩,⟨346,5140,6,false,false,61192⟩]⟩,
   ⟨.face 34,[⟨347,5141,0,true,true,205⟩,⟨348,5142,6,false,false,61192⟩]⟩,
   ⟨.face 40,[⟨349,5143,0,true,true,241⟩,⟨350,5144,6,false,false,61192⟩]⟩,
   ⟨.face 42,[⟨351,5145,0,true,true,253⟩,⟨352,5146,6,false,false,61192⟩]⟩,
   ⟨.face 48,[⟨353,5147,0,true,true,289⟩,⟨354,5148,6,false,false,61192⟩]⟩,
   ⟨.face 50,[⟨355,5149,0,true,true,301⟩,⟨356,5150,6,false,false,61192⟩]⟩,
   ⟨.face 54,[⟨357,5153,6,false,false,61192⟩]⟩,
   ⟨.face 56,[⟨358,5154,0,true,true,337⟩,⟨359,5155,6,false,false,61192⟩]⟩,
   ⟨.face 58,[⟨360,5156,0,true,true,349⟩,⟨361,5157,6,false,false,61192⟩]⟩]

theorem match103 : passed cols frame99 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 331 31) :=
  (batch columns_checked frame99_checked match103).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨61171,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61799,![1,2,3,4,5,0]⟩,⟨62537,![1,2,3,4,5,0]⟩,⟨61999,![1,2,3,4,5,0]⟩,⟨62555,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,4,5]⟩]
        else ![⟨61172,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61800,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62000,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 57,[⟨573,5543,6,true,true,62059⟩]⟩]

theorem match163 : passed cols frame159 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 573 1) :=
  (batch columns_checked frame159_checked match163).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover103, ``cover163] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumPacked1723_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1723

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,3,4,5,2]⟩,⟨60569,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60629,![0,1,2,3,5,4]⟩,⟨60631,![0,1,2,3,5,4]⟩,⟨60633,![0,1,2,3,5,4]⟩,⟨60635,![0,1,2,3,5,4]⟩,⟨60637,![0,1,2,3,5,4]⟩,⟨60639,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,3,4,5,2]⟩,⟨60570,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60630,![0,1,2,3,5,4]⟩,⟨60632,![0,1,2,3,5,4]⟩,⟨60634,![0,1,2,3,5,4]⟩,⟨60636,![0,1,2,3,5,4]⟩,⟨60638,![0,1,2,3,5,4]⟩,⟨60640,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 1,[⟨5,4261,6,true,true,60632⟩]⟩,
   ⟨.column 3,[⟨6,4262,3,false,false,60570⟩]⟩,
   ⟨.column 4,[⟨7,4265,6,true,true,60638⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 5 3) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60761,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60763,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60765,![0,1,2,3,5,4]⟩,⟨60767,![0,1,2,3,5,4]⟩,⟨60769,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60762,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60764,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60766,![0,1,2,3,5,4]⟩,⟨60768,![0,1,2,3,5,4]⟩,⟨60770,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 1,[⟨8,4268,1,false,false,60501⟩]⟩,
   ⟨.column 5,[⟨9,4271,5,true,true,60761⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 8 2) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,3,4,5]⟩,⟨60815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 4,[⟨10,4272,1,true,false,62184⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 10 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def groups63 : List Group :=
  [⟨.face 4,[⟨219,4781,6,true,true,60815⟩]⟩,
   ⟨.face 63,[⟨220,4786,1,false,false,368⟩]⟩]

theorem match63 : passed cols frame6 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 219 2) :=
  (batch columns_checked frame6_checked match63).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62082,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62186,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60822,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60821,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 4,[⟨11,4276,1,false,true,66357⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 11 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def groups65 : List Group :=
  [⟨.face 14,[⟨228,4819,5,true,true,90⟩,⟨229,4820,6,false,false,60822⟩]⟩,
   ⟨.face 15,[⟨230,4821,6,false,false,60822⟩]⟩,
   ⟨.face 31,[⟨231,4824,5,true,true,192⟩]⟩,
   ⟨.face 39,[⟨232,4827,6,false,false,60822⟩]⟩]

theorem match65 : passed cols frame7 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 228 5) :=
  (batch columns_checked frame7_checked match65).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60827,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60832,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62219,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60828,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60831,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 4,[⟨12,4279,6,false,false,60827⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 12 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def groups69 : List Group :=
  [⟨.face 37,[⟨250,4876,6,false,false,60832⟩]⟩,
   ⟨.face 41,[⟨251,4877,1,true,true,248⟩]⟩,
   ⟨.face 44,[⟨252,4878,1,true,true,266⟩,⟨253,4879,6,false,false,60832⟩]⟩,
   ⟨.face 45,[⟨254,4880,6,false,false,60832⟩]⟩]

theorem match69 : passed cols frame8 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 250 5) :=
  (batch columns_checked frame8_checked match69).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,2,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60536,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60779,![0,1,3,4,5,2]⟩,⟨60817,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60840,![0,1,2,4,5,3]⟩,⟨60850,![0,1,2,4,5,3]⟩,⟨60856,![0,1,2,4,5,3]⟩,⟨60860,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60863,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60535,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60780,![0,1,3,4,5,2]⟩,⟨60818,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60839,![0,1,2,4,5,3]⟩,⟨60849,![0,1,2,4,5,3]⟩,⟨60855,![0,1,2,4,5,3]⟩,⟨60859,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60864,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 3,[⟨13,4282,3,false,false,60780⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 13 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,2,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60554,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60797,![0,1,3,4,5,2]⟩,⟨60823,![0,1,3,4,5,2]⟩,⟨60849,![0,1,3,4,5,2]⟩,⟨60867,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60882,![0,1,2,4,5,3]⟩,⟨60886,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60889,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60553,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60798,![0,1,3,4,5,2]⟩,⟨60824,![0,1,3,4,5,2]⟩,⟨60850,![0,1,3,4,5,2]⟩,⟨60868,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60881,![0,1,2,4,5,3]⟩,⟨60885,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60890,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 3,[⟨14,4287,3,true,true,60797⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 14 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60570,![0,2,3,4,5,1]⟩,⟨60762,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60901,![0,1,2,3,5,4]⟩,⟨60903,![0,1,2,3,5,4]⟩,⟨60905,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60907,![0,1,2,3,5,4]⟩,⟨60909,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60569,![0,2,3,4,5,1]⟩,⟨60761,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60902,![0,1,2,3,5,4]⟩,⟨60904,![0,1,2,3,5,4]⟩,⟨60906,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60908,![0,1,2,3,5,4]⟩,⟨60910,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 1,[⟨15,4288,6,true,true,60904⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 15 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,3,4,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60924,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62257,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨60923,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 2,[⟨16,4289,2,false,false,62187⟩]⟩,
   ⟨.column 5,[⟨17,4292,6,true,true,62259⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 16 2) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,3,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60616,![0,2,3,4,5,1]⟩,⟨60800,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60925,![0,1,3,4,5,2]⟩,⟨60961,![0,1,3,4,5,2]⟩,⟨60989,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61016,![0,1,2,4,5,3]⟩,⟨61022,![0,1,2,4,5,3]⟩,⟨61024,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60615,![0,2,3,4,5,1]⟩,⟨60799,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60926,![0,1,3,4,5,2]⟩,⟨60962,![0,1,3,4,5,2]⟩,⟨60990,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61015,![0,1,2,4,5,3]⟩,⟨61021,![0,1,2,4,5,3]⟩,⟨61023,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 4,[⟨18,4296,1,false,true,69353⟩,⟨19,4297,4,false,false,60926⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 18 2) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,3,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60628,![0,2,3,4,5,1]⟩,⟨60812,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60937,![0,1,3,4,5,2]⟩,⟨60973,![0,1,3,4,5,2]⟩,⟨61007,![0,1,3,4,5,2]⟩,⟨61023,![0,1,3,4,5,2]⟩,⟨61029,![0,1,3,4,5,2]⟩,⟨61031,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60627,![0,2,3,4,5,1]⟩,⟨60811,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60938,![0,1,3,4,5,2]⟩,⟨60974,![0,1,3,4,5,2]⟩,⟨61008,![0,1,3,4,5,2]⟩,⟨61024,![0,1,3,4,5,2]⟩,⟨61030,![0,1,3,4,5,2]⟩,⟨61032,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 1,[⟨20,4301,1,true,true,60628⟩,⟨21,4302,5,true,false,69727⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 20 2) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,4,5,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60632,![0,2,3,4,5,1]⟩,⟨60814,![0,2,3,4,5,1]⟩,⟨60904,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61034,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61041,![0,1,2,3,5,4]⟩,⟨61043,![0,1,2,3,5,4]⟩,⟨61045,![0,1,2,3,5,4]⟩,⟨61047,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60631,![0,2,3,4,5,1]⟩,⟨60813,![0,2,3,4,5,1]⟩,⟨60903,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61033,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61042,![0,1,2,3,5,4]⟩,⟨61044,![0,1,2,3,5,4]⟩,⟨61046,![0,1,2,3,5,4]⟩,⟨61048,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 4,[⟨22,4307,6,true,true,61046⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 22 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,4,5,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60634,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60906,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61042,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61049,![0,1,2,3,5,4]⟩,⟨61051,![0,1,2,3,5,4]⟩,⟨61053,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60633,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60905,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61041,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61050,![0,1,2,3,5,4]⟩,⟨61052,![0,1,2,3,5,4]⟩,⟨61054,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 4,[⟨23,4312,6,false,false,61051⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 23 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,4,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62148,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62291,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61058,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62219,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62294,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62296,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61057,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 4,[⟨24,4314,1,false,true,69941⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 24 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,4,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60638,![0,2,3,4,5,1]⟩,⟨60818,![0,2,3,4,5,1]⟩,⟨60908,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61038,![0,1,2,4,5,3]⟩,⟨61046,![0,1,2,4,5,3]⟩,⟨61052,![0,1,2,4,5,3]⟩,⟨61056,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61059,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60637,![0,2,3,4,5,1]⟩,⟨60817,![0,2,3,4,5,1]⟩,⟨60907,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61037,![0,1,2,4,5,3]⟩,⟨61045,![0,1,2,4,5,3]⟩,⟨61051,![0,1,2,4,5,3]⟩,⟨61055,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61060,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 5,[⟨25,4318,2,false,false,70010⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 25 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,5,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60690,![0,2,3,4,5,1]⟩,⟨60850,![0,2,3,4,5,1]⟩,⟨60960,![0,2,3,4,5,1]⟩,⟨61046,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61109,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61136,![0,1,2,4,5,3]⟩,⟨61140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61143,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60689,![0,2,3,4,5,1]⟩,⟨60849,![0,2,3,4,5,1]⟩,⟨60959,![0,2,3,4,5,1]⟩,⟨61045,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61110,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61135,![0,1,2,4,5,3]⟩,⟨61139,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61144,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 2,[⟨26,4321,6,true,true,61135⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 26 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,5,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60696,![0,2,3,4,5,1]⟩,⟨60856,![0,2,3,4,5,1]⟩,⟨60966,![0,2,3,4,5,1]⟩,⟨61052,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61121,![0,1,3,4,5,2]⟩,⟨61135,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61146,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60695,![0,2,3,4,5,1]⟩,⟨60855,![0,2,3,4,5,1]⟩,⟨60965,![0,2,3,4,5,1]⟩,⟨61051,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61122,![0,1,3,4,5,2]⟩,⟨61136,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61145,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 3,[⟨27,4324,3,true,true,60966⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 27 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,5,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60704,![0,2,3,4,5,1]⟩,⟨60864,![0,2,3,4,5,1]⟩,⟨60974,![0,2,3,4,5,1]⟩,⟨61060,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61129,![0,1,3,4,5,2]⟩,⟨61143,![0,1,3,4,5,2]⟩,⟨61149,![0,1,3,4,5,2]⟩,⟨61151,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60703,![0,2,3,4,5,1]⟩,⟨60863,![0,2,3,4,5,1]⟩,⟨60973,![0,2,3,4,5,1]⟩,⟨61059,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61130,![0,1,3,4,5,2]⟩,⟨61144,![0,1,3,4,5,2]⟩,⟨61150,![0,1,3,4,5,2]⟩,⟨61152,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 4,[⟨28,4329,4,true,true,61060⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 28 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60728,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60998,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61120,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61159,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61172,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61178,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60727,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60997,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61119,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61160,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61171,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61177,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 4,[⟨29,4333,3,false,true,72449⟩]⟩,
   ⟨.column 5,[⟨30,4336,5,true,true,61120⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 29 2) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def groups99 : List Group :=
  [⟨.face 53,[⟨327,5115,1,true,true,274704⟩]⟩]

theorem match99 : passed cols frame22 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 327 1) :=
  (batch columns_checked frame22_checked match99).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,7,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60744,![0,2,3,4,5,1]⟩,⟨60882,![0,2,3,4,5,1]⟩,⟨61014,![0,2,3,4,5,1]⟩,⟨61078,![0,2,3,4,5,1]⟩,⟨61136,![0,2,3,4,5,1]⟩,⟨61162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61182,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61185,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60743,![0,2,3,4,5,1]⟩,⟨60881,![0,2,3,4,5,1]⟩,⟨61013,![0,2,3,4,5,1]⟩,⟨61077,![0,2,3,4,5,1]⟩,⟨61135,![0,2,3,4,5,1]⟩,⟨61161,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61181,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61186,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 3,[⟨31,4341,3,false,false,61013⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 31 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,3,8,11,12],
   fun i b => (if b then ![⟨60621,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61236,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61375,![0,1,3,4,5,2]⟩,⟨61391,![0,1,3,4,5,2]⟩,⟨61409,![0,1,3,4,5,2]⟩,⟨61421,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61430,![0,1,2,4,5,3]⟩,⟨61432,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60622,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61235,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61376,![0,1,3,4,5,2]⟩,⟨61392,![0,1,3,4,5,2]⟩,⟨61410,![0,1,3,4,5,2]⟩,⟨61422,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61429,![0,1,2,4,5,3]⟩,⟨61431,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 4,[⟨32,4342,4,false,false,61376⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 32 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,4,6,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61364,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61437,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61460,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61467,![0,1,2,3,5,4]⟩,⟨61469,![0,1,2,3,5,4]⟩,⟨61471,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61363,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61438,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61459,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61468,![0,1,2,3,5,4]⟩,⟨61470,![0,1,2,3,5,4]⟩,⟨61472,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 5,[⟨33,4343,5,false,false,61438⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 33 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![3,4,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61860,![0,1,2,3,4,5]⟩]
        else ![⟨62257,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62447,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62523,![0,1,2,3,4,5]⟩,⟨61859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 5,[⟨34,4346,6,true,true,62523⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 34 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![3,5,6,8,12],
   fun i b => (if b then ![⟨60947,![1,2,3,4,5,0]⟩,⟨61379,![1,2,3,4,5,0]⟩,⟨61607,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61822,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61876,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61883,![0,1,2,3,5,4]⟩,⟨61885,![0,1,2,3,5,4]⟩,⟨61887,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60948,![1,2,3,4,5,0]⟩,⟨61380,![1,2,3,4,5,0]⟩,⟨61608,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61821,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61875,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61884,![0,1,2,3,5,4]⟩,⟨61886,![0,1,2,3,5,4]⟩,⟨61888,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 4,[⟨35,4349,6,true,true,61886⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 35 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![3,6,7,11,12],
   fun i b => (if b then ![⟨60989,![1,2,3,4,5,0]⟩,⟨61403,![1,2,3,4,5,0]⟩,⟨61643,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61844,![0,2,3,4,5,1]⟩,⟨61882,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61920,![0,1,2,4,5,3]⟩,⟨61926,![0,1,2,4,5,3]⟩,⟨61928,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60990,![1,2,3,4,5,0]⟩,⟨61404,![1,2,3,4,5,0]⟩,⟨61644,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61843,![0,2,3,4,5,1]⟩,⟨61881,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61919,![0,1,2,4,5,3]⟩,⟨61925,![0,1,2,4,5,3]⟩,⟨61927,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 4,[⟨36,4352,4,true,true,61844⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 36 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![3,6,8,11,12],
   fun i b => (if b then ![⟨61001,![1,2,3,4,5,0]⟩,⟨61409,![1,2,3,4,5,0]⟩,⟨61649,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61850,![0,2,3,4,5,1]⟩,⟨61888,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61919,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61932,![0,1,2,4,5,3]⟩,⟨61934,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61002,![1,2,3,4,5,0]⟩,⟨61410,![1,2,3,4,5,0]⟩,⟨61650,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61849,![0,2,3,4,5,1]⟩,⟨61887,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61920,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61931,![0,1,2,4,5,3]⟩,⟨61933,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 4,[⟨37,4355,6,true,true,61933⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 37 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![3,7,8,11,12],
   fun i b => (if b then ![⟨61015,![1,2,3,4,5,0]⟩,⟨61421,![1,2,3,4,5,0]⟩,⟨61663,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61862,![0,2,3,4,5,1]⟩,⟨61900,![0,2,3,4,5,1]⟩,⟨61920,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61942,![0,1,2,4,5,3]⟩,⟨61944,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61016,![1,2,3,4,5,0]⟩,⟨61422,![1,2,3,4,5,0]⟩,⟨61664,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61861,![0,2,3,4,5,1]⟩,⟨61899,![0,2,3,4,5,1]⟩,⟨61919,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61941,![0,1,2,4,5,3]⟩,⟨61943,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 4,[⟨38,4358,4,true,true,61862⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 38 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![3,8,10,11,12],
   fun i b => (if b then ![⟨61029,![1,2,3,4,5,0]⟩,⟨61431,![1,2,3,4,5,0]⟩,⟨61675,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61872,![0,2,3,4,5,1]⟩,⟨61910,![0,2,3,4,5,1]⟩,⟨61934,![0,2,3,4,5,1]⟩,⟨61944,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61947,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61030,![1,2,3,4,5,0]⟩,⟨61432,![1,2,3,4,5,0]⟩,⟨61676,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61871,![0,2,3,4,5,1]⟩,⟨61909,![0,2,3,4,5,1]⟩,⟨61933,![0,2,3,4,5,1]⟩,⟨61943,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61948,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 1,[⟨39,4361,1,true,true,61431⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 39 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![4,7,8,9,10],
   fun i b => (if b then ![⟨62300,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62490,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62549,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62552,![0,1,2,3,4,5]⟩,⟨62010,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62009,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 5,[⟨40,4364,6,false,false,62552⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 40 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![5,8,10,11,12],
   fun i b => (if b then ![⟨61149,![1,2,3,4,5,0]⟩,⟨61531,![1,2,3,4,5,0]⟩,⟨61783,![1,2,3,4,5,0]⟩,⟨61909,![1,2,3,4,5,0]⟩,⟨61983,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62038,![0,2,3,4,5,1]⟩,⟨62046,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62049,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61150,![1,2,3,4,5,0]⟩,⟨61532,![1,2,3,4,5,0]⟩,⟨61784,![1,2,3,4,5,0]⟩,⟨61910,![1,2,3,4,5,0]⟩,⟨61984,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62037,![0,2,3,4,5,1]⟩,⟨62045,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62050,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 4,[⟨41,4368,3,true,false,89627⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 41 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62068,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62065,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62066,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.face 2,[⟨54,4389,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨55,4392,4,false,true,413⟩,⟨56,4393,6,false,false,60504⟩]⟩,
   ⟨.face 6,[⟨57,4396,6,false,false,60504⟩]⟩,
   ⟨.face 12,[⟨58,4401,4,false,true,461⟩]⟩,
   ⟨.face 34,[⟨59,4404,4,true,true,209⟩]⟩,
   ⟨.face 50,[⟨60,4407,4,true,true,209⟩,⟨61,4408,6,true,true,60503⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 54 8) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62075,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62079,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,3,5,4]⟩,⟨62071,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62077,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.face 36,[⟨62,4411,6,false,false,60516⟩]⟩,
   ⟨.face 40,[⟨63,4414,6,false,false,60516⟩]⟩,
   ⟨.face 50,[⟨64,4417,4,true,true,209⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 62 3) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.face 1,[⟨65,4418,3,false,false,10⟩,⟨66,4419,6,true,true,60517⟩]⟩,
   ⟨.face 4,[⟨67,4420,3,false,false,28⟩,⟨68,4421,6,true,true,60517⟩]⟩,
   ⟨.face 5,[⟨69,4422,3,false,false,34⟩,⟨70,4423,6,true,true,60517⟩]⟩,
   ⟨.face 16,[⟨71,4426,6,true,true,60517⟩]⟩,
   ⟨.face 20,[⟨72,4429,6,true,true,60517⟩]⟩,
   ⟨.face 21,[⟨73,4432,6,true,true,60517⟩]⟩,
   ⟨.face 32,[⟨74,4433,3,false,false,196⟩]⟩,
   ⟨.face 33,[⟨75,4434,3,false,false,202⟩,⟨76,4435,6,true,true,60517⟩]⟩,
   ⟨.face 34,[⟨77,4438,3,false,false,208⟩]⟩,
   ⟨.face 36,[⟨78,4439,3,false,false,220⟩,⟨79,4440,6,true,true,60517⟩]⟩,
   ⟨.face 37,[⟨80,4441,3,false,false,226⟩,⟨81,4442,6,true,true,60517⟩]⟩,
   ⟨.face 38,[⟨82,4445,6,true,true,60517⟩]⟩,
   ⟨.face 39,[⟨83,4448,3,false,false,238⟩]⟩,
   ⟨.face 48,[⟨84,4451,6,true,true,60517⟩]⟩,
   ⟨.face 52,[⟨85,4457,3,false,false,316⟩,⟨86,4458,6,true,true,60517⟩]⟩,
   ⟨.face 53,[⟨87,4461,6,true,true,60517⟩]⟩,
   ⟨.face 56,[⟨88,4464,3,false,false,292⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 65 24) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover63, ``cover7, ``cover65, ``cover8, ``cover69, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover20, ``cover21, ``cover22, ``cover99, ``cover23, ``cover24, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover35, ``cover36, ``cover37] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame38 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62064,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62082,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.face 9,[⟨89,4465,5,true,true,60⟩]⟩,
   ⟨.face 12,[⟨90,4466,5,true,true,78⟩]⟩,
   ⟨.face 14,[⟨91,4469,5,true,true,90⟩]⟩,
   ⟨.face 28,[⟨92,4472,5,true,true,174⟩]⟩,
   ⟨.face 29,[⟨93,4475,6,false,false,60522⟩]⟩,
   ⟨.face 47,[⟨94,4478,5,true,true,96⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 89 6) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62081,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,4,5]⟩,⟨60536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,5,4]⟩,⟨62092,![0,1,2,3,5,4]⟩,⟨62095,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.face 20,[⟨95,4481,6,false,false,60536⟩]⟩,
   ⟨.face 21,[⟨96,4486,6,false,false,60536⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 95 2) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62101,![0,1,2,4,5,3]⟩,⟨62107,![0,1,2,4,5,3]⟩,⟨62109,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60564,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62078,![0,1,2,4,5,3]⟩,⟨62085,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60563,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.face 28,[⟨97,4489,6,true,true,60563⟩]⟩,
   ⟨.face 29,[⟨98,4494,6,true,true,60563⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 97 2) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,4,5,3]⟩,⟨62103,![0,1,2,4,5,3]⟩,⟨60552,![0,1,2,4,5,3]⟩,⟨62111,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62086,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.face 52,[⟨99,4499,3,false,false,316⟩,⟨100,4500,6,true,true,60567⟩]⟩,
   ⟨.face 53,[⟨101,4505,6,true,true,60567⟩]⟩,
   ⟨.face 60,[⟨102,4508,6,true,true,60567⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 99 4) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,4,5]⟩,⟨60570,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.face 2,[⟨103,4509,2,false,true,399⟩,⟨104,4510,6,false,false,60570⟩]⟩,
   ⟨.face 8,[⟨105,4511,2,false,true,435⟩,⟨106,4512,6,false,false,60570⟩]⟩,
   ⟨.face 10,[⟨107,4513,2,false,true,447⟩,⟨108,4514,6,false,false,60570⟩]⟩,
   ⟨.face 16,[⟨109,4515,2,false,true,483⟩,⟨110,4516,6,false,false,60570⟩]⟩,
   ⟨.face 18,[⟨111,4517,2,false,true,495⟩,⟨112,4518,6,false,false,60570⟩]⟩,
   ⟨.face 24,[⟨113,4519,2,false,true,531⟩,⟨114,4520,6,false,false,60570⟩]⟩,
   ⟨.face 26,[⟨115,4521,2,false,true,543⟩,⟨116,4522,6,false,false,60570⟩]⟩,
   ⟨.face 50,[⟨117,4525,6,false,false,60570⟩]⟩,
   ⟨.face 54,[⟨118,4529,5,false,true,110125⟩,⟨119,4530,6,false,false,60570⟩]⟩,
   ⟨.face 63,[⟨120,4535,2,true,true,357⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 103 18) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,3,5,4]⟩,⟨62118,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 48,[⟨121,4536,2,false,true,675⟩,⟨122,4537,6,false,false,60580⟩]⟩,
   ⟨.face 50,[⟨123,4541,6,false,false,60580⟩]⟩,
   ⟨.face 54,[⟨124,4544,6,false,false,60580⟩]⟩,
   ⟨.face 63,[⟨125,4551,2,true,true,357⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 121 5) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60581,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62125,![0,1,2,3,4,5]⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60582,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 6,[⟨126,4552,6,false,false,60586⟩]⟩,
   ⟨.face 54,[⟨127,4555,4,true,true,233⟩,⟨128,4556,6,true,true,60585⟩]⟩,
   ⟨.face 60,[⟨129,4561,4,true,true,269⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 126 4) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![0,1,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62075,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62136,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60616,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,3,5,4]⟩,⟨62138,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.face 0,[⟨130,4565,4,true,false,120683⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 130 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 0,[⟨131,4566,6,true,true,60633⟩]⟩,
   ⟨.face 5,[⟨132,4567,6,true,true,60633⟩]⟩,
   ⟨.face 20,[⟨133,4570,6,true,true,60633⟩]⟩,
   ⟨.face 21,[⟨134,4573,6,true,true,60633⟩]⟩,
   ⟨.face 32,[⟨135,4574,6,true,true,60633⟩]⟩,
   ⟨.face 36,[⟨136,4575,6,true,true,60633⟩]⟩,
   ⟨.face 37,[⟨137,4576,6,true,true,60633⟩]⟩,
   ⟨.face 53,[⟨138,4579,6,true,true,60633⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 131 8) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,3,4,5]⟩,⟨60636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 50,[⟨139,4582,6,false,false,60636⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 139 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60662,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 0,[⟨140,4583,6,false,false,60662⟩]⟩,
   ⟨.face 4,[⟨141,4584,6,false,false,60662⟩]⟩,
   ⟨.face 5,[⟨142,4585,6,false,false,60662⟩]⟩,
   ⟨.face 32,[⟨143,4586,6,false,false,60662⟩]⟩,
   ⟨.face 37,[⟨144,4587,6,false,false,60662⟩]⟩,
   ⟨.face 52,[⟨145,4590,3,true,true,316⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 140 6) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨62159,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62163,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 63,[⟨146,4597,2,false,false,357⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 146 1) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,3,4,5,2]⟩,⟨62149,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60704,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,4,5,3]⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨62176,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60703,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 16,[⟨147,4602,6,false,false,60704⟩]⟩,
   ⟨.face 21,[⟨148,4609,6,false,false,60704⟩]⟩,
   ⟨.face 48,[⟨149,4614,6,false,false,60704⟩]⟩,
   ⟨.face 53,[⟨150,4621,6,false,false,60704⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 147 4) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60721,![0,1,3,4,5,2]⟩,⟨62181,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60754,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,3,4,5,2]⟩,⟨62139,![0,1,3,4,5,2]⟩,⟨62161,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨60722,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60753,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 62,[⟨151,4624,6,true,true,60753⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 151 1) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62110,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60723,![0,1,3,4,5,2]⟩,⟨62182,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60756,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62175,![0,1,3,4,5,2]⟩,⟨60724,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60755,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 40,[⟨152,4627,4,true,true,245⟩]⟩,
   ⟨.face 62,[⟨153,4630,6,false,false,60756⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 152 2) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨60727,![0,1,3,4,5,2]⟩,⟨60741,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60758,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62162,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60728,![0,1,3,4,5,2]⟩,⟨60742,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60757,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 53,[⟨154,4634,0,true,true,160168⟩,⟨155,4635,6,true,true,60757⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 154 2) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,3,4,5,2]⟩,⟨62183,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60760,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,3,4,5,2]⟩,⟨62163,![0,1,3,4,5,2]⟩,⟨62177,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60759,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 63,[⟨156,4640,2,true,true,357⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 156 1) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60762,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62185,![0,1,2,3,4,5]⟩,⟨60761,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 1,[⟨157,4641,1,false,false,8⟩]⟩,
   ⟨.face 4,[⟨158,4642,1,false,false,26⟩,⟨159,4643,6,true,true,60761⟩]⟩,
   ⟨.face 5,[⟨160,4644,1,false,false,32⟩,⟨161,4645,1,true,false,416⟩,⟨162,4646,6,true,true,60761⟩]⟩,
   ⟨.face 8,[⟨163,4647,1,false,false,50⟩,⟨164,4648,6,true,true,60761⟩]⟩,
   ⟨.face 9,[⟨165,4649,1,false,false,56⟩]⟩,
   ⟨.face 12,[⟨166,4650,1,false,false,74⟩]⟩,
   ⟨.face 13,[⟨167,4651,1,false,false,80⟩,⟨168,4652,6,true,true,60761⟩]⟩,
   ⟨.face 17,[⟨169,4655,6,true,true,60761⟩]⟩,
   ⟨.face 25,[⟨170,4658,6,true,true,60761⟩]⟩,
   ⟨.face 28,[⟨171,4661,6,true,true,60761⟩]⟩,
   ⟨.face 31,[⟨172,4664,1,false,false,176⟩]⟩,
   ⟨.face 32,[⟨173,4667,6,true,true,60761⟩]⟩,
   ⟨.face 46,[⟨174,4670,1,false,false,266⟩]⟩,
   ⟨.face 47,[⟨175,4673,6,true,true,60761⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 157 19) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62063,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60764,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,2,3,4,5]⟩,⟨62187,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60763,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 3,[⟨176,4674,6,false,false,60764⟩]⟩,
   ⟨.face 6,[⟨177,4675,5,false,true,426⟩,⟨178,4676,6,false,false,60764⟩]⟩,
   ⟨.face 7,[⟨179,4677,5,true,true,48⟩]⟩,
   ⟨.face 23,[⟨180,4680,6,false,false,60764⟩]⟩,
   ⟨.face 47,[⟨181,4683,5,true,true,96⟩]⟩,
   ⟨.face 59,[⟨182,4688,6,false,false,60764⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 176 7) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62185,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62189,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 0,[⟨183,4691,1,false,false,2⟩]⟩,
   ⟨.face 4,[⟨184,4694,1,false,false,26⟩]⟩,
   ⟨.face 33,[⟨185,4695,1,false,false,200⟩]⟩,
   ⟨.face 36,[⟨186,4696,1,false,false,218⟩,⟨187,4697,6,true,true,60769⟩]⟩,
   ⟨.face 37,[⟨188,4698,1,false,false,224⟩,⟨189,4699,6,true,true,60769⟩]⟩,
   ⟨.face 40,[⟨190,4702,1,true,false,626⟩,⟨191,4703,6,true,true,60769⟩]⟩,
   ⟨.face 42,[⟨192,4706,6,true,true,60769⟩]⟩,
   ⟨.face 46,[⟨193,4709,1,false,false,266⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 183 11) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62199,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨60780,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62197,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60779,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 20,[⟨194,4712,6,false,false,60780⟩]⟩,
   ⟨.face 50,[⟨195,4715,1,true,true,290⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 194 2) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62209,![0,1,2,3,5,4]⟩,⟨60793,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60798,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62074,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60794,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60797,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 23,[⟨196,4720,6,true,true,60797⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 196 1) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60800,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62075,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨62204,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62210,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 18,[⟨197,4723,6,false,false,60800⟩]⟩,
   ⟨.face 32,[⟨198,4726,6,false,false,60800⟩]⟩,
   ⟨.face 36,[⟨199,4731,6,false,false,60800⟩]⟩,
   ⟨.face 38,[⟨200,4734,6,false,false,60800⟩]⟩,
   ⟨.face 40,[⟨201,4739,6,false,false,60800⟩]⟩,
   ⟨.face 48,[⟨202,4742,4,false,true,581⟩,⟨203,4743,6,false,false,60800⟩]⟩,
   ⟨.face 52,[⟨204,4748,4,false,true,605⟩]⟩,
   ⟨.face 58,[⟨205,4751,4,true,true,257⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 197 9) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,4,5,3]⟩,⟨62207,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62214,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62215,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 18,[⟨206,4754,6,true,true,60811⟩]⟩,
   ⟨.face 52,[⟨207,4757,6,true,true,60811⟩]⟩,
   ⟨.face 56,[⟨208,4760,6,true,true,60811⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 206 3) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62080,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩,⟨60814,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60813,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 3,[⟨209,4761,6,false,false,60814⟩]⟩,
   ⟨.face 5,[⟨210,4764,6,false,false,60814⟩]⟩,
   ⟨.face 6,[⟨211,4765,3,true,true,40⟩,⟨212,4766,6,false,false,60814⟩]⟩,
   ⟨.face 7,[⟨213,4767,3,true,true,46⟩,⟨214,4768,6,false,false,60814⟩]⟩,
   ⟨.face 31,[⟨215,4771,3,true,true,142⟩]⟩,
   ⟨.face 42,[⟨216,4774,3,true,true,208⟩]⟩,
   ⟨.face 43,[⟨217,4777,3,true,true,214⟩]⟩,
   ⟨.face 46,[⟨218,4780,3,true,true,232⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 209 10) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover38, ``cover39, ``cover40, ``cover41, ``cover42, ``cover43, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61, ``cover62] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame63 : Frame :=
  ⟨![0,2,4,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62081,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,2,3,4,5]⟩,⟨60818,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60817,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 0,[⟨221,4791,6,true,true,60817⟩]⟩,
   ⟨.face 5,[⟨222,4796,6,true,true,60817⟩]⟩,
   ⟨.face 13,[⟨223,4801,6,true,true,60817⟩]⟩,
   ⟨.face 21,[⟨224,4806,6,true,true,60817⟩]⟩,
   ⟨.face 26,[⟨225,4810,3,false,false,176570⟩]⟩,
   ⟨.face 27,[⟨226,4814,3,false,false,176578⟩]⟩,
   ⟨.face 30,[⟨227,4818,3,false,false,176602⟩]⟩]

theorem match64 : passed cols frame63 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 221 7) :=
  (batch columns_checked frame63_checked match64).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,2,4,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60824,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62083,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,2,3,4,5]⟩,⟨60823,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 42,[⟨233,4831,5,false,false,178322⟩]⟩,
   ⟨.face 58,[⟨234,4837,3,true,true,178480⟩,⟨235,4838,6,true,true,60823⟩]⟩]

theorem match66 : passed cols frame64 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 233 3) :=
  (batch columns_checked frame64_checked match66).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62084,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 10,[⟨236,4841,3,false,false,16⟩]⟩,
   ⟨.face 11,[⟨237,4844,6,true,true,60825⟩]⟩,
   ⟨.face 14,[⟨238,4849,3,false,false,40⟩,⟨239,4850,6,true,true,60825⟩]⟩,
   ⟨.face 35,[⟨240,4851,6,true,true,60825⟩]⟩,
   ⟨.face 36,[⟨241,4854,6,true,true,60825⟩]⟩,
   ⟨.face 38,[⟨242,4855,3,false,false,232⟩,⟨243,4856,6,true,true,60825⟩]⟩,
   ⟨.face 39,[⟨244,4857,3,false,false,238⟩,⟨245,4858,6,true,true,60825⟩]⟩,
   ⟨.face 55,[⟨246,4861,3,false,false,334⟩]⟩,
   ⟨.face 58,[⟨247,4864,3,false,false,304⟩]⟩]

theorem match67 : passed cols frame65 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 236 12) :=
  (batch columns_checked frame65_checked match67).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,2,4,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62218,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60828,![0,1,2,3,4,5]⟩,⟨60830,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62085,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60827,![0,1,2,3,4,5]⟩,⟨60829,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 28,[⟨248,4869,6,true,true,60829⟩]⟩,
   ⟨.face 63,[⟨249,4873,5,false,false,179554⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 248 2) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62091,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62195,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62229,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60846,![0,1,2,3,4,5]⟩,⟨60848,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60845,![0,1,2,3,4,5]⟩,⟨60847,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 15,[⟨255,4885,6,true,true,60847⟩]⟩]

theorem match70 : passed cols frame67 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 255 1) :=
  (batch columns_checked frame67_checked match70).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62092,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩,⟨60850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62224,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62230,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 22,[⟨256,4888,6,false,false,60850⟩]⟩,
   ⟨.face 50,[⟨257,4891,3,true,true,304⟩,⟨258,4892,6,true,true,60849⟩]⟩]

theorem match71 : passed cols frame68 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 256 3) :=
  (batch columns_checked frame68_checked match71).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62199,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62233,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60860,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,3,4,5]⟩,⟨60859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 8,[⟨259,4895,1,false,false,50⟩]⟩,
   ⟨.face 16,[⟨260,4898,1,false,false,98⟩]⟩,
   ⟨.face 28,[⟨261,4901,6,true,true,60859⟩]⟩]

theorem match72 : passed cols frame69 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 259 3) :=
  (batch columns_checked frame69_checked match72).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62101,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60872,![0,1,2,3,4,5]⟩,⟨60874,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62226,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,4,5]⟩,⟨60873,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 5,[⟨262,4908,6,true,true,60873⟩]⟩,
   ⟨.face 56,[⟨263,4912,5,false,false,192298⟩]⟩]

theorem match73 : passed cols frame70 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 262 2) :=
  (batch columns_checked frame70_checked match73).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62227,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62102,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60872,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 32,[⟨264,4917,6,false,false,60876⟩]⟩,
   ⟨.face 37,[⟨265,4922,6,false,false,60876⟩]⟩,
   ⟨.face 56,[⟨266,4926,4,true,true,192940⟩]⟩]

theorem match74 : passed cols frame71 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 264 3) :=
  (batch columns_checked frame71_checked match74).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62107,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60793,![0,1,3,4,5,2]⟩,⟨62221,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60886,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60794,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62240,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 10,[⟨267,4929,6,false,false,60886⟩]⟩,
   ⟨.face 30,[⟨268,4932,6,false,false,60886⟩]⟩]

theorem match75 : passed cols frame72 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 267 2) :=
  (batch columns_checked frame72_checked match75).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60552,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62222,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60890,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60551,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,3,4,5,2]⟩,⟨62239,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60889,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 18,[⟨269,4935,6,false,false,60890⟩]⟩,
   ⟨.face 22,[⟨270,4940,6,false,false,60890⟩]⟩,
   ⟨.face 62,[⟨271,4943,6,false,false,60890⟩]⟩]

theorem match76 : passed cols frame73 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 269 3) :=
  (batch columns_checked frame73_checked match76).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,2,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62109,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60892,![0,1,2,3,4,5]⟩,⟨60894,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62212,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62233,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60891,![0,1,2,3,4,5]⟩,⟨60893,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 5,[⟨272,4950,6,true,true,60893⟩]⟩,
   ⟨.face 56,[⟨273,4954,5,false,false,198058⟩]⟩]

theorem match77 : passed cols frame74 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 272 2) :=
  (batch columns_checked frame74_checked match77).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60891,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60896,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62110,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60892,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60895,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 32,[⟨274,4959,6,false,false,60896⟩]⟩,
   ⟨.face 56,[⟨275,4963,4,true,true,198700⟩]⟩]

theorem match78 : passed cols frame75 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 274 2) :=
  (batch columns_checked frame75_checked match78).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62111,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60892,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60898,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62235,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60891,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60897,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 53,[⟨276,4967,1,true,true,199312⟩]⟩]

theorem match79 : passed cols frame76 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 276 1) :=
  (batch columns_checked frame76_checked match79).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,3,4,5,2]⟩,⟨60827,![0,1,3,4,5,2]⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨60871,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60891,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60828,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60872,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨60892,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 61,[⟨277,4972,1,false,false,368⟩]⟩]

theorem match80 : passed cols frame77 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 277 1) :=
  (batch columns_checked frame77_checked match80).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,3,4,5]⟩,⟨60906,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60905,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 0,[⟨278,4973,1,true,true,2⟩]⟩,
   ⟨.face 5,[⟨279,4974,1,true,true,32⟩]⟩,
   ⟨.face 42,[⟨280,4977,6,true,true,60905⟩]⟩]

theorem match81 : passed cols frame78 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 278 3) :=
  (batch columns_checked frame78_checked match81).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,2,3,4,5]⟩,⟨62257,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60920,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62117,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 46,[⟨281,4980,6,true,true,60919⟩]⟩]

theorem match82 : passed cols frame79 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 281 1) :=
  (batch columns_checked frame79_checked match82).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62258,![0,1,2,3,5,4]⟩,⟨62259,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62118,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 50,[⟨282,4983,6,false,false,60926⟩]⟩,
   ⟨.face 54,[⟨283,4987,4,false,true,206589⟩,⟨284,4988,6,false,false,60926⟩]⟩,
   ⟨.face 63,[⟨285,4995,2,true,true,357⟩]⟩]

theorem match83 : passed cols frame80 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 282 4) :=
  (batch columns_checked frame80_checked match83).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60932,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62261,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 32,[⟨286,4996,1,false,false,194⟩]⟩,
   ⟨.face 33,[⟨287,4997,1,false,false,200⟩,⟨288,4998,6,true,true,60931⟩]⟩,
   ⟨.face 37,[⟨289,4999,1,false,false,224⟩,⟨290,5000,6,true,true,60931⟩]⟩,
   ⟨.face 43,[⟨291,5003,1,false,false,248⟩]⟩]

theorem match84 : passed cols frame81 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 286 6) :=
  (batch columns_checked frame81_checked match84).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60944,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62274,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62276,![0,1,2,3,4,5]⟩,⟨60966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60943,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 16,[⟨292,5006,1,true,true,98⟩]⟩,
   ⟨.face 54,[⟨293,5009,1,true,true,314⟩]⟩]

theorem match85 : passed cols frame82 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 292 2) :=
  (batch columns_checked frame82_checked match85).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,3,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62201,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62276,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60974,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62127,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62277,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60973,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 54,[⟨294,5014,6,false,false,60974⟩]⟩]

theorem match86 : passed cols frame83 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 294 1) :=
  (batch columns_checked frame83_checked match86).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60977,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61009,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62135,![0,2,3,4,5,1]⟩,⟨62209,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62257,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨60978,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61010,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 18,[⟨295,5017,5,false,false,114⟩]⟩]

theorem match87 : passed cols frame84 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 295 1) :=
  (batch columns_checked frame84_checked match87).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62210,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60979,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61016,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62136,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,3,4,5,2]⟩,⟨60980,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 22,[⟨296,5020,6,false,false,61016⟩]⟩,
   ⟨.face 34,[⟨297,5023,4,true,true,209⟩]⟩,
   ⟨.face 52,[⟨298,5026,4,false,true,605⟩,⟨299,5027,6,false,false,61016⟩]⟩,
   ⟨.face 60,[⟨300,5032,4,true,true,269⟩]⟩]

theorem match88 : passed cols frame85 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 296 5) :=
  (batch columns_checked frame85_checked match88).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62138,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61018,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61024,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61017,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61023,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 20,[⟨301,5037,2,false,false,99⟩]⟩,
   ⟨.face 23,[⟨302,5042,2,false,false,117⟩]⟩,
   ⟨.face 58,[⟨303,5046,2,false,false,351⟩,⟨304,5047,3,false,true,231869⟩]⟩,
   ⟨.face 63,[⟨305,5053,2,false,false,357⟩,⟨306,5054,3,false,false,231906⟩]⟩]

theorem match89 : passed cols frame86 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 301 6) :=
  (batch columns_checked frame86_checked match89).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62214,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60997,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62282,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61030,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62276,![0,1,3,4,5,2]⟩,⟨60998,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61029,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 22,[⟨307,5057,6,false,false,61030⟩]⟩,
   ⟨.face 48,[⟨308,5060,1,true,true,290⟩]⟩]

theorem match90 : passed cols frame87 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 307 2) :=
  (batch columns_checked frame87_checked match90).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,4,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62289,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61042,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62145,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62290,![0,1,2,3,4,5]⟩,⟨61041,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 7,[⟨309,5061,6,true,true,61041⟩]⟩]

theorem match91 : passed cols frame88 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 309 1) :=
  (batch columns_checked frame88_checked match91).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,4,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62220,![0,2,3,4,5,1]⟩,⟨62249,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62295,![0,1,2,4,5,3]⟩,⟨62296,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61060,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61059,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 60,[⟨310,5067,3,true,true,243128⟩]⟩,
   ⟨.face 62,[⟨311,5073,3,true,true,243156⟩]⟩]

theorem match92 : passed cols frame89 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 310 2) :=
  (batch columns_checked frame89_checked match92).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62156,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61076,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61075,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 10,[⟨312,5074,5,true,true,66⟩,⟨313,5075,6,false,false,61076⟩]⟩,
   ⟨.face 15,[⟨314,5076,6,false,false,61076⟩]⟩,
   ⟨.face 30,[⟨315,5079,5,true,true,186⟩]⟩,
   ⟨.face 58,[⟨316,5082,6,false,false,61076⟩]⟩]

theorem match93 : passed cols frame90 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 312 5) :=
  (batch columns_checked frame90_checked match93).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61080,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62158,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61079,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 34,[⟨317,5083,3,false,false,208⟩,⟨318,5084,6,true,true,61079⟩]⟩,
   ⟨.face 35,[⟨319,5085,3,false,false,214⟩]⟩,
   ⟨.face 39,[⟨320,5086,6,true,true,61079⟩]⟩]

theorem match94 : passed cols frame91 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 317 4) :=
  (batch columns_checked frame91_checked match94).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62302,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62159,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62258,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62291,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 63,[⟨321,5091,2,true,true,357⟩]⟩]

theorem match95 : passed cols frame92 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 321 1) :=
  (batch columns_checked frame92_checked match95).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62294,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61087,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61092,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61088,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61091,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 45,[⟨322,5092,6,true,true,61091⟩]⟩]

theorem match96 : passed cols frame93 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 322 1) :=
  (batch columns_checked frame93_checked match96).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,4,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61088,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61094,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61087,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61093,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 53,[⟨323,5096,1,true,true,252048⟩]⟩]

theorem match97 : passed cols frame94 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 323 1) :=
  (batch columns_checked frame94_checked match97).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover64, ``cover66, ``cover67, ``cover68, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumPacked1723_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1723

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame95 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62233,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62293,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61113,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,3,4,5]⟩,⟨61146,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61145,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 4,[⟨324,5101,1,true,true,26⟩]⟩,
   ⟨.face 38,[⟨325,5108,1,true,true,218⟩]⟩,
   ⟨.face 62,[⟨326,5111,6,false,false,61146⟩]⟩]

theorem match98 : passed cols frame95 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 324 3) :=
  (batch columns_checked frame95_checked match98).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61010,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61182,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62181,![0,2,3,4,5,1]⟩,⟨62240,![0,2,3,4,5,1]⟩,⟨61009,![0,2,3,4,5,1]⟩,⟨62300,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨61153,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61181,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 14,[⟨328,5118,6,true,true,61181⟩]⟩]

theorem match100 : passed cols frame96 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 328 1) :=
  (batch columns_checked frame96_checked match100).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60742,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨61160,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61186,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60741,![0,2,3,4,5,1]⟩,⟨62242,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62301,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61159,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61185,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 22,[⟨329,5121,6,true,true,61185⟩]⟩]

theorem match101 : passed cols frame97 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 329 1) :=
  (batch columns_checked frame97_checked match101).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61018,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61188,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62183,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61017,![0,2,3,4,5,1]⟩,⟨62302,![0,2,3,4,5,1]⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61187,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 63,[⟨330,5124,2,true,true,357⟩]⟩]

theorem match102 : passed cols frame98 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 330 1) :=
  (batch columns_checked frame98_checked match102).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61202,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61201,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 56,[⟨362,5158,6,false,false,61202⟩]⟩]

theorem match104 : passed cols frame100 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 362 1) :=
  (batch columns_checked frame100_checked match104).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨62065,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62318,![0,1,2,3,4,5]⟩,⟨61204,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62316,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61203,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 3,[⟨363,5159,6,false,false,61204⟩]⟩,
   ⟨.face 51,[⟨364,5162,4,true,true,215⟩]⟩]

theorem match105 : passed cols frame101 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 363 2) :=
  (batch columns_checked frame101_checked match105).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61210,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61209,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 0,[⟨365,5163,6,true,true,61209⟩]⟩,
   ⟨.face 40,[⟨366,5164,0,false,false,241⟩]⟩]

theorem match106 : passed cols frame102 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 365 2) :=
  (batch columns_checked frame102_checked match106).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62327,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61222,![0,1,2,3,4,5]⟩]
        else ![⟨62071,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62329,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61221,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 41,[⟨367,5167,6,true,true,61221⟩]⟩,
   ⟨.face 55,[⟨368,5172,4,false,false,239⟩]⟩]

theorem match107 : passed cols frame103 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 367 2) :=
  (batch columns_checked frame103_checked match107).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61244,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61243,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 0,[⟨369,5173,3,false,false,4⟩]⟩,
   ⟨.face 5,[⟨370,5174,6,true,true,61243⟩]⟩,
   ⟨.face 7,[⟨371,5177,6,true,true,61243⟩]⟩,
   ⟨.face 35,[⟨372,5180,3,false,false,214⟩]⟩,
   ⟨.face 36,[⟨373,5181,3,false,false,220⟩]⟩]

theorem match108 : passed cols frame104 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 369 5) :=
  (batch columns_checked frame104_checked match108).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61250,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61249,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 56,[⟨374,5182,6,false,false,61250⟩]⟩]

theorem match109 : passed cols frame105 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 374 1) :=
  (batch columns_checked frame105_checked match109).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61278,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61277,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 56,[⟨375,5183,6,true,true,61277⟩]⟩]

theorem match110 : passed cols frame106 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 375 1) :=
  (batch columns_checked frame106_checked match110).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,3,5,4]⟩,⟨62357,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61288,![0,1,2,3,4,5]⟩]
        else ![⟨62089,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62337,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62359,![0,1,2,3,4,5]⟩,⟨61287,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 21,[⟨376,5186,6,true,true,61287⟩]⟩,
   ⟨.face 57,[⟨377,5189,3,false,false,298⟩]⟩]

theorem match111 : passed cols frame107 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 376 2) :=
  (batch columns_checked frame107_checked match111).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62369,![0,1,2,4,5,3]⟩,⟨62371,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61328,![0,1,2,3,4,5]⟩]
        else ![⟨62101,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,3,4,5,2]⟩,⟨62344,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61327,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 29,[⟨378,5192,6,true,true,61327⟩]⟩]

theorem match112 : passed cols frame108 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 378 1) :=
  (batch columns_checked frame108_checked match112).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61316,![0,1,2,4,5,3]⟩,⟨62373,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61332,![0,1,2,3,4,5]⟩]
        else ![⟨62103,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62345,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61315,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61331,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 53,[⟨379,5195,6,true,true,61331⟩]⟩]

theorem match113 : passed cols frame109 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 379 1) :=
  (batch columns_checked frame109_checked match113).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61354,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62376,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61353,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 0,[⟨380,5196,0,true,true,1⟩,⟨381,5197,6,false,false,61354⟩]⟩,
   ⟨.face 2,[⟨382,5198,0,true,true,13⟩,⟨383,5199,6,false,false,61354⟩]⟩,
   ⟨.face 8,[⟨384,5200,0,true,true,49⟩,⟨385,5201,6,false,false,61354⟩]⟩,
   ⟨.face 10,[⟨386,5202,6,false,false,61354⟩]⟩,
   ⟨.face 16,[⟨387,5203,0,true,true,97⟩,⟨388,5204,6,false,false,61354⟩]⟩,
   ⟨.face 18,[⟨389,5205,0,true,true,109⟩,⟨390,5206,6,false,false,61354⟩]⟩,
   ⟨.face 24,[⟨391,5207,0,true,true,145⟩,⟨392,5208,6,false,false,61354⟩]⟩,
   ⟨.face 26,[⟨393,5209,0,true,true,157⟩,⟨394,5210,6,false,false,61354⟩]⟩,
   ⟨.face 32,[⟨395,5211,0,true,true,193⟩,⟨396,5212,6,false,false,61354⟩]⟩,
   ⟨.face 34,[⟨397,5213,0,true,true,205⟩,⟨398,5214,6,false,false,61354⟩]⟩,
   ⟨.face 40,[⟨399,5215,0,true,true,241⟩,⟨400,5216,6,false,false,61354⟩]⟩,
   ⟨.face 42,[⟨401,5217,0,true,true,253⟩,⟨402,5218,6,false,false,61354⟩]⟩,
   ⟨.face 48,[⟨403,5219,0,true,true,289⟩,⟨404,5220,6,false,false,61354⟩]⟩,
   ⟨.face 50,[⟨405,5221,0,true,true,301⟩,⟨406,5222,6,false,false,61354⟩]⟩,
   ⟨.face 58,[⟨407,5223,0,true,true,349⟩,⟨408,5224,6,false,false,61354⟩]⟩]

theorem match114 : passed cols frame110 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 380 29) :=
  (batch columns_checked frame110_checked match114).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,2,3,4,5]⟩,⟨61356,![0,1,2,3,4,5]⟩]
        else ![⟨62112,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61355,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 3,[⟨409,5225,2,false,true,405⟩,⟨410,5226,6,false,false,61356⟩]⟩,
   ⟨.face 9,[⟨411,5227,2,false,true,441⟩,⟨412,5228,6,false,false,61356⟩]⟩,
   ⟨.face 11,[⟨413,5229,2,false,true,453⟩,⟨414,5230,6,false,false,61356⟩]⟩,
   ⟨.face 17,[⟨415,5231,2,false,true,489⟩,⟨416,5232,6,false,false,61356⟩]⟩,
   ⟨.face 19,[⟨417,5233,2,false,true,501⟩,⟨418,5234,6,false,false,61356⟩]⟩,
   ⟨.face 25,[⟨419,5235,2,false,true,537⟩,⟨420,5236,6,false,false,61356⟩]⟩,
   ⟨.face 27,[⟨421,5237,2,false,true,549⟩,⟨422,5238,6,false,false,61356⟩]⟩,
   ⟨.face 63,[⟨423,5241,2,true,true,357⟩]⟩]

theorem match115 : passed cols frame111 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 409 15) :=
  (batch columns_checked frame111_checked match115).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61358,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62310,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,2,3,4,5]⟩,⟨61357,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 6,[⟨424,5242,6,true,true,61357⟩]⟩,
   ⟨.face 12,[⟨425,5243,6,true,true,61357⟩]⟩,
   ⟨.face 14,[⟨426,5244,0,true,false,469⟩,⟨427,5245,6,true,true,61357⟩]⟩,
   ⟨.face 20,[⟨428,5246,0,true,false,505⟩,⟨429,5247,6,true,true,61357⟩]⟩,
   ⟨.face 22,[⟨430,5248,0,true,false,517⟩,⟨431,5249,6,true,true,61357⟩]⟩,
   ⟨.face 28,[⟨432,5250,0,true,false,553⟩,⟨433,5251,6,true,true,61357⟩]⟩,
   ⟨.face 30,[⟨434,5252,6,true,true,61357⟩]⟩,
   ⟨.face 55,[⟨435,5255,6,true,true,61357⟩]⟩,
   ⟨.face 63,[⟨436,5258,0,false,false,373⟩]⟩]

theorem match116 : passed cols frame112 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 424 13) :=
  (batch columns_checked frame112_checked match116).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨62116,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61368,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62380,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62382,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61367,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 49,[⟨437,5259,2,true,false,681⟩,⟨438,5260,6,true,true,61367⟩]⟩,
   ⟨.face 63,[⟨439,5265,2,false,false,357⟩]⟩]

theorem match117 : passed cols frame113 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 437 3) :=
  (batch columns_checked frame113_checked match117).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62315,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62383,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62384,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61376,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61375,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 52,[⟨440,5266,0,false,true,697⟩,⟨441,5267,6,false,false,61376⟩]⟩,
   ⟨.face 63,[⟨442,5272,0,true,true,373⟩]⟩]

theorem match118 : passed cols frame114 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 440 3) :=
  (batch columns_checked frame114_checked match118).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨60581,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61380,![0,1,2,3,4,5]⟩]
        else ![⟨60582,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62316,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62386,![0,1,2,3,4,5]⟩,⟨61379,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 7,[⟨443,5273,4,true,false,431⟩,⟨444,5274,6,true,true,61379⟩]⟩,
   ⟨.face 15,[⟨445,5277,6,true,true,61379⟩]⟩,
   ⟨.face 63,[⟨446,5282,4,false,false,287⟩]⟩]

theorem match119 : passed cols frame115 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 443 4) :=
  (batch columns_checked frame115_checked match119).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨60599,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61410,![0,1,2,3,4,5]⟩]
        else ![⟨60600,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62327,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62397,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61409,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 63,[⟨447,5287,4,false,false,287⟩]⟩]

theorem match120 : passed cols frame116 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 447 1) :=
  (batch columns_checked frame116_checked match120).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61438,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62404,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61437,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 0,[⟨448,5288,3,true,true,4⟩]⟩,
   ⟨.face 4,[⟨449,5289,3,true,true,28⟩]⟩,
   ⟨.face 36,[⟨450,5290,3,true,true,220⟩]⟩,
   ⟨.face 39,[⟨451,5293,6,false,false,61438⟩]⟩]

theorem match121 : passed cols frame117 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 448 4) :=
  (batch columns_checked frame117_checked match121).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61472,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62412,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61471,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 0,[⟨452,5294,3,true,true,4⟩]⟩,
   ⟨.face 2,[⟨453,5297,6,false,false,61472⟩]⟩,
   ⟨.face 5,[⟨454,5298,3,true,true,34⟩]⟩,
   ⟨.face 6,[⟨455,5301,6,false,false,61472⟩]⟩,
   ⟨.face 34,[⟨456,5304,6,false,false,61472⟩]⟩,
   ⟨.face 36,[⟨457,5305,3,true,true,220⟩]⟩]

theorem match122 : passed cols frame118 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 452 6) :=
  (batch columns_checked frame118_checked match122).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨62154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62405,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61476,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62417,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61475,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 63,[⟨458,5310,2,false,false,357⟩]⟩]

theorem match123 : passed cols frame119 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 458 1) :=
  (batch columns_checked frame119_checked match123).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62350,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62418,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61492,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62408,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61491,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 63,[⟨459,5315,0,true,true,373⟩]⟩]

theorem match124 : passed cols frame120 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 459 1) :=
  (batch columns_checked frame120_checked match124).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨60673,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨61506,![0,1,2,3,4,5]⟩]
        else ![⟨60674,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61505,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 15,[⟨460,5318,6,false,false,61506⟩]⟩,
   ⟨.face 63,[⟨461,5323,4,true,true,287⟩]⟩]

theorem match125 : passed cols frame121 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 460 2) :=
  (batch columns_checked frame121_checked match125).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,5,8,10,11],
   fun i b => (if b then ![⟨62176,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62365,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨62430,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,2,3,4,5,1]⟩,⟨62409,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 21,[⟨462,5328,6,true,true,61531⟩]⟩,
   ⟨.face 53,[⟨463,5333,6,true,true,61531⟩]⟩]

theorem match126 : passed cols frame122 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 462 2) :=
  (batch columns_checked frame122_checked match126).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨60721,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62371,![0,2,3,4,5,1]⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨62415,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61550,![0,1,2,3,4,5]⟩]
        else ![⟨60722,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62432,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 25,[⟨464,5336,5,true,true,156⟩]⟩]

theorem match127 : passed cols frame123 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 464 1) :=
  (batch columns_checked frame123_checked match127).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨60723,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62426,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61552,![0,1,2,3,4,5]⟩]
        else ![⟨60724,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62433,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 63,[⟨465,5339,4,false,false,287⟩]⟩]

theorem match128 : passed cols frame124 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 465 1) :=
  (batch columns_checked frame124_checked match128).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover98, ``cover100, ``cover101, ``cover102, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover118, ``cover119, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame125 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨62180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,2,3,4,5,1]⟩,⟨62417,![0,2,3,4,5,1]⟩,⟨62428,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61556,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62434,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61555,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 63,[⟨466,5342,2,false,false,357⟩]⟩]

theorem match129 : passed cols frame125 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 466 1) :=
  (batch columns_checked frame125_checked match129).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62376,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62435,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61566,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,2,3,4,5,1]⟩,⟨62420,![0,2,3,4,5,1]⟩,⟨62431,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 63,[⟨467,5345,0,true,true,373⟩]⟩]

theorem match130 : passed cols frame126 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 467 1) :=
  (batch columns_checked frame126_checked match130).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨62204,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61644,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62325,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62468,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61643,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 43,[⟨468,5348,4,false,true,647⟩]⟩,
   ⟨.face 55,[⟨469,5351,6,true,true,61643⟩]⟩]

theorem match131 : passed cols frame127 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 468 2) :=
  (batch columns_checked frame127_checked match131).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62459,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61656,![0,1,2,3,4,5]⟩]
        else ![⟨62207,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62473,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 19,[⟨470,5354,6,true,true,61655⟩]⟩]

theorem match132 : passed cols frame128 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 470 1) :=
  (batch columns_checked frame128_checked match132).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 0,[⟨471,5355,0,true,true,1⟩,⟨472,5356,6,false,false,61670⟩]⟩,
   ⟨.face 2,[⟨473,5357,0,true,true,13⟩,⟨474,5358,6,false,false,61670⟩]⟩,
   ⟨.face 8,[⟨475,5359,6,false,false,61670⟩]⟩,
   ⟨.face 10,[⟨476,5360,0,true,true,61⟩,⟨477,5361,6,false,false,61670⟩]⟩,
   ⟨.face 16,[⟨478,5362,0,true,true,97⟩,⟨479,5363,6,false,false,61670⟩]⟩,
   ⟨.face 18,[⟨480,5364,0,true,true,109⟩,⟨481,5365,6,false,false,61670⟩]⟩,
   ⟨.face 24,[⟨482,5366,0,true,true,145⟩,⟨483,5367,6,false,false,61670⟩]⟩,
   ⟨.face 26,[⟨484,5368,0,true,true,157⟩,⟨485,5369,6,false,false,61670⟩]⟩,
   ⟨.face 32,[⟨486,5370,6,false,false,61670⟩]⟩,
   ⟨.face 34,[⟨487,5371,0,true,true,205⟩,⟨488,5372,6,false,false,61670⟩]⟩,
   ⟨.face 42,[⟨489,5373,6,false,false,61670⟩]⟩,
   ⟨.face 48,[⟨490,5374,6,false,false,61670⟩]⟩,
   ⟨.face 56,[⟨491,5375,0,true,true,337⟩,⟨492,5376,6,false,false,61670⟩]⟩,
   ⟨.face 58,[⟨493,5377,0,true,true,349⟩,⟨494,5378,6,false,false,61670⟩]⟩]

theorem match133 : passed cols frame129 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 471 24) :=
  (batch columns_checked frame129_checked match133).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![2,4,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61680,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62336,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62478,![0,1,2,3,4,5]⟩,⟨61679,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 2,[⟨495,5379,6,true,true,61679⟩]⟩,
   ⟨.face 7,[⟨496,5380,6,true,true,61679⟩]⟩,
   ⟨.face 47,[⟨497,5383,6,true,true,61679⟩]⟩]

theorem match134 : passed cols frame130 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 495 3) :=
  (batch columns_checked frame130_checked match134).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![2,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62480,![0,1,2,3,4,5]⟩,⟨61682,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62479,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61681,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 1,[⟨498,5384,6,false,false,61682⟩]⟩,
   ⟨.face 5,[⟨499,5385,1,true,true,32⟩,⟨500,5386,6,false,false,61682⟩]⟩,
   ⟨.face 13,[⟨501,5387,1,true,true,80⟩]⟩]

theorem match135 : passed cols frame131 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 498 4) :=
  (batch columns_checked frame131_checked match135).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62341,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62441,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61708,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61707,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 10,[⟨502,5388,6,false,false,61708⟩]⟩]

theorem match136 : passed cols frame132 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 502 1) :=
  (batch columns_checked frame132_checked match136).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62489,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62343,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 34,[⟨503,5389,3,false,false,208⟩,⟨504,5390,6,true,true,61711⟩]⟩,
   ⟨.face 38,[⟨505,5391,3,false,false,232⟩]⟩,
   ⟨.face 39,[⟨506,5392,6,true,true,61711⟩]⟩]

theorem match137 : passed cols frame133 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 503 4) :=
  (batch columns_checked frame133_checked match137).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61713,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62480,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61714,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 45,[⟨507,5393,6,false,false,61718⟩]⟩]

theorem match138 : passed cols frame134 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 507 1) :=
  (batch columns_checked frame134_checked match138).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![2,4,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62490,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62347,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,1,2,3,4,5]⟩,⟨61723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 30,[⟨508,5397,3,true,true,418712⟩]⟩]

theorem match139 : passed cols frame135 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 508 1) :=
  (batch columns_checked frame135_checked match139).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61730,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61729,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 0,[⟨509,5398,6,true,true,61729⟩]⟩,
   ⟨.face 2,[⟨510,5399,6,true,true,61729⟩]⟩,
   ⟨.face 10,[⟨511,5400,6,true,true,61729⟩]⟩,
   ⟨.face 16,[⟨512,5401,6,true,true,61729⟩]⟩,
   ⟨.face 18,[⟨513,5402,6,true,true,61729⟩]⟩,
   ⟨.face 26,[⟨514,5403,6,true,true,61729⟩]⟩,
   ⟨.face 32,[⟨515,5404,6,true,true,61729⟩]⟩,
   ⟨.face 34,[⟨516,5405,6,true,true,61729⟩]⟩,
   ⟨.face 48,[⟨517,5406,6,true,true,61729⟩]⟩,
   ⟨.face 50,[⟨518,5407,6,true,true,61729⟩]⟩,
   ⟨.face 56,[⟨519,5408,6,true,true,61729⟩]⟩,
   ⟨.face 58,[⟨520,5409,6,true,true,61729⟩]⟩]

theorem match140 : passed cols frame136 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 509 12) :=
  (batch columns_checked frame136_checked match140).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62457,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61760,![0,1,2,3,4,5]⟩]
        else ![⟨62226,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62479,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,1,2,3,4,5]⟩,⟨61759,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 59,[⟨521,5412,6,true,true,61759⟩]⟩]

theorem match141 : passed cols frame137 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 521 1) :=
  (batch columns_checked frame137_checked match141).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61315,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62496,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61798,![0,1,2,3,4,5]⟩]
        else ![⟨62239,![1,2,3,4,5,0]⟩,⟨61316,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62489,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61797,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 19,[⟨522,5415,6,true,true,61797⟩]⟩]

theorem match142 : passed cols frame138 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 522 1) :=
  (batch columns_checked frame138_checked match142).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![2,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62372,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61799,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61804,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62471,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62498,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61800,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61803,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 32,[⟨523,5420,6,true,true,61803⟩]⟩,
   ⟨.face 37,[⟨524,5425,6,true,true,61803⟩]⟩,
   ⟨.face 40,[⟨525,5429,1,true,true,441384⟩,⟨526,5430,6,true,true,61803⟩]⟩,
   ⟨.face 41,[⟨527,5433,6,true,true,61803⟩]⟩,
   ⟨.face 45,[⟨528,5435,1,true,true,441404⟩]⟩,
   ⟨.face 57,[⟨529,5439,4,false,false,441522⟩]⟩]

theorem match143 : passed cols frame139 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 523 7) :=
  (batch columns_checked frame139_checked match143).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![3,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62509,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61822,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62510,![0,1,2,3,4,5]⟩,⟨61821,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 0,[⟨530,5440,1,false,false,2⟩,⟨531,5441,6,true,true,61821⟩]⟩,
   ⟨.face 1,[⟨532,5442,1,false,false,8⟩]⟩,
   ⟨.face 4,[⟨533,5443,1,false,false,26⟩]⟩,
   ⟨.face 9,[⟨534,5444,1,false,false,56⟩]⟩,
   ⟨.face 12,[⟨535,5445,1,false,false,74⟩]⟩,
   ⟨.face 13,[⟨536,5446,6,true,true,61821⟩]⟩]

theorem match144 : passed cols frame140 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 530 7) :=
  (batch columns_checked frame140_checked match144).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62514,![0,1,2,3,4,5]⟩,⟨62515,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61838,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62379,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61837,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 23,[⟨537,5449,6,true,true,61837⟩]⟩]

theorem match145 : passed cols frame141 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 537 1) :=
  (batch columns_checked frame141_checked match145).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62516,![0,1,2,3,5,4]⟩,⟨62517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61844,![0,1,2,3,4,5]⟩]
        else ![⟨62252,![1,2,3,4,5,0]⟩,⟨62380,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62508,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61843,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 63,[⟨538,5454,2,true,true,357⟩]⟩]

theorem match146 : passed cols frame142 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 538 1) :=
  (batch columns_checked frame142_checked match146).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62520,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62519,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 32,[⟨539,5455,6,true,true,61849⟩]⟩]

theorem match147 : passed cols frame143 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 539 1) :=
  (batch columns_checked frame143_checked match147).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62448,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62522,![0,1,2,3,5,4]⟩,⟨62523,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61862,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62383,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62512,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61861,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 54,[⟨540,5458,6,false,false,61862⟩]⟩,
   ⟨.face 63,[⟨541,5463,0,true,true,373⟩]⟩]

theorem match148 : passed cols frame144 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 540 2) :=
  (batch columns_checked frame144_checked match148).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![3,5,6,8,10],
   fun i b => (if b then ![⟨60943,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62455,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62509,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62529,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62531,![0,1,2,3,4,5]⟩,⟨61886,![0,1,2,3,4,5]⟩]
        else ![⟨60944,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 63,[⟨542,5468,1,true,true,368⟩]⟩]

theorem match149 : passed cols frame145 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 542 1) :=
  (batch columns_checked frame145_checked match149).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨60979,![1,2,3,4,5,0]⟩,⟨62393,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62526,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61920,![0,1,2,3,4,5]⟩]
        else ![⟨60980,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62468,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62536,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 63,[⟨543,5471,4,false,false,287⟩]⟩]

theorem match150 : passed cols frame146 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 543 1) :=
  (batch columns_checked frame146_checked match150).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨60997,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62531,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61934,![0,1,2,3,4,5]⟩]
        else ![⟨60998,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62472,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62520,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62537,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 63,[⟨544,5474,1,false,false,368⟩]⟩]

theorem match151 : passed cols frame147 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 544 1) :=
  (batch columns_checked frame147_checked match151).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![4,5,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62538,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61950,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62402,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62539,![0,1,2,3,4,5]⟩,⟨61949,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 3,[⟨545,5475,6,true,true,61949⟩]⟩]

theorem match152 : passed cols frame148 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 545 1) :=
  (batch columns_checked frame148_checked match152).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![4,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62542,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61958,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62543,![0,1,2,3,4,5]⟩,⟨61957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 0,[⟨546,5476,6,true,true,61957⟩]⟩,
   ⟨.face 1,[⟨547,5477,6,true,true,61957⟩]⟩,
   ⟨.face 4,[⟨548,5478,6,true,true,61957⟩]⟩,
   ⟨.face 5,[⟨549,5479,6,true,true,61957⟩]⟩,
   ⟨.face 9,[⟨550,5480,6,true,true,61957⟩]⟩,
   ⟨.face 12,[⟨551,5481,6,true,true,61957⟩]⟩,
   ⟨.face 34,[⟨552,5484,1,false,false,194⟩]⟩,
   ⟨.face 38,[⟨553,5487,1,false,false,218⟩]⟩,
   ⟨.face 42,[⟨554,5490,1,false,false,242⟩]⟩,
   ⟨.face 43,[⟨555,5493,1,false,false,248⟩]⟩]

theorem match153 : passed cols frame149 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 546 10) :=
  (batch columns_checked frame149_checked match153).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![4,5,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62409,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62547,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61984,![0,1,2,3,4,5]⟩]
        else ![⟨62295,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62487,![1,2,3,4,5,0]⟩,⟨62513,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62548,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61983,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 60,[⟨556,5500,6,false,false,61984⟩]⟩,
   ⟨.face 62,[⟨557,5507,6,false,false,61984⟩]⟩]

theorem match154 : passed cols frame150 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 556 2) :=
  (batch columns_checked frame150_checked match154).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![4,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62549,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61988,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62410,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62514,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61987,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 10,[⟨558,5508,5,false,false,66⟩]⟩,
   ⟨.face 11,[⟨559,5509,6,true,true,61987⟩]⟩,
   ⟨.face 14,[⟨560,5510,6,true,true,61987⟩]⟩]

theorem match155 : passed cols frame151 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 558 3) :=
  (batch columns_checked frame151_checked match155).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62412,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62550,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 11,[⟨561,5513,3,true,true,22⟩]⟩,
   ⟨.face 34,[⟨562,5514,3,true,true,208⟩]⟩,
   ⟨.face 35,[⟨563,5515,3,true,true,214⟩,⟨564,5516,6,false,false,61992⟩]⟩,
   ⟨.face 38,[⟨565,5517,3,true,true,232⟩]⟩]

theorem match156 : passed cols frame152 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 561 5) :=
  (batch columns_checked frame152_checked match156).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨62298,![1,2,3,4,5,0]⟩,⟨62413,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62516,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62540,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62551,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 63,[⟨566,5520,2,false,false,357⟩]⟩]

theorem match157 : passed cols frame153 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 566 1) :=
  (batch columns_checked frame153_checked match157).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62418,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62522,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62546,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62012,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62491,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62552,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62011,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 55,[⟨567,5525,6,true,true,62011⟩]⟩,
   ⟨.face 63,[⟨568,5528,0,false,false,373⟩]⟩]

theorem match158 : passed cols frame154 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 567 2) :=
  (batch columns_checked frame154_checked match158).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![5,6,7,8,10],
   fun i b => (if b then ![⟨61099,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62024,![0,1,2,3,4,5]⟩]
        else ![⟨61100,![1,2,3,4,5,0]⟩,⟨62422,![1,2,3,4,5,0]⟩,⟨62494,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62538,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62553,![0,1,2,3,4,5]⟩,⟨62023,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 63,[⟨569,5531,3,false,false,334⟩]⟩]

theorem match159 : passed cols frame155 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 569 1) :=
  (batch columns_checked frame155_checked match159).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame156 : Frame :=
  ⟨![5,6,8,9,10],
   fun i b => (if b then ![⟨61113,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62529,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62034,![0,1,2,3,4,5]⟩]
        else ![⟨61114,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62497,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62542,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,1,2,3,4,5]⟩,⟨62033,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 63,[⟨570,5534,1,false,false,368⟩]⟩]

theorem match160 : passed cols frame156 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 570 1) :=
  (batch columns_checked frame156_checked match160).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨61153,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61913,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨61154,![1,2,3,4,5,0]⟩,⟨62432,![1,2,3,4,5,0]⟩,⟨62504,![1,2,3,4,5,0]⟩,⟨61914,![1,2,3,4,5,0]⟩,⟨62549,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 15,[⟨571,5537,6,true,true,62051⟩]⟩]

theorem match161 : passed cols frame157 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 571 1) :=
  (batch columns_checked frame157_checked match161).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨61159,![1,2,3,4,5,0]⟩,⟨61537,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62056,![0,1,2,3,4,5]⟩]
        else ![⟨61160,![1,2,3,4,5,0]⟩,⟨61538,![1,2,3,4,5,0]⟩,⟨62506,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62550,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62055,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 51,[⟨572,5540,6,true,true,62055⟩]⟩]

theorem match162 : passed cols frame158 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 572 1) :=
  (batch columns_checked frame158_checked match162).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover160, ``cover161, ``cover162] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section SumComplete1723
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1723_00
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1723_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1723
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
  (Covers.append (Covers.append (Covers.append (Covers.append cover144 cover145) (Covers.append cover146 (Covers.append cover147 cover148))) (Covers.append (Covers.append cover149 cover150) (Covers.append cover151 (Covers.append cover152 cover153)))) (Covers.append (Covers.append (Covers.append cover154 cover155) (Covers.append cover156 (Covers.append cover157 cover158))) (Covers.append (Covers.append cover159 cover160) (Covers.append cover161 (Covers.append cover162 cover163)))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append packet0_covered (Covers.append packet1_covered packet2_covered)) (Covers.append (Covers.append packet3_covered packet4_covered) (Covers.append packet5_covered packet6_covered)))

theorem complete : Covers (List.range 574) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1723

-- cert31 section MultiArith1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1723

/-! Interpret the four determinant blocks of the point 1723 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1723 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1723.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1723.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1723.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1723.bindings base B r
  have low' : Trace414.Low (MinorProducts1723.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1723.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1723.truth base B r,MinorProducts1723.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1723.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1723.sound prod
    (SumBatch1723.all SumBatch1723.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section MultiEnd1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1723

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1723
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x58ac11a14,0x580400004) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1723

-- cert31 section Point1723Section
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1723Keys
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1723

/-! Qualitative permanence for all 4 signed applications of point 1723.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1723Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1723Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1723.required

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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1723Section

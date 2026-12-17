import Maths.SixSpeciesClassification.Hybrid.NestedRefute1711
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

-- cert29 section MultiRefute1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1711 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section MultiPrefix1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4220
def cramer : Clauses := (raw.drop 4220).take 183
def walls : Clauses := (raw.drop 4403).take 108
def columns : Clauses := (raw.drop 4511).take 145
def incidence : Clauses := (raw.drop 4656).take 1594
def gains : Clauses := (raw.drop 6250).take 780
def ordered : Clauses := (raw.drop 7030).take 410
def connected : Clauses := (raw.drop 7440).take 1419
def saturation : Clauses := (raw.drop 8859).take 69
def portfolios : Clauses := raw.drop 8928
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 8929 ∧
    weak.length = 4220 ∧
    cramer.length = 183 ∧
    walls.length = 108 ∧
    columns.length = 145 ∧
    incidence.length = 1594 ∧
    gains.length = 780 ∧
    ordered.length = 410 ∧
    connected.length = 1419 ∧
    saturation.length = 69 ∧
    portfolios.length = 1 := by
  have total : raw.length = 8929 := by decide +kernel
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
  refine join 4220 h0 ?_
  refine join 183 h1 ?_
  rw [List.drop_drop]
  refine join 108 h2 ?_
  rw [List.drop_drop]
  refine join 145 h3 ?_
  rw [List.drop_drop]
  refine join 1594 h4 ?_
  rw [List.drop_drop]
  refine join 780 h5 ?_
  rw [List.drop_drop]
  refine join 410 h6 ?_
  rw [List.drop_drop]
  refine join 1419 h7 ?_
  rw [List.drop_drop]
  refine join 69 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section MultiGraph1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1711.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section MultiPortfolio1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioNestedResident
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1711 excludes subsets of the given
9-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1711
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioNestedResident.group .p1711))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioNestedResident.key .p1711) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioNestedResident.not_saturated .p1711 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioNestedResident.key .p1711) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioNestedResident.key .p1711) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1711

-- cert29 section MultiTrace1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1711

/-! One group of 9 faces at point 1711. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62587,523508,571391,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1622,2882,4142,1642,2902,4162,23322,24582,23362,24622,23382,24642,23402,24662,2002,3262,4522,41062,43582,44842,46102,23442,
    24702,47382,2042,3302,4562,41102,43622,46142,48662,2142,3402,4662,41202,43722,44982,46242,48762,2182,3442,4702,41242,43762,
    45022,46282,48802,23642,24902,47582,50102,56402,58922,2242,3502,4762,41302,43822,45082,46342,48862,61462,41322,43842,45102,46362,
    48882,61482,2462,3722,4982,41522,44042,45302,46562,49082,61682,363,1623,2883,4143,5403,6663,7923,9183,10443,11703,12963,
    14223,15483,16743,18003,19263,20523,21783,24303,341824,341825,341826,262444,262445,262446,183064,183065,183066,103684,103685,103686,24304,24305,
    24308,25563,26823,28083,29343,30603,31863,33123,34383,35643,36903,38163,39423,40683,41943,43203,44463,45723,46983,48243,49503,50763,
    52023,53283,54543,55803,57063,58323,59583,60843,62103,63363,64623,65883,67143,68403,69663,70923,72183,73443,74703,75963,77223,78483,
    369,383,1643,2903,4163,5423,6683,7943,9203,10463,11723,12983,14243,15503,16763,18023,19283,20543,21803,23063,25583,26843,
    28103,29363,30623,31883,33143,34403,35663,36923,38183,39443,40703,41963,43223,44483,45743,47003,48263,49523,50783,52043,53303,54563,
    55823,57083,58343,59603,60863,379644,379645,379646,300264,300265,300266,220884,220885,220886,141504,141505,141506,62124,62125,62127,63383,64643,
    65903,67163,68423,69683,70943,72203,73463,74723,75983,77243,78503,389,743,2003,3263,4523,5783,7043,8303,9563,10823,12083,
    13343,14603,15863,17123,18383,19643,20903,22163,23423,24683,25943,27203,28463,29723,30983,32243,33503,34763,36023,37283,38543,39803,
    41063,42323,43583,44843,46103,48623,49883,367404,367405,367406,288024,288025,288026,208644,208645,208646,129264,129265,129266,49884,49886,49887,
    51143,52403,53663,54923,56183,373704,373705,373706,294324,294325,294326,214944,214945,214946,135564,135565,135566,56184,56186,56187,57443,58703,
    376224,376225,376226,296844,296845,296846,217464,217465,217466,138084,138085,138086,58704,58706,58707,59963,61223,62483,63743,65003,66263,67523,
    68783,70043,71303,72563,73823,75083,76343,77603,78863,749,783,2043,3303,4563,5823,7083,8343,9603,10863,12123,13383,14643,
    15903,17163,18423,19683,20943,22203,23463,24723,25983,27243,28503,29763,31023,32283,33543,34803,36063,37323,38583,39843,41103,42363,
    43623,44883,46143,47403,48663,51183,52443,53703,54963,56223,57483,376264,376265,376266,296884,296885,296886,217504,217505,217506,138124,60003,
    61263,62523,63783,65043,66303,67563,68823,70083,71343,72603,73863,75123,76383,77643,78903,789,883,2143,3403,4663,5923,7183,
    8443,9703,10963,12223,13483,14743,16003,17263,18523,19783,21043,22303,23563,341084,341085,341086,261704,261705,261706,182324,182325,182326,
    102944,24823,26083,27343,28603,29863,31123,32383,33643,34903,36163,37423,38683,39943,41203,42463,43723,44983,46243,47503,48763,50023,
    51283,52543,53803,55063,57583,58843,376364,376365,376366,296984,296985,296986,217604,217605,217606,138224,60103,61363,62623,63883,381404,381405,
    381406,302024,302025,302026,222644,222645,222646,143264,143265,143266,63884,65143,66403,67663,68923,70183,71443,72703,73963,75223,76483,394004,
    394005,394006,314624,314625,314626,235244,235245,235246,155864,77743,79003,889,923,2183,3443,4703,5963,7223,8483,9743,11003,12263,
    13523,14783,16043,17303,18563,19823,21083,22343,23603,341124,341125,341126,261744,261745,261746,182364,182365,182366,102984,24863,26123,27383,
    28643,29903,31163,32423,33683,34943,36203,37463,38723,39983,41243,42503,43763,45023,46283,47543,48803,50063,51323,52583,53843,55103,
    56363,57623,60143,61403,62663,63923,381444,381445,381446,302064,302065,302066,222684,222685,222686,143304,143305,143306,63924,63925,63928,65183,
    66443,67703,68963,70223,71483,72743,74003,75263,76523,77783,79043,929,983,2243,3503,4763,6023,7283,8543,9803,11063,12323,
    13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,28703,29963,31223,32483,33743,35003,36263,37523,38783,40043,
    41303,42563,43823,45083,46343,47603,365124,365125,365126,285744,285745,285746,206364,206365,206366,126984,126985,126986,47604,47605,47606,47607,
    47608,48863,50123,51383,52643,53903,55163,56423,57683,58943,60203,61463,63983,65243,66503,67763,69023,70283,71543,72803,74063,75323,
    76583,77843,79103,989,1003,2263,3523,4783,6043,7303,8563,9823,11083,12343,13603,14863,16123,17383,18643,19903,21163,22423,
    23683,24943,26203,27463,28723,29983,31243,32503,33763,35023,36283,37543,38803,40063,41323,42583,43843,45103,46363,47623,48883,50143,
    51403,52663,53923,55183,56443,57703,58963,60223,61483,380264,380265,380266,300884,300885,300886,221504,221505,221506,142124,142125,142126,62744,
    62745,62747,62748,65263,66523,67783,69043,70303,71563,72823,74083,75343,76603,77863,79123,1009,1203,2463,3723,4983,6243,7503,
    8763,10023,11283,12543,13803,15063,16323,17583,18843,20103,21363,22623,23883,341404,341405,341406,262024,262025,262026,182644,182645,182646,
    103264,25143,26403,27663,28923,30183,31443,32703,33963,35223,36483,37743,39003,40263,41523,42783,44043,45303,46563,47823,49083,50343,
    51603,52863,54123,55383,56643,57903,59163,60423,61683,62943,64203,381724,381725,381726,302344,302345,302346,222964,222965,222966,143584,143585,
    143586,64204,64205,64208,65463,66723,67983,69243,70503,71763,73023,74283,75543,78063,79323,1209,33,2553,3813,5073,6333,7593,
    8853,10113,11373,12633,13893,15153,16413,17673,18933,20193,21453,22713,23973,25233,26493,27753,29013,30273,31533,32793,34053,35313,
    36573,37833,39093,40353,41613,42873,44133,45393,46653,47913,49173,50433,51693,52953,54213,55473,56733,57993,59253,60513,61773,63033,
    64293,65553,66813,68073,69333,70593,71853,73113,74373,75633,76893,78153,39,53,1313,3833,5093,6353,7613,8873,10133,11393,
    12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,29033,30293,31553,32813,34073,35333,36593,37853,39113,
    40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,56753,58013,59273,60533,61793,63053,64313,65573,66833,
    68093,69353,70613,71873,73133,74393,75653,76913,78173,59,73,1333,2593,5113,6373,7633,8893,10153,11413,12673,13933,15193,
    16453,17713,18973,20233,21493,22753,24013,25273,26533,27793,29053,30313,31573,32833,34093,35353,36613,37873,39133,40393,41653,42913,
    44173,45433,46693,47953,49213,50473,51733,52993,54253,55513,56773,58033,59293,60553,61813,63073,64333,65593,66853,68113,69373,70633,
    71893,73153,74413,75673,76933,78193,79,653,1913,3173,4433,5693,6953,8213,9473,10733,11993,13253,14513,15773,17033,18293,
    19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,33413,34673,35933,37193,38453,39713,42233,43493,44753,46013,47273,
    48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,62393,63653,64913,66173,67433,68693,69953,71213,72473,73733,74993,
    76253,77513,78773,659,693,1953,3213,4473,5733,6993,8253,9513,10773,12033,13293,14553,15813,17073,18333,19593,20853,22113,
    23373,24633,25893,27153,28413,29673,30933,32193,33453,34713,35973,37233,38493,39753,41013,42273,44793,46053,47313,48573,49833,51093,
    52353,53613,54873,56133,57393,58653,59913,61173,62433,63693,64953,66213,67473,68733,69993,71253,72513,73773,75033,76293,77553,78813,
    699,713,1973,3233,4493,5753,7013,8273,9533,10793,12053,13313,14573,15833,17093,18353,19613,20873,22133,23393,24653,25913,
    27173,28433,29693,30953,32213,33473,34733,35993,37253,38513,39773,41033,42293,43553,46073,47333,48593,49853,51113,52373,53633,54893,
    56153,57413,58673,59933,61193,62453,63713,64973,66233,67493,68753,70013,71273,72533,73793,75053,76313,77573,78833,719,733,1993,
    3253,4513,5773,7033,8293,9553,10813,12073,13333,14593,15853,17113,18373,19633,20893,22153,23413,24673,25933,27193,28453,29713,
    30973,32233,33493,34753,36013,37273,38533,39793,41053,42313,43573,44833,47353,48613,49873,51133,52393,53653,54913,56173,57433,58693,
    59953,61213,62473,63733,64993,66253,67513,68773,70033,71293,72553,73813,75073,76333,77593,78853,739,773,2033,3293,4553,5813,
    7073,8333,9593,10853,12113,13373,14633,15893,17153,18413,19673,20933,22193,23453,24713,25973,27233,28493,29753,31013,32273,33533,
    34793,36053,37313,38573,39833,41093,42353,43613,44873,46133,47393,49913,51173,52433,53693,54953,56213,57473,58733,59993,61253,62513,
    63773,65033,66293,67553,68813,70073,71333,72593,73853,75113,76373,77633,78893,779,973,2233,3493,4753,6013,7273,8533,9793,
    11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,23653,24913,26173,27433,28693,29953,31213,32473,33733,34993,36253,37513,
    38773,40033,41293,42553,43813,45073,46333,47593,48853,50113,51373,52633,53893,55153,56413,57673,58933,60193,62713,63973,65233,66493,
    67753,69013,70273,71533,72793,74053,75313,76573,77833,79093,979 ]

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

theorem portfolio_checked : MultiPortfolio1711.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x563d28460,0x63920000) t arithmetic) :
    WallInput.Required (0x563d28460,0x63920000) :=
  MultiPortfolio1711.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section MultiCramer1711
-- Generated by generate.py from the portfolio core at 1711 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1711
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x563d28460,0x63920000)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x9244c6489e0d91d535482e7c8c2ad842841f92abc2490509923c3148957891cca04825e7915d0f47b65692a32d48fc7492339c488ce391c40b481d5291547a47adc190e4e9473e30929a9848f3df922b0748844e91bb764814bd914be547a52c90dc5447359b92920348eb4a922272487bb991b2e1480c28914350479c9790642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c4803938bffef425936913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x924e0448a74b92b500490e4792456f489eb691d5de482f258c2b814284c88681243cda6b92ac6b4905b2923cda48962191cd49482690915db847b6ff805ea136b7e892a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd4736449292ac48ebf392231b487c6291b38a480cd19143f9479d408044e2369e299064d746be1e8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e
        else
          if p < 3 then
            0x92c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092ae664907ad91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd49070491ce9b4827e2915f0a47b85192c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92a47f48fdc691c55d481ea49155cc47af13929bea48f53191bcc848160f914d3747a67e92c62a491f7192bd954916dc
          else
            0x92457c489ec391d5eb482f3292ac784905bf923ce748962e91cd5648269d8c22f9427c40915dc547b70c92a3e348fd2a923452488d9991c4c1481e0890e59f473ee6929b4e48f495922bbd48850491bc2c48157390dd0a4736519292b948ec00922328487c6f91b397480cde914406479d4d90d475472dbc9064e446be2b8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a91d8824831c9
      else
        if p < 6 then
          if p < 5 then
            0x92bef449183b924f6348a8aa92b65f490fa69246ce48a01591d73d48308492adca490711923e3948978091cea84827ef915f1747b85e92c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b59234fb488e4291c56a481eb19155d947af2090e648473f8f922c664885ad91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a7588ca3b442fcfb92b50d490e54
          else
            0x923508488e4f91c577481ebe9155e647af2d90e655473f9c929c0448f54b922c734885ba91bce2481629914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d68c2e3242877992c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be91d7e648312d92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d0
        else
          if p < 7 then
            0x92bfaa4918f192501948a96092b71549105c92478448a0cb91d7f348313a92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7991d6a1482fe88681e73cdb2e92ad2e490675923d9d4896e491ce0c482753915e7b47b7c2805f6436b8ab92a49948fde0
          else
            0x92c84c49219392bfb74918fe92502648a96d92b72249106992479148a0d891d80048314792ae8d4907d491cf6b4828b2915fda47b92192c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa0992b7be49110592482d48a17491d89c4831e38c2e3f4287868683e23cdd2992c83f492186
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a18191d8a94831f0
          else
            0x92ac794905c0923ce848962f8c928b42ebd291cd5748269e8c22fa427c4186789d3cd1e4915dc647b70d86090c3c625392a3e448fd2b923453488d9a91c4c2481e098c1a654273ac91553147ae7890e5a0473ee78590e63bea2d929b4f48f496922bbe48850591bc2d48157490dd0b4736528588513be198906d7a46c6c19292ba48ec01922329487c708c78cc42d21391b398480cdf914407479d4e90d476472dbd9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c
        else
          if p < 11 then
            0x91568347afca90e6f247403992c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe924626489f6d8c9bc942f51091d695482fdc92ad22490669923d914896d891ce00482747915e6f47b7b692a48d48fdd49234fc488e4391c56b481eb29155da47af2190e649473f90929bf848f53f922c674885ae91bcd648161d914d4547a68c90ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec491d5ec482f33
          else
            0x8c9dc442f70b91d8904831d78c2e3342877a8683d63cdd1d92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e8c2d8a4286d192ae744907bb923ee348982a91cf52482899867a983cd3df915fc147b908860b073c644e92c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a01691d73e48308592adcb490712923e3a48978191cea94827f08679ef3cd336915f1847b85f860a5e3c63a592a53648fe7d9235a5488eec91c614481f5b
      else
        if p < 14 then
          if p < 13 then
            0x8c9bd642f51d91d6a2482fe98c2c4542858c8681e83cdb2f92ad2f490676923d9e4896e591ce0d482754915e7c47b7c3805f6536b8ac92a49a48fde1923509488e5091c578481ebf9155e747af2e8056d036b01790e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a168
          else
            0x92ae814907c8923ef04898378c949342edda91cf5f4828a6867aa53cd3ec915fce47b915860b143c645b8060b736b9fe92c7974920de92bf02491849924f7148a8b892b66d490fb49246dc48a02391d74b48309292add849071f923e4748978e8c93ea42ed3191ceb64827fd8679fc3cd343915f2547b86c860a6b3c63b292a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f8ca46b42fdb292b5c4490f0b924633489f7a
        else
          if p < 15 then
            0x92b67a490fc19246e948a03091d75848309f92ade549072c91cec348280a915f3247b87992a55048fe9791c62e481f7591569d47afe492ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71891d89d4831e48c2e404287878683e33cdd2a92c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b8c2d974286de86833a3cdc81
          else
            0x92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e291cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c8f649223d92c0614919a89250d048aa1792b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d80148314892ae8e4907d591cf6c4828b3915fdb47b92292c7a44920eb92bf0f491856924f7e48a8c5
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c8c9df842f73f91d8c448320b86840a3cdd5192ca5549239c92c9ac4922f392c117491a5e92518648aacd92c90349224a92c06e4919b59250dd48aa248ca68042ffc792b7d949112092484848a18f8c9deb42f73291d8b74831fe8683fd3cdd44
          else
            0x91cf604828a78c2503427e4a915fcf47b91692c7984920df92bf0349184a924f7248a8b992add9490720923e4848978f91ceb74827fe92a54448fe8b9235b3488efa91c622481f6990e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b92ad30490677923d9f4896e68c934242ec8991ce0e482755915e7d47b7c492a49b48fde292350a488e5191c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc90ddc2473709906e3146c778
        else
          if p < 19 then
            0x92bf10491857924f7f48a8c692b67b490fc29246ea48a03192ade649072d923e5548979c91cec448280b915f3347b87a9235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab492c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a17691d89e4831e592c84149218892bfac4918f392501b48a9628ca5be42ff0592b71749105e92478648a0cd91d7f548313c92ae824907c9923ef1489838
          else
            0x92bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c1915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a1838c9ddf42f72691d8ab4831f292c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6923efe48984591cf6d4828b4915fdc47b92392c7a54920ec
      else
        if p < 22 then
          if p < 21 then
            0x91c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c8c2e684287af92ca5649239d92c9ad4922f492c118491a5f92518748aace92c90449224b92c06f4919b69250de48aa2592b7da49112192484948a19091d8b84831ff92c85b4921a2
          else
            0x92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a1848c9de042f72791d8ac4831f38c2e4f4287968683f23cdd3992c84f49219692bfba49190192502948a97092b72549106c92479448a0db91d80348314a8683493cdc9092ae904907d7923eff48984691cf6e4828b5915fdd47b9248060c636ba0d92c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a03292ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f08
        else
          if p < 23 then
            0x9250ec48aa3392b7e849112f92485748a19e91d8c648320d8c2e694287b086840c3cdd5392ca5749239e92c9ae4922f592c119491a6092518848aacf92c90549224c92c0704919b79250df48aa2692b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e891d81048315792ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f
          else
            0x92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e591cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c91249225992c07d4919c4
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb92ca664923ad92c9bd49230492c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e
          else
            0x4262743cb8173c48868aba7a35bf073014aa40a4307ef62f8c9a693cd9c2427b8a3cd12d8bb2b2860855805df84272f5866f518baa1d3c59078055637fe5d23094bc8c111941facf85f72b36a6153636847a32e0865e2741f23a3c47dd369d807f6517301401794b2986559241e9a585e6013694eb8b20cd8576707fcc137a21b68ab13c3b60267f5c827407c8409af235463829f17e3a810434d6a72f2c4a6d7e4992ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d
        else
          if p < 27 then
            0x8590e5363fcf8c81603cc0b98b32ad7fddf38c78cb3cb8243c4893857fbb7fd55e7a2b0185102a7411133af9e042ff928c9db68c2e258683c88ca5a242f6548c2d7c3cdc668c24e7420e9d80609c42fe408c9c6442861a427d858bb4ad36b93a8ca45042f5023cdb148c1b004204b68056b5426bb28ba2da8ca3a78c927d8c22ec86788f8bb35b8608fe42e32f8c1a573cc9418baac63c59b080560c8b3b35363fc23095658c8153426b0986676541fb7836a6be418be77fdde67a338942d205
          else
            0x8c9c7e3cdbd78c93e9427d9f8679fb420e0e36b9548ca46a8c9bd542ec87427cf63cd2993c630842e3f23cca043c5a7341953f7fe73e7a3ce18c821686682885f8978b33633637f042f70a8683d58ca5af42f66186832c427e3b867a978bb5633c644d8060a942fe4d8c9c713cdbca8c244b420e01860a5d36b94742fda48c9bc83cdb21867945420d583c62fb36b89e8670b03c5a663640787a3cd43cc16285f88a308d868c9b1f3cda7886789c420caf86090b36b7f542e33c867007419489
      else
        if p < 30 then
          if p < 29 then
            0x8baad43c59be80561a41948a363fd030957342daa88c11d08667738b32ae7fddf4411c6435c7aa2a72f08c093b865ede8b99aa85ef4d8b2a19857fbc7fd55f7a2b023b697235bf153014b87411148a4af784a09a29faca43007c42ffd38c9df74287ad8684098ca7288ca67f42f7318c2e598ca71b42ffb98c9ddd8683ef42ff108c9d348683468c250e420ec48060c38ca52042f5d23cdbe4427dac8bb4d442ffac42ff0342f66e86833942edd98c25013cd3eb8bb5703c645a8060b68ca513
          else
            0x3cd29a420d663c63098c8aac8c1b1b8670be86012d4195407fe73f7a3ce242db5e426bcd3cc17041fc3c3c51df8b33643637f1308d94411d1a7f6f198c9d1b3cdc74427e3c8bb5648060aa8ca50742f5b98c2ce18682848c244c420e0236b9484274fe8bac263c5b1080576c7fe7db3096c58c2c388681db8c23a3867946420d593c62fc36b89f3cc9f88bab7d8601208056c33640797a3cd58c127986681c41fc2f3c51d27fde9d308d8779c4af42f4678c2b8f868132420cb036b7f63cc94f
        else
          if p < 31 then
            0x8ca46c8c9bd7427cf83cd29b420d673c630a42e3f48670bf86012e3beae436408730962a8c82188b33658589083b72be4287ae4300708c2e5a42ff1e8c9d424286f8427e638bb58b36ba1842ffba8c9dde8c2e4d8683f08ca5ca42f67c3cdc8e8c250f420ec58060c442fe688c9c8c8c2cfb86829e427dad8bb4d536b9628c1bd14205878ca5bd8c25028bb57142fe5b42f5c68c2cee868291427da0420e0f36b95542e49c8c1bc43ccaae8bac338057798b3ca236412f3096d242ec88427cf7
          else
            if p < 32 then
              0x3c646a42fe6a42f5d58c93f98c2468867a0b8bb4d7860a7a42e4ab3ccabd3c5b2c4195f87fe7f78c9df93cdd528ca72a8ca68142f7338c2e5b8683fe42ff1f8c9d433cdc9c8c251d420ed3860b2f36ba198ca71d8c2e4e8683f142ff128c9d363cdc8f867ab3420ec63c646936ba0c8ca52242f5d4427dae3cd3518bb4d6860a798671753c5b2b7a3d998ca71042f7198c2e418683e48c9d293cdc82867aa6420eb9860b1536b9ff8ca5158c93eb427da13cd34442e49d8671684195ea364130
            else
              0x8ca74743008142ffd88c9dfc4287b24300808ca69042f7423cdd548ca72c42ffca8c9dee8c2e5d8684008ca5da42f68c3cdc9e427e668bb58e8ca68f8ca72b42ffc942f7348c2e5c8683ff8ca5d98c9d443cdc9d8c94af427e65867ac1420ed436ba1a8ca5cc8c9d3742ede9427e583cd3fb

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62586 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62586 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1711

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1711 (table)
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

theorem cramer_checked : cramer.length = 183 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section WallGroup1711
-- Generated by generate.py from 1711 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1711

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1711
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1711 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4404 through 4411.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,5],true,4), ⟨60504,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60504,false)]⟩,
   ⟨15,[(848,false),(60504,false)]⟩,
   ⟨34,[(867,false),(60504,false)]⟩,
   ⟨36,[(869,false),(60504,false)]⟩,
   ⟨37,[(870,false),(60504,false)]⟩,
   ⟨44,[(877,false),(60504,false)]⟩,
   ⟨45,[(878,false),(60504,false)]⟩,
   ⟨46,[(879,false),(60504,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4412 through 4442.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60519,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨1,[(834,false),(60519,false)]⟩,
   ⟨2,[(835,false),(60519,false)]⟩,
   ⟨3,[(836,false),(60519,false)]⟩,
   ⟨4,[(837,false),(60519,false)]⟩,
   ⟨5,[(838,false),(60519,false)]⟩,
   ⟨6,[(839,false),(60519,false)]⟩,
   ⟨7,[(840,false),(60519,false)]⟩,
   ⟨16,[(849,false),(60519,false)]⟩,
   ⟨17,[(850,false),(60519,false)]⟩,
   ⟨18,[(851,false),(60519,false)]⟩,
   ⟨19,[(852,false),(60519,false)]⟩,
   ⟨20,[(853,false),(60519,false)]⟩,
   ⟨21,[(854,false),(60519,false)]⟩,
   ⟨22,[(855,false),(60519,false)]⟩,
   ⟨23,[(856,false),(60519,false)]⟩,
   ⟨32,[(865,false),(60519,false)]⟩,
   ⟨33,[(866,false),(60519,false)]⟩,
   ⟨34,[(867,false),(60519,false)]⟩,
   ⟨35,[(868,false),(60519,false)]⟩,
   ⟨36,[(869,false),(60519,false)]⟩,
   ⟨37,[(870,false),(60519,false)]⟩,
   ⟨38,[(871,false),(60519,false)]⟩,
   ⟨39,[(872,false),(60519,false)]⟩,
   ⟨48,[(881,false),(60519,false)]⟩,
   ⟨49,[(882,false),(60519,false)]⟩,
   ⟨50,[(883,false),(60519,false)]⟩,
   ⟨51,[(884,false),(60519,false)]⟩,
   ⟨52,[(885,false),(60519,false)]⟩,
   ⟨53,[(886,false),(60519,false)]⟩,
   ⟨54,[(887,false),(60519,false)]⟩,
   ⟨55,[(888,false),(60519,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4443 through 4443.
def bundle2 : Bundle :=
  ⟨(![0,1,2,4,11],false,3), ⟨60529,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨37,[(870,false),(60529,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4444 through 4446.
def bundle3 : Bundle :=
  ⟨(![0,1,3,5,8],true,4), ⟨60590,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨6,[(839,false),(60590,false)]⟩,
   ⟨7,[(840,false),(60590,false)]⟩,
   ⟨38,[(871,false),(60590,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4447 through 4448.
def bundle4 : Bundle :=
  ⟨(![0,1,3,5,11],false,4), ⟨60595,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨37,[(870,false),(60595,false),(62158,false)]⟩,
   ⟨44,[(877,false),(60595,false),(62158,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4449 through 4458.
def bundle5 : Bundle :=
  ⟨(![0,1,4,5,9],true,2), ⟨60636,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨9,[(842,false),(60636,false)]⟩,
   ⟨24,[(857,false),(60636,false)]⟩,
   ⟨25,[(858,false),(60636,false)]⟩,
   ⟨26,[(859,false),(60636,false)]⟩,
   ⟨27,[(860,false),(60636,false)]⟩,
   ⟨40,[(873,false),(60636,false)]⟩,
   ⟨41,[(874,false),(60636,false)]⟩,
   ⟨56,[(889,false),(60636,false)]⟩,
   ⟨57,[(890,false),(60636,false)]⟩,
   ⟨58,[(891,false),(60636,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4459 through 4461.
def bundle6 : Bundle :=
  ⟨(![0,1,5,8,11],false,4), ⟨60667,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,3,4,5,2]⟩,⟨62170,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨44,[(877,false),(60667,false),(62189,false)]⟩,
   ⟨45,[(878,false),(60667,false),(62189,false)]⟩,
   ⟨46,[(879,false),(60667,false),(62189,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4462 through 4467.
def bundle7 : Bundle :=
  ⟨(![0,1,5,9,10],true,2), ⟨60670,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨9,[(842,false),(60670,false)]⟩,
   ⟨10,[(843,false),(60670,false)]⟩,
   ⟨11,[(844,false),(60670,false)]⟩,
   ⟨25,[(858,false),(60670,false)]⟩,
   ⟨40,[(873,false),(60670,false)]⟩,
   ⟨41,[(874,false),(60670,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4468 through 4468.
def bundle8 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60713,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,2,3,4,5]⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨53,[(886,false),(60713,false),(62214,true)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4469 through 4476.
def bundle9 : Bundle :=
  ⟨(![0,2,5,7,10],true,3), ⟨60808,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨7,[(840,false),(60808,false)]⟩,
   ⟨23,[(856,false),(60808,false)]⟩,
   ⟨34,[(867,false),(60808,false)]⟩,
   ⟨35,[(868,false),(60808,false)]⟩,
   ⟨48,[(881,false),(60808,false)]⟩,
   ⟨49,[(882,false),(60808,false)]⟩,
   ⟨50,[(883,false),(60808,false)]⟩,
   ⟨51,[(884,false),(60808,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4477 through 4481.
def bundle10 : Bundle :=
  ⟨(![0,4,5,7,9],true,2), ⟨60980,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨8,[(841,false),(60980,false)]⟩,
   ⟨11,[(844,false),(60980,false)]⟩,
   ⟨26,[(859,false),(60980,false)]⟩,
   ⟨27,[(860,false),(60980,false)]⟩,
   ⟨42,[(875,false),(60980,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4482 through 4487.
def bundle11 : Bundle :=
  ⟨(![0,5,7,9,10],false,2), ⟨61039,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨10,[(843,false),(61039,false)]⟩,
   ⟨11,[(844,false),(61039,false)]⟩,
   ⟨27,[(860,false),(61039,false)]⟩,
   ⟨42,[(875,false),(61039,false)]⟩,
   ⟨56,[(889,false),(61039,false)]⟩,
   ⟨58,[(891,false),(61039,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4488 through 4489.
def bundle12 : Bundle :=
  ⟨(![1,2,3,5,6],true,4), ⟨61100,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨32,[(865,false),(61100,false)]⟩,
   ⟨33,[(866,false),(61100,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4490 through 4490.
def bundle13 : Bundle :=
  ⟨(![1,2,4,5,6],false,3), ⟨61155,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨37,[(870,false),(61155,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4491 through 4501.
def bundle14 : Bundle :=
  ⟨(![1,2,6,10,11],false,3), ⟨61259,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨1,[(834,false),(61259,false)]⟩,
   ⟨17,[(850,false),(61259,false)]⟩,
   ⟨18,[(851,false),(61259,false)]⟩,
   ⟨33,[(866,false),(61259,false)]⟩,
   ⟨34,[(867,false),(61259,false)]⟩,
   ⟨35,[(868,false),(61259,false)]⟩,
   ⟨36,[(869,false),(61259,false)]⟩,
   ⟨37,[(870,false),(61259,false)]⟩,
   ⟨38,[(871,false),(61259,false)]⟩,
   ⟨51,[(884,false),(61259,false)]⟩,
   ⟨52,[(885,false),(61259,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4502 through 4502.
def bundle15 : Bundle :=
  ⟨(![1,3,5,6,11],true,4), ⟨61354,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62345,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨37,[(870,false),(61354,false),(62402,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4503 through 4506.
def bundle16 : Bundle :=
  ⟨(![1,5,6,9,10],true,2), ⟨61520,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨11,[(844,false),(61520,false)]⟩,
   ⟨27,[(860,false),(61520,false)]⟩,
   ⟨40,[(873,false),(61520,false)]⟩,
   ⟨56,[(889,false),(61520,false)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4507 through 4509.
def bundle17 : Bundle :=
  ⟨(![2,3,4,5,6],false,1), ⟨61589,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,2,3,4,5]⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨37,[(870,false),(61589,false),(62469,true)]⟩,
   ⟨49,[(882,false),(61589,false),(62469,true)]⟩,
   ⟨53,[(886,false),(61589,false),(62469,true)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4510 through 4510.
def bundle18 : Bundle :=
  ⟨(![4,5,8,9,10],false,1), ⟨62029,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62446,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62306,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨45,[(878,false),(62029,false),(62446,false)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4511 through 4511.
def bundle19 : Bundle :=
  ⟨(![5,6,8,9,10],false,1), ⟨62081,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62526,![1,2,3,4,5,0]⟩,⟨62559,![1,2,3,4,5,0]⟩,⟨62570,![1,2,3,4,5,0]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62585,![0,1,2,3,4,5]⟩]⟩

def rows19 : List Row :=
  [⟨60,[(893,false),(62081,false),(62585,true)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17, ``decoded18, ``decoded19] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1711

-- cert29 section WallGroups1711
-- Generated by generate.py from 1711 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1711

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1711
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1711 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17) ++ rows18) ++ rows19)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1711.free] at h
  exact active s h

theorem rows_length : rows.length = 108 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1711

-- cert29 section MinorProducts1711
-- Generated by generate.py from 1711 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,061 product atoms used by the optional
point-1711 core. A second packed table selects 1,071 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1711
open Maths.Counterexample
open MinorDictionary1711 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 124823 then
    if x < 93457 then
      if x < 80828 then
        if x < 71757 then
          0xf2a0ee0110ac60000ee0210ac50000ede510a1af2a5ede610a190000ed5410a16f2ceed5310a15f306eccc109a60000eccb109a5f306eccb109a40000ed3c0ffe7f2a0ed3b0ffe40000ed3c0ffdef29fed3b0ffddf2a5ed2a0fea70000ed290fea4f2a5f3060fe91f2a2ecfb0fdaa0000ecfc0fda90000ecb40f96bf2a2ecb30f9680000ecb40f952f29fecb30f951f2a2ecae0f89a0000ecad0f8990000ec9e0f76ef2a5ec9d0f76d0000ec570f76af2ceec580f7690000ec9d0f71bf2a0ec9e0f7180000ec680f54ef2a4ec670f54d
        else
          0xeeb513a3ff306eeb613a3c0000ed3d13a3bf379ed3e13a38f2a5f405139630000ed29137dbf37aed2a137d8f2a5f014130e30000ef2c130def2ceef2b130ddf37aecfb130da0000ecfc130d90000f01312d8af29ff01412d89f2a5ef8f1287f0000ef8f1287ef2a5ef901287d0000f3991287af2ce000012879f37aeccb128760000eccc12875f37aeccc12874f29f0000128530000f3e3128500000efa912633f2a2efaa126300000ecbd1262ff379ecbe1262cf2a50000119cb0000f3a0119c8f37aec6b1184e0000ec6c1184d
      else
        if x < 92680 then
          0x181f29f169f70001f29f169f600010000169f4f2a5f2511656b0000f16716566f2cef16816565f37aee79165620000ee7a16561f2a4f251165570000f252165540000f16716553f2cdf16816550f306f0671650e0000f0681650df379ee76165080000f206159f2f29ff205159f10000f46615956f29f000015955f2a5f1ba156530000f1b915650f2cef0db1564f0000f0dc1564c0000ee0d1564bf37aee0e15648f306efd7155baf29ff0cd13e4f0000f0ce13e4cf2a5f0a313bc30000f0a413bc00000ed4313bbff37aed4413bbc
        else
          0x1fe000016d0f007ef2a516d0c01a4000016c930024f2a516c90018c000016c7b000cf2a516c78010d000016bc6028df2a216bc5013c000016bc202bcf2a116bc10153000016bbe02d3f2a016bbd00e9000016b860269f2a216b85012f000016b8202aff2a016b810251000016b6300d1000016b620251f2a216b6100d1f2a216b6000e8000016b460268f2a116b4500ff000016b42027ff2a016b4100dc000016b32025cf2a116b3100f3000016b2e0273f2a016b2d0185000016a570005f2a216a54018f000016a0b000ff2a016a08
    else
      if x < 110294 then
        if x < 97883 then
          0x129000017e580279f2b217e4b00cff2b217e3e024f000017e3d00c9f2b217e3a0249000017e390243f2b217e3700c3f2b217e360243000017e3500c3000017e340075f2b217e2201f5000017e21006ff2b217e1e01ef000017e1d0003f2b217df60183000017df5012ff2b017d9602af000017d95013a000017d9202baf2ad17d9102a3f2b017d870123000017d8400c2000017cfa0242f2ad17cf90241000017cf700c1f2a917cf40123000017b0602a3f2af17b0501e1f2a8179b700610000179b40084000016d120204f2a516d11
        else
          0x2d3f2cb1aed502d200001aecb0152f2c91aec802d1f2c41aec7015100001aec40211f2c41ad87009100001ad8401b8f2ba18b3b0038000018b380135f2b7186e202b50000186e100c9f2b7186ba02490000186b9028df2b8184d3010d0000184d002d3f2b5184cf01530000184cc0101f2b8184c202810000184c10275f2b8184b700f50000184b4027ff2b51844b00ff0000184480273f2b51843f00f300001843c00f10000184360271f2b4184350033f2b51833e01b300001833d0135f2b217e6202b5000017e6102a9f2b217e5b
      else
        if x < 113653 then
          0xe900001b68a0269f2d21b68901a5f2cf1b513002500001b510024000001b2f300c0f2ce1b2f002cef2cd1b2ef014e00001b2ec021000001b2b30090f2ce1b2b0020400001b2ab0084f2ce1b2a8007e00001b2a601fef2ce1b2a501f200001b29f007200001b29e01f2f2ce1b29d0072f2ce1b29c006600001b29601e6f2ce1b2950066f2ce1b29401b000001b2530030f2ce1b250001200001b23e0192f2ce1b23d0208f2cd1b22f008800001b22c015100001b14602d1f2c51b14500f200001b0ca0272f2ca1b0c9015300001aed6
        else
          0xd900001e794013af2e71e59a02ba00001e59901faf2e71e45b007a00001e458007900001e45601f9f2e21e455028df2d51bdd3010d00001bdd002bcf2d41bdcf013c00001bdcc0269f2d51bd9b00e9f2d51bd9a026900001bd9900e900001bd9800ddf2d51bd8e025d00001bd8d00d1f2d51bd82025100001bd810245f2d51bd7700c500001bd740268f2d41bd6b00e800001bd680262f2d41bd6700e200001bd64028900001bd630109f2d11bd6000c100001bd360241f2d11bd3501aaf2ce1bc1b0006f2ce1bbf6018600001bbf5
  else
    if x < 151289 then
      if x < 131248 then
        if x < 129868 then
          0x90f2ed1f2c2021000001f2c1008af2ed1f2be020a00001f2bd01fef2ed1f2b7007ef2ed1f2b6007e00001f2b40030f2ed1f26201b000001f26101aaf2ed1f25f002af2ed1f25e01aa00001f25d002a00001f25c01ef00001f21f006ff2b21f21c018900001f1fb0009f2b21f1f802bcf2ec1f1d7013c00001f1d40124f2ec1f1b602a400001f1b5013af2eb1f1aa02ba00001f1a9012100001f19602a1f2e61f19500c500001f0f60245f2d51f0f502bceccb1e857013ceccc1e854025af2e81e79b00da00001e7980259f2e31e797
        else
          0x2c50000200af0145f2f0200ac00e9f2f3200aa02690000200a9025df2f32009f00ddf2f32009e025d00002009d00dd00002009c02950000200730115f2f020070028900002006f010900002006e0289f2f02006d0109f2f02006c026500002005300e5f2f02005000d900002004e0259f2f02004d00cff2b720042024f00002004100c3f2b7200360243000020035002af2ed1ff2a01aa00001ff290012f2ed1ff0e019200001ff0d000ff2b71ff0a018f00001ff0901cd00001fbdf004df2f21fbdc01c9f2ef1fb4f004900001fb4c
      else
        if x < 147044 then
          0x2e9f2fe23c670169000023c6402d3f2cb23c470153000023c440229f2fe23b2700a9000023b2400e3f2f9211780142f2da2117602c200002117500ddf2f921170013cf2da2116e02bc00002116d0090f2f920ec20210000020ec101ef000020e1f006ff2bc20e1c004e000020d3e01cef2f820d3d004a000020c4e01caf2f520c4d010d0000204de028df2f4204dd0289f2f12046f010900002046c025cf2d42044f00dc00002044c0119f2f3200ea02990000200e9028df2f3200df010d0000200dc026ff2f3200b300ef0000200b0
        else
          0x11f000024472029ff30624471026f000024453026ff3062445100eff306244500269f3062444d026300002444b00e3f30624448025d00002444700ddf30624444025700002444300d7f30624440024b00002443b00cbf3062443800f50000243560275f2f424355016a00002416a02eaf3042416902b9f30024137013900002413402a30000241170123f2cc241140169000023ee602e9f2ff23ee502bceccb23ea7013ceccc23ea4010a000023e6a028af30323e690289000023e670109000023e660289f2ff23e650109f2ff23e64
    else
      if x < 169416 then
        if x < 156785 then
          0x251f30b2644b00d10000264480240f3122537300c000002537002cef3112536f014e00002536c008af3122532e020a00002532d0072f3122531e01f200002531d006cf3122531a01ec0000253190210f31025023009000002502001f2f310250070072f3102500601f2000025005007200002500401daf31024feb005a000024fe80268f30f24fe700e8000024fe401b0f31024fa30030000024fa001aaf31024f9f002a000024f9c0198f31024f8b0018000024f880192f31024f870012000024f840008000024efa0188f2a324ef9
        else
          0x27ff32c295c700ff0000295c401c8f32f295ab00480000295a801c2f32f295a700420000295a400320000294b601b2f2ba294b5012ff31d274aa02af0000274a902a3f31d2749f012300002749c02a10000274970121f317274940072f3122736201f2000027361012ff31a2679a02af000026799012d00002678202adf31526781013500002652202b5f319265210145f3142651e02c500002651d012300002650a02a3f31926509013af2ac2650602ba00002650500e9f30b26476026900002647500cf000026472024ff31926471
      else
        if x < 181840 then
          0xc0000029ff20240f33229ff10165000029fee02e5f33029fed0222000029fcf00a2f33229fcc012f0000296de02aff32d296dd01230000296d602a3f32d296d500c90000296ba0249f32d296b900750000296a201f5f32d296a1006f00002969e01eff32d2969d006900002969a01e9f32d29699006300002969601e3f32d2969500150000296820195f32d29681000f00002967e018ff32d2967d000900002967a0189f32d2967900030000296760183f32d2967500a2f32f29646022200002964501daf32f295cb005a0000295c8
        else
          0x7ef3522fd2601fe00002fd25006cf3522fd1a01ec00002fd190066f3522fd1601e600002fd150030f3522fcd201b000002fcd1002af3522fcce01aa00002fccd000cf3522fcba018c00002fcb9007600002fca201f6f3502fca1007000002fc9e01f0f3502fc9d006a00002fc9a01eaf3502fc99006400002fc9601e4f3502fc95000a00002fc7a018af3502fc79000400002fc760184f3502fc75009000002f9220210f34f2f92100e900002e28a0269f3482e289018cf33e2d23b000c00002d23802ddf3372c653015d00002c650

private def productPage1 (x : Nat) : Nat :=
  if x < 286922 then
    if x < 241376 then
      if x < 221435 then
        if x < 207265 then
          0x13af2e73299602ba00003299502aff3193298b012ff3193298a02af000032989012f0000329880269f348328fb00e90000328f80205f35732863008500003286001faf2e732857007a00003285402cef35530c73014e000030c7002e5f35430c6f0165000030c6c02f0f35230c6b0170000030c6800d1f3522ffd0012ff3102ffce02af00002ffcd025700002ff1b00d7f33e2ff180255f3102ff1700d500002ff1400c0f3522fd72024000002fd71014e00002fd6e02cef3502fd6d0090f3522fd32021000002fd310204f3522fd2b
        else
          0x6f360360f801830000360f70003f327360f4020af360341bf008a0000341bc0204f360341bb00840000341b801aaf3603415f002a00003415c01a4f3603415b002400003415802ceee2833d73014eee2833d72014eee2733d7002f5f35d33d6f0175000033d6c012ff31d33d2202af000033d2102c5f35b335b302baf2eb335a7013a0000335a402adf35b335a30269f34b3352b00e90000335280145000032c2202c5f35832c2102af000032c0b012ff31a32c0800e5000032ba20265f35832ba10145f357329a202c50000329a1
      else
        if x < 230767 then
          0x170f3703856e017000003856c013cf3543850a02bc000038509013af2f93850602ba0000385050240f372380f300c00000380f000a8f37137a620228000037a6102100000376430090f3703764001fe000037637007ef3703763401a40000375db0024f370375d8019e0000375d7001ef370375d4023af36f3756f00ba00003756c0289f3663626f010900003626c0259f3663624f00d900003624c024300003623700c3f32736234001ef3603611c019200003610f0012f3603610c018f00003610b000ff3273610801860000360fb
        else
          0x24bf3793aedf00cb00003aedc01d4f37a3aec30054f37a3aec201d400003aec1005400003aec0004ef37a3aebe01ce00003aebd01a4f37a3ae93002400003ae90004df3793ae5e01cd00003ae5d017500003adf202f5f3773adf102eaf3043a8e7016a00003a8e40145f3753a8c202c500003a8c102af00003a8ab012ff33c3a8a800e9f36c3a83a026900003a839016500003887202e5f372388710170f3713886c02d300003883b0153f3323883802d20000388370152f2fa3883402cef37238573014e00003857002f0f3703856f
    else
      if x < 252288 then
        if x < 245557 then
          0xdc00003bf32025cf3863bf3100f300003bf2e0273f3843bf2d010d00003b1c2028df37e3b1c1013c00003b1be02bcf37d3b1bd015300003b1ba02d3f37c3b1b9016900003b1b602e9f29f3b1b500e300003b1660263f37e3b165012900003b16202a9f37c3b16100dc00003b10e025cf37d3b10d00f300003b10a0273f37c3b109010900003b1060289f29f3b105021cf37a3af33009c00003af30027bf3793af2f00fb00003af2c0204f37a3af0b008400003af080263f3793af0700e300003af0401ecf37a3aee3006c00003aee0
        else
          0xcb00003d6be024bf37e3d6bd0263f38e3cb6b00e300003cb680139f3893cb66024bf38e3cb4300cb00003cb400121f3893cb3e010df37a3cb06028d00003cb0500dc00003cb02025cf38d3cb010109f2a53cafe028900003cafd00ddf37a3caa2025d00003caa100d9f2a53ca9e025900003ca9d006c00003c87a01ecf38e3c87901a400003c0930024f3893c09000ee00003bf52026ef3863bf51010500003bf4e0285f3843bf4d011000003bf4a0290f3823bf4900e200003bf3a0262f3863bf3900f900003bf360279f3843bf35
      else
        if x < 273321 then
          0xf8000042ba60278f3b042ba50036000042b9601b6f3b442b9500e2000041dfa0262f3ae41df90109f3a641df60289000041df50244000041d7b00c4f38441d7800c1f2b741d7600f5000040a2a0275f3a740a290151000040a2602d1f2b440a2500f300004099a0273f3a44099901090000409960289f2b440995002400003fd2a01a4f39f3fd2900d9f39b3fd2400c9f39b3fa3a024900003fa39012900003f9a202a9f39a3f9a1012300003f99e02a3f39a3f99d006c00003f85a01ecf38e3f8590248f3913d98300c800003d980
        else
          0x27d0000460c900f1f2c5460c602710000460c501b6f3b445f6b0036000045f6801b1f2c545f670031000045f640153000045eda02d3f3bf45ed90169000045ed602e9f2c445ed5027bf3a745e2f00fb000045e2c0219000045d9f0099f3bf45d9c00fbf3bb44620015100004461e02d1f3b44461d028d000044567010df3a1445640273f3b94456300f3000044560028900004455f0109f2be4455c003b0000440da01bbf3a0440d9024bf3ba43fc300cb000043fc002a1f3b343fbf0121000043fbc0048000042baa01c8f3b442ba9
  else
    if x < 387483 then
      if x < 327575 then
        if x < 306574 then
          0x25af3d34ad8d01a400004ac23002400004ac2201a4f3c74ac210024f3c74ac2000cb000049a5e024bf3d149a5d00e2000049a3e0262f3d049a3d00dc000049a3a025cf3d049a390109000049a360289f2d149a35024a000049a1f00caf3d049a1c00c90000491be0249f37c491bd0023f3ce4912e01a300004912d00200000490a201a0f3cb490a102400000482f300c0f3c2482f002cef3c1482ef014e0000482ec009c0000480ba021cf3bb480b900f80000460d20278f3be460d100f20000460ce0272f3be460cd00fdf2c5460ca
        else
          0x121f2e64ff9602a100004ff95012100004ff9400e300004ff1e0263f3d14ff1d00cb00004fefe024bf3d14fefd013900004f61602b9f2e34f6150260f3e64f5a300e000004f5a00255f3944f59300d500004f5900248f3e64f58f00c800004f58c006c00004f4c601ecf3db4f4c50069f3944f4c201e900004f4c100e300004f2ee0263f3ce4f2ed008400004d3920204f3e44d39100e8ef8f4adca0268ef904adc9010a00004adc6028af3d34adc500e2ef8f4adc20262ef904adc100dcef8f4adbe025cef904adbd00da00004ad8e
      else
        if x < 363100 then
          0x93f3b8588d602130000588d501bc0000572fb003cf401572f8007000005729e01f0f3dc5729d010a000055f4e028af3f955f4d0273f3ae55f3700f3000055f3400e2ef9055f22010d0000549da028df3f7549d901690000549d602e9f2f1549d5026ff3f65452300ef00005452002c000005451f0140f3f35451c0263f3f65450f00e300005450c0109f2f0544c602890000544c500d9f2f0544960259000054495010d0000540da028df3f5540d901690000540d602e9f2ef540d50279f3a45400f00f900005400c02a1f2e64ff97
        else
          0x6cf4185e998026ef4125d95300ee00005d9500285f4105d94f010500005d94c011f00005c7f2029ff40b5c7f1014e00005c7ee02cef40a5c7ed016500005c7ea02e5f4095c7e901f8f4085c363007800005c36002a800005c35f0128f4065c35c012df4055c35a00aa00005c25a022af3795c25900a9f3065c256022900005c2550240f4075c17300c000005c170029ff4065c16f011f00005c16c02e900005aee70169f3015aee400e300005abae0263f3f65abad02e900005a9e70169f2ff5a9e4022e000058a5f00aef40358a5c
    else
      if x < 411884 then
        if x < 391550 then
          0x2b9f4185f97d0139f4185f97c02baf38e5f97b013af38e5f97a02ba00005f979013a00005f97802b9f3125f9750139f3125f9740128f41b5f97202a800005f971012d00005f96e02adf4185f96d0128f38e5f96202a800005f9610121f4185f95c029300005f9330113f4085f9300262f41c5f92f00e200005f92c0290f38e5f92b011000005f928028900005f9270109f4185f9240240f41b5eff300c000005eff002cef4195efef014e00005efec0072f41b5ef8601f200005ef85020400005e9ab0084f4185e9a801ec00005e99b
        else
          0x2b5f422611b301350000611b002a1f317611970121f3176119602a1000061195012100006119400cdf31560402024d0000604010248f391603ff00c80000603fc014e00006027202cef42060271016500006026e02e5f41e6026d01f50000600e30075f41e600e002c2f41c5f9db014200005f9d802f0f38e5f9d7017000005f9d402e900005f9d302e9f4185f9d10169f4185f9d002bcf41c5f9cf013c00005f9cc02eaf38e5f9cb016a00005f9c802e900005f9c70169f3125f9c40140f38e5f98202c000005f981013900005f97e
      else
        if x < 477531 then
          0x14200007495802f0f3e474957017000007495402e90000749530169f460749500186f45e720b700060000720b4029ff4576eff3011f00006eff002cef4566efef014e00006efec00cdf3446ef02024d00006ef01027ff4476ae4f00ff00006ae4c00cff4476ae3e016500006ab7202e5f4466ab710128f3ba69a6202a8000069a610121000069a5e02a1f43f69a5d0240f44468ef300c0000068ef002e5f44168eef0165000068eec01c8f43d676ab00480000676a8029ff433648f3011f0000648f002e5f430648ef01650000648ec
        else
          0xc000007dff0010a00007bd4e028af3f97bd4d011f00007ab72029ff4747ab71027d00007aac300fdf3677aac0029ff4737a6f3011f00007a6f000e5f3667a622026500007a6210030f4687a4c201b000007a4c1011f00007a272029ff4727a27102b9f35d7662f013900007662c00e3f458765a602630000765a502cef46775ef3014e000075ef0012df35b75ea202ad000075ea102650000754a300e5f358754a000e000007549e0260f3e67549d00780000753e201f8f45b753e10075f41f753de01f50000753dd02c2f4667495b

private def productPage2 (x : Nat) : Nat :=
  if x < 522816 then
    0x2b9f3777fa3f013900007fa3c015df3767f7e202dd00007f7e102c500007f54302c5f3757f5410145f3757f540021000007f4230090f4777f4200115f3747f272029500007f27102eaf4037eddb016a00007edd802e900007edd70169f3727edd4015900007edba02d9f4457edb90158f4037edb602d800007edb50151f4797edb0014200007ed8a02c2f4667ed890140f4037ed8602c000007ed850139f4797ed80028d00007ed0f010df4717ed0c028af4037ed0b010a00007ed08028900007ed070109f3727ed040240f47a7dff3
  else
    0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff02cef2197fa53014ef21a7fa500142f2197fa4602bcf2197fa43013cf21a7fa40

private def productPage (x : Nat) : Nat :=
  if x < 195883 then
    productPage0 x
  else
    if x < 516083 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1ae21bcbb8d704de5bc6b7c6f2d635bb379621adc1bcb00d6d4de5786b5e6f1f235ac378f11ad19b94d0d680dca406b3a6e51c359a372841aca1a6b08d644d35646b16691d63588348e81abc990290d5d8c81406ae063c9e356d31e4c1ab518f218d59cc78fc6abc639e4355b31cf01aac18e770d524bfed86a8c5ff5835402ff9b1a9e97fcb8d4dcbefd46a685f7da352e2fbb51a9297c7f0d488be3f06a325d88435162ec381a88175fb8d434bafcc6a0e5d39c35042e9cc1a7f173258d3ecb991c69f05cc7e34f52e63b1a77972a90d3b0b952069cc5bfd634e32dfe7
        else
          0x1b4ca1ef28da590f7906d2687bb8368d430431b45218198da1d0c0bc6d088604c3681430241b3da18028d9e10bff46cea85ff4367242ff01b36217950d9a50bca06ccc85e34365d40dd71b2d206e98d9510300c6ca2817fe364b402fa1b24201788d91500bb46c84805ca363f402e21b1e2016c0d8d9004c06c54775da36273bae51b0f1d9a50d86cecd046c307667c36153b3341b079d75f0d830ebad06c1275d6436063aea81afe9d6158d7dce9e486be874f1035eb392ab1af41c94d8d794e4a5c6bc47251c35df3928c1aec9c44f8d758e226c6b946f2fe35c73797b
      else
        if x < 3 then
          0x1bbd23c618dddd1e2fc6ee88f16c3771478b41bb5a3c4b0dda11e2306ec48eddc375f476ec1baca3b728dd591db746ea08e224374d471101ba3a36930dd111b4706e7c88e6c373b447341b9aa23968dcc911c946e5888b723729445b01b91a22b88dc81115a06e1c886a4370b443501b84221a30dc1510d106e048867436ff443381b7ca21490dbd910a406de68850c36f0442841b73a21148db91108986dc28844836de442211b6aa20e90db49107406d9e8838c36cc441c41b63220cb0db0d106506d808831436bd441881b5ba1f828dad10fbf46d5c87c4236ab43e19
        else
          0x1c63a86400e30543184717ca18b238b850c561c5aa86260e2bd422587158a111838a64a1b21c51a50d40e26925298712e9294638914942e1c4724a158e221239e8710a91ce0388248e6e1c3fa47320e1e52391c70ec91c86387048e261c36a470e0e19d2338870c8919b0385b48cbe1c2c2465a0e14923288709e919403849489bb1c23244db8e0e91ec98706e8f646383147b121c1723d840e0411eb8c70148f576380747ab71c00a3d570dff91eaac6fea8f54c37f247aa31bf7a3d4f8dfb11ea706f9c8f4ce37cb47a631be2a3d2d8df091e95c6f308f3c63795479df
    else
      if x < 6 then
        if x < 5 then
          0x1ce7a9c438e7314e20c738ca70cc39c3538651ce029c2e0e6e94e108736ea707039b1538361cd729c160e6ad4e0a47350a70423999537a21ccb29bd00e6414d14c7314a67c63987533df1cc0a91cf0e5f948e7072f0a3e74397551f301cb4a8c6c8e5994634072c6a319c3960518c41cad28c0c8e55d4604472a2a3002394e517f91ca428bf90e51545fbc7278a2fba3939517da1c9b28bec0e4cd45f547254a2f843927517c01c9228bdf0e47945be47236a2de23915516ba1c8928b5c0e43145a387212a2d0838dc513d21c6ca89e80e34d4497871a0a24b838ca50c82
        else
          0x1d6a2ec128eb4576090759cbb0383ac85d7271d62aeb918ead975c7c7566bae3a3ab05d71c1d56aeb8d8eaa975c5c754ebae283a895d65d1d432eb2a8e9ad757c474d0babd23a625d5861d2faeabe0e9657548c74acbaa3e3a505d4ff1d26aea7d8e91d753087488ba9803a3e5d2e21d1dae9700e8d56e4147464b71fa3a2c5b6d21d14adb640e88d6db187440b6d783a1a5b0cf1d0bad8658e8456b448741cb5a103a085ad021d02ad6800e7fd4e5e873f8a72e039f95396e1cfb29cb20e7b54e34873d4a719e39e7538cb1cf229c640e76d4e2b073b0a715639d5538a7
      else
        if x < 7 then
          0x1deb3074c0ef4183538779ac1a883bc460cee1de0b06720eeed80afc7770c05763bb26029e1dd7b014a0eea580868774cc04203ba36020d1dd0301028ee69807fc772ec03f63b8e601de1dc5b00ed8ee218075c770ac03a83b7f601591dbe300a88edc18053476dac02943b6a601481db3b00a28ed85803e476bcc01e23b4c600ea1da4b00740ed0d8031c7680c01863b3a600a31d9bb004f8ecc57f5fc765cbfaf63b285fd2a1d92afe938ec897f47c763ebfa363b195f39d1d8b2f9ca8ec297c7b8760ebe3c83aec5d8471d74aec230eb997610c75c0bb0763add5d837
        else
          0x1e84366708f415b336079fed99aa3cfc6cccd1e7cb66660f3cdb332479e0d99823cea6ccb11e73b66548f235b28087914d94003c846c43e1e40b621e0f1edb0e9878f0d87383c726c3451e37b619e8f1a5af2c878ccd79603c606bbf51e2eb5df68f15daecf878a8d76783c4b6bb351e2435d990f115aecc07884d765a3c3c6b5361e1cb5a960f0cdad3587860d69983c2a6b1761e13b58b60f06d8d1a87830c68c63c156345f1e07b1a290f0318d12c7812c688e3c0362c461e00316218efdd8a97477e8c54aa3bee627ba1df5b13dc0ef95893a877c4c49d03bd960e9a
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1ef7b97ab8f7a5cbc787bcce5e383de372f131ef0397878f769cb58c7baee5abe3dd472d561ee8b96aa0f72dcb3887b90e59b03dc26fa5a1edfb7d280f6f1be9387b72df4883db36f98b1ed837cc38f6a9be56c7b4edf2ae3da16f94f1ecf37ca70f66dbe52c7b12de0d43d866f0601ebeb780b0f5e9bc04c7aeede01e3d746f00c1eb7377e10f5adbbee07ad0ddf6c3d656efac1eafb77750f571bbb807aacdddbc3d536eed41ea6b77510f529bba607a88ddd2c3d416ee8c1e97b76770f4b1bb3b07a4cd9aac3d236cd541e8d3667c8f45db33d47a28d99e23d0e6cce9
        else
          0x1f6e3e24c0fb59f12087da6f89003ec47c42e1f60be2160fae1f0f987d6af87c83eaf7c3da1f563e1ec0fa99f0f387d46f87983e9d7c3c21f4d3e1e00fa39f0e187d16f87083e857c37a1f413e1bc0f9f1f0db87cf2f86d83e737c3621f383e1b00f991f0b4c7cc2f859e3e5b7c1621f2c3e0ac0f955f05587ca4f82983e4c7c1021f24be07c0f90df03d87c80f81d83e377be221f1a3df100f8b9d77fc7c56ebbf63e2575dde1f113aeea0f871d77147c32ebb7a3e1375a271f083ad118f829cdb3c7c0ee6d963e01736861eff39b420f7e1cbd987beae5ec83df272f5b
      else
        if x < 11 then
          0x1fedc7ea30ff623f4f07fa51f0ac3fcf8f8531fe647c250ff263e1207f871ef2e3fc08f7931fdd47bc18fed23ddcc7f631eede3fab8f74f1fd447ba58fe8a3dd0c7f3f1ee7e3f998f6771fcb47b398fe423d9ac7f1b1ecce3f878f62f1fc247b158fdfa3d7987ef71ebc83f758f5da1fb947aec0fdb23d7387ed31eb983f638f5c21fb047ae00fd523d5b87ea31ead83f4b8f5621fa447ab00fcc23ad987e5b1d6c83f248a79e1f90c53ce0fc6e1dac87e310ed503f03852fa1f80429780fbe9f7f587deefbfa83ef47dfca1f78befe40fbadf7db47dd0fbeca3edf7c49a
        else
          0x2059ce20e902c27105081553882440a79c408204acdc2d1024a6e160811f370a0408c9b84e2044cdc221020e6dd9c810136ec6407a9a11b203a4d07b101c6683b080d7341d6406599f8220314cfbc101726119880b3308c840539842120284c20c9012a60b98808f305c8404197ce7201f4be71900e25f30c806b2f97e402c97ca22014cbe4f9009a5f26c80472f930401d97af2200d4bd74100525e4a880232f240400b9790620044bc7e1000a495687fff24aa03ffc9254e1ffcc92a20ffda495087fe724a703fed8ff721ff547fb58ff9e3fd9c7fc31faa23fde8fd49
    else
      if x < 14 then
        if x < 13 then
          0x20e6d4ca31071ea62c483895315241c1a98a520df54c4e906d6a41688365520a041afa904e20d654826106a6a4110834751e3e41a0a8f1b20ced47899066aa3c3c8329505b44191a82d020c453793106169bc8c82ed4c5924173a62c120b853160105aa98a9482cf4c53a4161a619120af530c4905629861482ab4c2fa4128a604e2092d30221045a89d38822744e88410da26ee208551372103ee89a9481f144d3a40f2a2356207651196903a688c9481cd4464240e3a2319206ed11789036a88ba481af445ca40d4a22dd2062ce29f1030a714d0817938a6440b99c528
        else
          0x2149d8a9610a42c5488851b62a404287b1432214258a1810a06c509884fd628484278b132a213ad8994109cac4c7884df62638426cb13122134d89881098ec366884c161b20425db0d8e212d586c210952c348884a361a30424eb0d162125d868610916c32a8848561940423fb0c9e211e5864a108cec312884616188e422db0c4321155862010892c30e884436186e421bb0bba210c585d81084ac2c68841f6162e4203b09d62100584ea107eabead883ef5f55841f1afa4720f757d23107aebe90c83cb5f40241e2af9f920ee57c5790766be2ac83a7532ac41d0a9954
      else
        if x < 15 then
          0x21ab5f67210d42fb368869b7d9b04347be90e21a25f48610cfae32288677719004335b843a21995c21c10cb2d890886536c4704326b623421905b0e510c76d870086356c3784314b61132188db08790c3ad841886176c2084308b60fb2182db07b90bfed7f9c85f96bfc642f9b5fdb217b5afeb90bc2d65b885db6b2d842e4b41b92170da0d810b56cf7d885a567be842cfb3dea216659ef410b26cf778858d67bb842c0b3dae215ed9ed610aeacf688856f67b4042b1b3d96215759eca10aaecf628855167b1042a2b1546214fd8aa210a72c54e8853362a704296b152e
        else
          0x220e68e4111067472008827a351c4410d1a84220568c6e9101f4635488039a4c443fecd25a21fde692c10fd7340d487e59a05a43efcd02a21f66681010fa73407487cd9a02a43e0cc28e21eee614610f5f2fd2887a997e8043d1cbf3e21e765f9a10f2320bf8878b905f843c2c82f221dfe417810ee720b08876d9058043aac59ee21d3e2cf610e931678c87438b3be439bc587121cc62c3490e5716190871f83cfc438cc1e7c21c4e0f3910e1b079c087018399c437dc1ccc21bd60e6110ddf0730086e37eefc436ebf77c21b5dfbb710d96fbab886c57dd564359bece6

private def refPage1 (x : Nat) : Nat :=
  if x < 19 then
    if x < 17 then
      0x2275f04a9113a38254089c5c128c44dfe0944226cf049d1135b824e0899bc115444cae08a82260f0234912fb811988977c08c844b8e046122596e78d112bf73c608953b9d7444a6dceb822506e7571127773ab08935b9d444497dcea02248ee72e9123b739548911b6a744485db538223fed9c5911f36ce1c88edb63cc4473db1e42236ec46c911ab6234088cfb119c4464d88c4222dec11711163608b088a5a44ec444fd22742224e91351111b489a08887a44be4440d225b221d69129910df4893c8863a3c84442ed1e382215e8f1b110a3478b08845a391c441fd1c8c
    else
      if x < 18 then
        0x22da80ece116bc075a08b51fbb1c45a5fdd8c22d17eec11167ff76008b33f9ed44596fcf6022c9fe7ae91643f3d548b15f9e5c4587fcf2422c0fe729915fbf393c8af1f9b864575fcdbf22b7fe147115b3f0a308ad3f85044566fc28022b07e01711577f00908aa9dfd8c4551efec322a777f5f9152fbfaf08a8bdfab44542efd58229e77e7d114e7bf3e08a67dc4844530ee2402295770751149fb83808a43dc174451eee0b0228df705711463b82908a25dbca4450fede50228676f2391427b790c8a07db1944500ed8c8227d73d5b113df9ead089e3c12bc44eee095c
      else
        0x234c8e7e711a5873f108d1a39d26468a1ce8f233f0de80919ec6f3e08cea379a246721bcc823348c5fd1199862fc08cc6317dc466018be4232d0abeb1195c55f508ca82af944651157c823270abdf1192c55ef08c8a29454464214a20231f8a50e918f0528548c722942046331470e23180a386118b451c0c8c5428dfe46241445a23108a22811878511388c3628888460610cb5230188656917e840c288bee2061045f10fdb522f707ed6917a027c748bca13e2a45df09a8322ee04d3f91758163c48ba60b1d245ca057da22e382bec11704077a88b7c03bd045b801da6
  else
    if x < 21 then
      if x < 20 then
        0x23a8105fa11d2881d588e8e40ea847442074a23a0903a411cec80aa48e7040542472f1ed9223960f6c411ca47b6188e4c3daf847231ed7923900f6ba91c747b5c48e2e3dadc47141ed6423888f6b111c387b5608e163daaa47081ed4d237f8f64391bf07b20c8df23d8f446f61ec7823798f63b11ba87b1c88dce3d8de46e41ec6b23708f63411b787b1848db63d8bc46d51ec5723690f62991b3c7b1288d983d89046c61ec2723618f61191b007b0588d743d73246b71eb91235a0f5c711ac47ae108d5c3d70446ab1eb7823540f5ba91a947adb48d3e39fb4469c1cfd0
      else
        0x240e2feed120657f7609026bf74c48105fba42406afdcd920297ee5c9008bb82448015dc0823ff2ee0311fed76ff08ff0bb7f247f55dbf123f7ab11311fb1588708fc699fb447e04cfd023eea67e711f6933f108fa899a0e47d14cd0323e5a057691f2102b908f848157847b64025623d9a012a11eb4f3c9c8f5479e4647a73cf1a23d21e78c11e78eb3688f36759a047983acce23ca9d66211e3cd90088f186c7f047862dada23c196d6811e00b6b388efa5b58847772351a23ba11a8811dac8d3188ed0469864765234bf23b111a5e11d708301c8eb241806475320bfe
    else
      if x < 22 then
        0x247d3eba9923d1f264891e2f931048ee7c9852475be4be92395f24b891c4f925848df7c923246e3e48f92365f244891a6f913c48d07c89c2466be44992329f223c918ef910448c17c72d245f3e392922edf1c889170f8e3048b57c71524593e386922b1e7f689152f3fa048a0737ea244eb9bf41225dc09589128e04a8488e700492445b802092215bd3689104de9a0487c6f267243cb7931921cdbb91c90e0ddc86486a6e7562433b73aa121318ca389092c65084843630f3242031877920e987368906ec39a0483161be7241730df3120ad86f8c904abfbd248225fde1
      else
        0x124f1fbbe89272fdde049337eed42496bf764924a9fbb04924efdd7c49247eeb4248f3f3d39246df9e8c9224fbf92490f7dfc524863efe092419f71a49206fb8c248fd7d757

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

def db : Database := MinorProducts.database 62588 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1071).map item

theorem count : rows.length = 1071 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 3,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4513,[(62797,false),(60519,true)]) ∧
    item 1 = (4514,[(62798,false)]) ∧
    item 16 = (4538,[(65169,true),(62214,false),(62117,false)]) ∧
    item 28 = (4559,[(68121,false),(62117,true)]) ∧
    item 145 = (4744,[(97782,false),(3,true)]) ∧
    item 1070 = (6249,[(522835,false),(718,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62588 by omega),
    MinorLinks.extend,MinorDictionary1711.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62588 := by
    by_contra! h
    rw [MinorDictionary1711.outside _ (Or.inr (show 62586 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1711

-- cert29 section ProductTrace1711
-- Generated by generate.py from 1711 and model.py.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1711

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4512. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1711
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1711 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 7 then
    if x < 3 then
      if x < 1 then
        0x14004f117404e013445c013004b01280490120047116c04611684591160045011045711580430108041010045500fc03e00f403c115045300ec45200e8039114445000e003700d803500d044f00cc032113844d113003100c002f00b802d00b002b00a844b00a40281128449009c026009402411200230088447008402011184451110443007c01e110801d007001b00684411100019006001710fc43e10f443c005801510ec014004c43a004801110e401010e0437003c00e10d8435003400c10d000b0028433002400810c800700180050010431000c00210c0001000042f
      else
        if x < 2 then
          0x1260497125849512500950250493024c0921248491124048f123848d123048b122848912204871218091024048512104831208481120047f11f808f023808d023047d022c08a11f0089022047b021c08611e80850210479020c08211e0081020047701fc07e11d807d01f047501ec07a11d047311c847111c007901e007701d807501d046f01cc07201c407011b846d01bc06e01b406c11b046b01ac06a01a406811a806701980650190469018c06211a0061018046711984651190463017c05e0174462017005b01680590160461015c056015405411800530148051117c45e
        else
          0x13580d703584d503540d413500d303484d313480d103400cf03384d113400cd03300cb133c0ca03244ce03200c713340c603144cc132c4ca13244c8131c4c613144c4130c4c213044c012fc0c4030c4be03080c112f40c002fc4bc02f80bd12ec0bc02ec4ba02e80b912e40b802dc4b812dc0b602d44b602d00b312d40b202c40b002bc4b402b80ad12cc0ac02ac4b202a80a912c44b002a00a712bc0a602944ae02900a312b44ac12ac0a202844aa028009f12a44a8129c4a612944a4128c4a2128409e128009d027049f026c09a127849d0264098025c096127049b1268499
    else
      if x < 5 then
        if x < 4 then
          0x48050d143011f047811d142c11c046c50a1424508141c11a0464118045c11604545061414504140c502140450013fc4fe045011313f44fc13ec4fa13e44f813dc4f6044811113d4110043c4f4043810d13cc10c042c4f2042810913c4108041c4f0041810513bc104040c4ee040810113b410003fc4ec03f80fd13ac0fc03ec4ea03e80f903e00f713a44e803d80f503d00f3139c4e603c80f103c04e503bc0ee13900ed03b00eb138c0ea03a44e203a00e703980e513844e0137c4de03900e313740e213700e103804db037c0de13680dd03704d913604d7036c0da03640d8
        else
          0x5ac54205a8169150454005a0167059816514fc164058c53e058816114f4160057c53c14ec53a057815d0570539056c15a0564538056015714dc536055815514d4154054c534054815114cc532054014f14c414e053453014bc14c052c52e052814914b4148051c52c0518145051014314ac142050452a14a414004fc13e04f452804f013b149c526149413a04e413804dc52404d8135148c5221484520147c13404cc51e04c8131147413004bc51c04b812d146c12c04ac12a04a451a04a01271464518145c12604945161454514144c5121444510143c124048c1221438121
      else
        if x < 6 then
          0x160c1aa06a41a8069c58206981a516041a4068c1a20684580068019f15fc19e067457e067019b066857d15f057b15e8579066419815e0577065c196065419415d819306481910640575063c18e15d018d0630573062c18a15c8189062057115c056f15b856d061c18615b0185061056b15a8183060818115a418015a017f05f856705f417c05ec56605e8179159417805dc564158c5621584560157c55e157455c156c55a1564558155c5561554554154c5521544550153c54e153454c152c54a152454805d8175151c17405cc54605c8171151417005bc54405b816d150c16c
        else
          0x16ec5ba16e41f207c45b807c01ef16dc5b616d45b416cc5b216c41ee07b45b016bc1ec07ac5ae07a81e916b45ac16ac5aa16a45a807a01e7169c1e607941e4078c5a607881e116945a407801df168c1de07745a216845a0167c1dc076c59e16741da076459c07601d7166c1d6075459a07501d31664598165c1d2074459607401cf16541ce073459407301cb164c59216441ca072459007201c707181c5163c1c4070c58e07081c1163458c07001bf162c1be06f458a06f01bb16241ba06e458806e01b7161c1b606d458606d01b316141b206c41b006bc58406b81ad06b01ab
  else
    if x < 10 then
      if x < 8 then
        0x91c246091424417985e517905e3090c242178824109005e108fc23e178023d08f05df17785dd17705db08ec23a08e423808dc5da08d82351764234176023308c85d708c45d608c022f175422e08b45d408b022b174c22a08a45d208a0227174422608945d0173c224088c22208845ce088021f173421e08745cc087021b172c21a0864218085c21608545ca085021308485c90844210083c20e172020d083020b08285c708242081718207171420608145c40810203170c20208045c208001ff17041fe07f45c007f01fb16fc1fa07e45be07e01f716f41f607d45bc07d01f3
      else
        if x < 9 then
          0xa4028f187428e0a3428c0a2c61c0a282890a20287186c61a0a182850a1028318642820a046180a0027f185c27e09f4616185461409f027b184c27a09e461209e027709d861109d4274184027309c860f09c427009bc60e09b826d09b026b183460c09a826909a0267099860b0994264098c26218282610980609182025f09786071818605181025d097025b180c25a096460209602571804256095460017fc5fe17f45fc17ec5fa17e45f817dc5f617d45f417cc254094c5f217c45f017bc25209445ee094024f17b45ec17ac5ea093824d17a424c17a024b092824909205e7
        else
          0xbbc63e0bb82ed0bb02eb18f42ea0ba42e80b9c63c0b982e518ec63a18e42e40b8c2e20b846380b802df0b786370b742dc0b6c2da18d82d90b602d70b586350b542d40b4c6340b482d118cc6320b402cf18c42ce0b346300b302cb18bc2ca0b2462e0b202c718b42c60b142c418b02c30b082c118ac2c00afc2be0af42bc0aec62a0ae82b90ae02b718a42b60ad4628189c2b40acc62618946240ac82b10ac02af0ab82ad188c2ac0aac2aa0aa46220aa02a70a982a518842a40a8c2a20a842a00a7c29e0a746200a7029b0a68299187c2980a5c2960a542940a4c61e0a48291
    else
      if x < 12 then
        if x < 11 then
          0xd2866319883490d203470d186610d1434419803430d0865f0d04340197833f0cf865d0cf433c0cec33a19703390ce03370cd865b0cd433419683330cc86590cc43300cbc32e196032d0cb06570cac32a19586550ca432819506530c9c3260c9432419483230c886510c84320194031f0c7831d0c7064f0c6c31a19383190c6064d0c5c31619303150c5064b0c4c3120c4431019286490c3c30e192030d0c306470c2c30a0c2430819183070c186450c143040c0c30219103010c002ff0bf86430bf42fc19082fb0be86410be42f80bdc6400bd82f50bd02f30bc82f118fc2f0
        else
          0xe883a11a2c3a00e7c39e0e7468a0e7039b0e686890e643980e5c3960e543940e4c3921a203910e4038f0e386871a1838d0e306851a106830e2c38a1a083890e206811a003870e183850e1067f0e0c3820e043800dfc37e19f837d0df037b0de837919f43780ddc3760dd467c0dd03730dc837119ec67a19e467819dc6760dc036f19d46740db836d19cc36c0dac6720da836919c43680d9c6700d9836519bc66e0d9036319b43620d8466c0d8035f19ac35e19a835d0d7035b0d686690d643580d5c35619a03550d506670d4c35219983510d406650d3c34e0d3434c199034b
      else
        if x < 13 then
          0x1acc6b21ac46b01abc6ae0fe83f91ab43f80fdc6ac0fd83f51aac3f40fcc3f21aa83f10fc06a90fbc3ee1aa03ed0fb03eb0fa86a70fa43e80f9c3e60f943e41a983e30f886a51a903e10f803df0f786a30f743dc1a883db0f686a10f646a01a7c69e0f603d71a743d60f543d40f4c69c0f483d10f403cf1a6c3ce0f3469a0f303cb0f283c91a643c80f1c6981a5c3c60f143c40f0c6960f083c11a543c00efc6940ef83bd0ef03bb1a4c3ba0ee46921a443b80edc3b60ed43b40ecc3b21a403b10ec03af0eb83ad0eb068f1a383ab0ea83a90ea03a71a3468c0e983a50e903a3
        else
          0x6ca10b842d1b2442c1b2042b10a842910a06c7109c4261b186c51094424108c6c410884211b0c420107c6c2107841d107041b1b0441a1064418105c4161b00415105041310484111afc410103c40e103440c102c6be10284091af46bc10204071aec40610146ba10104031ae440210046b810003ff1adc3fe0ff46b60ff03fb1ad46b4

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 3 then
    if x < 1 then
      0x530814a20520814620510814220500813e204e90138204d88134204c88130204b8812c20499812240479011a40459011240439010a4041901024040080fe203f080fa203ca00ec603a100e44037980d86034980ce4032900c82031880c42030100bd302e140b2602b900ac202a100a440272009a202608096202490090202298084602088080201f4c07b201d94072401c0806b50199406240171805660149004e40130804a201190042400f18039300dc8035200cc8031200b8c02b300a0c02620089001e4006900164004cc00f4002940064000900002
    else
      if x < 2 then
        0x9f10278409d10270409a9826640989025e4096cc2574094d024f409258247209148243208fd023c308e10234408c1022e208b0822660889021e40869021640849020e4082cc2074080d01ff407f481fb207e481f7207d481f3207c481ef207b481eb207a481e72079481e14077501d94075501d14073501c94071c81c3406fd01b9606d501b1406b501a94069501a140675019b20664819540645018f20634818b20624818720614818320604817e305e90176405c9016e405b0816a205a0816620590816220580815e20569015640550815220540814e2
      else
        0xec483af20eb483ab20ea483a720e8d039f40e6d039740e4d038f40e2d038740e0d037f40ded037740dd4837320dbd036b40d9d036520d85035d40d65035720d4d034f40d34834940d15034140ced833740ccd032f40cad032740c8d031f40c6d031920c5c831520c4c830f40c2d030740c0d02fd60be502f720bd482f140bbc82ed20bac82e920b9c82e520b8c82df40b6d02d740b50c2d040b3102c930b18c2c240b0082be20af082ba20ae082b620ad082b220ab902ac20aa882a820a9882a420a8882a020a71029840a51029040a31028840a1102804
  else
    if x < 5 then
      if x < 4 then
        0x138504df2137484db2136484d72134d04cd6132504c72130d04bf412f484bb212e484b5412cc84af412ad04a74128d04a12127c849b4125d04934123d048d2122c848741205847d411e50477211cd046f411ad04674118d045f4116d04556113d844961115043f610ed0437410cd0431210bc842d210ac84274108d041f41065841541045040d4102504072101484032100483fd40fe503f540fc8c3ef30fad03e740f8d03df40f7483db20f6483d720f5483d320f4483cf20f3483cb20f2483c720f1483c320f0483bf20ef483bb20ee483b720ed483b32
      else
        0x1881461b5185d061251839060c218210606218108602217f905fa417d905f2417c085ee217b085ea217a085e62179085e22178085de2177085da2176085d44174885d02173885ca4171905c42170885c0216f105b9316cd85ad616ac85a92169c85a34167d059b4165d05952164c859121631458661609057f315ed0578315d10570415b1056841591056041571055841551055041531054571505053c514d98532414bcc52b4149d05234147d051b4145d05134143d050b4141d05052140c84ff413ed04f9213dc84f5213cc84f1213bc84eb413a484e54
    else
      if x < 6 then
        0x1f3d07cb41f1d07c431ef987b861ed107b041eb107a661e89079e41e69079641e49078e41e29078461df9877a41dd9077061db1076841d91076041d71075841d51075041d29874641d09073e41ce9073461cc8872e41ca9072461c81071a61c51871041c31070841c05c6fd41be146f261bb906ec21ba886e551b8506db61b5586d141b3506c941b1506c141af506b941ad506b141ab506a671a85469d41a6c869741a54869321a2e0685619fd8675a19bd866781985865b619558651419350649419150641418fc863d218e50635418c5062d418a506254
      else
        0x2529094732505893d424e50936324c9092e424a54923624758916724490910224310908424110900423f108f8423d108f2223c088ee223b088ea223a088e62238908de4236908d64234908ce4232188c1722f508bb222d588b1422b508aa322a088a622289089d5225d8893422358889422150881421f50879421cd886f421a1c8626216dc85652149084e421290845521050838920c9882e420a9082822098882242079081c22059880e82021880351ff587fb21fe487f721fd487f141fb507e941f9507e141f7507d941f5507d32

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1184d8777383ce261e54a0ee5a87674842b1a2158b0ed5e8771683b8ba2158d10ac5876ae83b8ba2143510a198850b4428561dbf4109a6884d2c3b89c1dc51109a4076a243b8381dbf50ed3c076e1c3b2781ffcf0ffe4876a983ff7a1ffbb0ed4407f53c3fa921da7c0f31287f4883f6aa1fb530ece98769303b4961fb550fda98767503e5ae1f2d10eca98766b83b3621f2d70f9688765503e54a1f2a30ecbe0766843e26a1f1330eca307bb743ddb61eed50f7698765983b28e1ee370f7188762a83d53a1ea9b0ec588763b83b19e1d8e2
        else
          0x1564c8ab25c559221e3d80f2198aadd03c8161e19a0f1ec876fd03c39627c9f13e4c876ae83b54e1e1b60f0e589de1c4ef022777f13bbc8785f83c2722747f13a3c89d1dc4e8e21e19a0f0bf8769e03d062272c6137db89bec43c2701e12b0ed290986f44c376261b5130d98987183c09a25b1512d898767503cfba1e6f21287a8943cc4a1da250eb1287f0943f44a1f6250f5128798943a03bf5e250a712850876658498ce24c610ef8289317c498b21dfc60efe489319c498c224c5f1262c877c083ceee23397119c8879bd03bc222309d
      else
        if x < 3 then
          0x16b858b5c145ae0600114000728b5b1c5ad821d8aa0ec558b5b145ad86000e4001da8b5a345ad162d68516b418762b03b1562d68d16b458b5a145ad06000b40ec558b59945acc62d65d16b2d8002703b15a2d4af16a54800f303b15a2d41716a08800d500004a1d8aa0ec56800c903b156000240000c8b4fbc5a7d21d8aa0ec568000645a7d82cacd165658b2b14595862cad60f2918b2abc595522caa7165508790283c9362ca1d1650d8b28403ca061dcec0f21f8acf94567c61dc5c159568acaac3b89e1e4340f21f8ab29c559422ac9f
        else
          0xec678003203b19e2fbed17df58000e00005a1d8ce0ec678000b0000421d8ce0ec678000800002a1d8ce0ec68800c503b19e00014000e98becb45f6562fb2517d918763303b19a2fb0f17d848006e8003462f9f517cf98763303b19a2f9ef17cf48006583b18e2f60d17b058003f0001b22f36f179b48763185b44a2da23000e38762c03b1622da1f16d0c8006e83b1622d92716c908007183b1622d8f716c788006583b162000460ec588000e80002e1d8b00ec588000583b1562d78d16bc58b5e145af062d77d16bbd8005703b1562d70d
    else
      if x < 6 then
        if x < 5 then
          0xec6707633c004d8002610ec6707633c004c0002550ec6707633c004a8002490ec6707633c004901d8cf002628bf2583b19e2fc7d17e3d8007403b19e2fc7517e39800710003722fc6f17e348763383b19e2fc6d17e358006e00035a1d8ce0ec678006b0003421d8ce0ec678006800032a1d8ce0ec67800650003121d8ce0ec678006203b19e2fc4517e218004703b19e2fc3d17e1d800440001da1d8ce0ec68800fb03b19e000ec000708763383b1a2003e00ec67800380001aa1d8ce0ec68800f503b19e000d4000648763383b1a2003c8
        else
          0x1b0ca8d864c3b2681d92f1aed68d76ac002b8001451aecb8d76443b25c001391aec78d76243b25c001391ad878d6c243b25c0008f18b3b8c59c43b1dc1d8ef0003b07638c61b8a30dc30014e07638c61aea30d73000e20763746134e309a1184cf8c2664002b800145184c28c260c3b1b81d8dd184b78c25a4002581d8dd1844b8c2244001680039d1843f8c21e43b1b41d8dd1843f8c21e40013800079184368c21ac3b1b80009d1833e8c19ec3b1b8000850ec6e07636c007081d8cf17e628bf30c005380028517e5b8bf2c43b19c0026d
      else
        if x < 7 then
          0x2a8765183b28e000540ec9e8d979c6cbc2365df1b2ec800b283b27a365671b2b08009a83b27a365571b2a88009486ca9a3654b001238764f06ca7a3653b0012f8764f03b27a3653f1b29c8009786ca5a3652b001238764f03b276002471b2940764f46c94e364a1000d50d91f46c8f60019f0ec9e0764f46c8be364590009f0003ac3b2781d93d0007500037c3b2781d93d0006f00034c3b278000c70ec9e000cac3b2740002b0ec9e0764f4000540001f0ec9e0764f40003c000130ec9e0764f400024001f71b1468d8a2c3b26800203
        else
          0xe38f3cbc79e521d9a20008a8f2cd4796661d9a00ecd08f22dc7916200114000848f22b4791561d9a00ecaa8dee9c6f74237b9f1bdcc800a986f66a37b330012f8765503b2aa37b371bd988009786f63a37b1b001238765503b2aa005471bd8e0dec146f6060025f0ecaa0765546f5de37ae9001230765546f5ae37ad1000ff0deb3c6f592004f31bd638deb043b2a40019f0ecaa0765540033c1d9530024f00064c6f4da37a6b0ecaa07654c0003e378361bbf68ddfac0000e1d9540eca38db4546da2600114000308da89c6d4421d946
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1f25f8f92e4003a21d9b20ecda8007447c9781d9b3002688f92f83b3663e4bd1f25d8007400023a1d9b20ecd9800470002221d9b20ecd98004400020a1d9b20ecd9800410001f21d9b20ecd98003e0001c23e43f1f21c8766c8000ba1d9b2001ae8766d03b3660005c000288766c83b36600050000228766c83b366000440000a8f8fdc7c7e21d9b20ecd88f8ebc7c752002a61f1b68f8dac0054e1d9b00012f8f8d547c6a61d9b0001298f8cb47c6561d9b01f0f68f87ac0030e1d9b00010d8f42bc7a1521d9a2000e98f3cdc79e621d9a2
        else
          0xe20767548014e400a1000ee0013443b3a4001d10ecea076754003a01d9d3002680007148013a4009b0ecea0006848010a400830ecea000624800da4006b0ecea0ff9547fca6000510ecea0ff8747fc36000211ff0a8ff84c3b3a80015d1fbdf8fdee43b394000b50ece507673400768000a91fb4f8fda643b3941d9b9000a50004fc3b3701d9b90009f0766e4002641d9b9000930766e4000fc1d9b9000390766cc7cb0a3e5830014e0766cc7cafa3e57b001480f95bc7cad2002790ecd90766d4004f23e56c0ecd98f93147c986001dc
      else
        if x < 11 then
          0x211780767dc845ba422db211700767cc83b0a41d830014e0004443b3e4000e120e1f9070e43b3e441a7d20d3d80086c3b3e0000b320c4e90626c3b3e0000a70ecf807676c8137a409bb001530007cc811be408d90eced0007fc3b3b44089f2044c80061c3b3b4401d5200e9800a443b3a81d9d5200df9006e4004f01d9d5200b3900584802be401590014e100554802a6002910ecea1004f480276002790ecea0767548027e401390013c076754801ce400e1000ee001314801be400d90ece9000714801ba400db0ecea076754801be400d9
        else
          0x2420002843b4a4000950ed2907695400728000710ed29076954006e0000650ed29076954006c8000410ed2907695400680000350ed290000443b4a41da5500188121ab490d56001e70ed2807692c905aa482d300148000a14904de482690ed250009249045e482290ed2500089c8fb9a47dcb0ed240769248fa9e47d49000dd0008cc8f9aa47cd30ed2400089c8f99a47ccb0ed240769248f99e47cc9001130005a48f19e478c90ed210004b48f11e478890ed210005a48ec9e476490ed210767f400294000670ecfe0767dc845da422eb
    else
      if x < 14 then
        if x < 13 then
          0x24f888006bc3b4dc49f0f24f8480068c3b4dc0005f0ed3700014c3b4dc0002f0ed370769bc0005c1da6f24efa9277cc0002c1da532447292238c005c0488a724450800a043b4a41da55001409222883b4aa002752444d12225c91122002810ed2912223c91112002750ed2912221c91102002510ed291221dc910e2002510ed290008843b4a41da55002900008543b4a41da550028a0007c43b4a41da55002780007943b4a41da55002720007043b4a41da55002600006d43b4a41da550025a0006443b4a41da55002480006143b4a41da55
        else
          0xed500006bc99e0a4cf030ed50076a6c9948a4ca432651e9328ec002401da9b2650a93284c9941a4ca0b0007e076a6c991da4c8eb2647293238c000a8000252644b9322443b5341da7925373929b8494dbe4a6d90017012997494cb6002750ed3c1298f494c76002450ed3c1298d494c66002510ed3c0004043b4f0000f50ed3c0769dc007e8000d10ed3c12811c94082001df0ed3712803c94012001a30ed370769bc9401a4a00b000d1127f5c93fa20023324fe7927f243b4dc49f4724fa080077c3b4dc49f3f24f9c80074c3b4dc49f17
      else
        if x < 15 then
          0xed88000444a5a7a52d3b0ed88000414a5a6a52d330ed880003e4a5a5a52d2b0ed88076c44001d81db110006a000174a5a0a52d030ed88000144a59fa52cfb0ed88000114a59ea52cf30ed880000e4a59da52ceb0ed88076c44000281db1100004076c2ca591a52c8b0010114ae5ca572200233295c794ae243b61452b57295a880083c3b61452b4f295a480080c3b6140008f0ed85076c2ca52da5296b00035076aec9d2aa4e9530013a13a4fc9d272002750ed5d0009449d25e4e9290ed5d076aec9cd8a4e6c30006200074c99e6a4cf33
        else
          0x39076f9cbf1da5f8eb00033076f9c000541dbe70000f00004c3b7cc1dbe70000900001c3b7cc1dbe70000317c914be486001df0edf000017c3b7c01dbb32e28a97144c002285a4772d23880064c3b70c1db870006300001c3b70c1db710012a076dc4004901db710000400083cb194e58ca10edb5076c8ca7fca53fe329fee94ff6c005c053f9f29fcc800a943b644001310ed91000a44a5b7a52dbb0ed880009e4a5b5a52dab0ed88076c44004d81db1100130076c44004a8001c5296ba94b5cc3b6201db11000ca000474a5a8a52d43

private def payloadPage1 (x : Nat) : Nat :=
  if x < 23 then
    if x < 19 then
      if x < 17 then
        0x7e9942bcca1521dc3a30c73986384c31be618d930c6b9863443b8041dbeb2ffce97fe6cbff405fe372ff1897f8bcbfc521dbea0edf397eb94bf5c65fadd2fd6d800b283b7ce5fa652fd318009a83b7ce005532fd2b076f9cbf49a5fa4b00123076f9cbf46a5fa3300129076f9cbf45a5fa2b00123076f9cbf34a5f9a3000d5076f9cbf33a5f99b000cf076f9cbf2ea5f973000c9076f9cbf28a5f943000a5076f9cbf27a5f93b0009f076f9cbf26a5f93300099076f9cbf25a5f92b00093076f9c001d41dbe700069076f9cbf1ea5f8f3
      else
        if x < 18 then
          0xee311a0afcd0572001d10ee311a0adcd0562001c50ee3107718c002201dc630008207718c000b81dc5d002f099eb7ccf5b267ae40ee2e99eb9ccf5c267adf33d6c800b80cf48a67a43001228771703b8960056b335b300091ccd69e66b490ee2507712c00ad666b463352b99a9440033e1dc4a000ef996114cb0861dc400ee2099605ccb022001a2000ef995d14cae861dc400ee1d994d14ca686001200ee1d994cb4ca656000fc00072994c5cca6221dc3a0ee1d994c54ca626000e40002a9947dcca3e21dc3a0009099431cca1821dc3a
        else
          0x828773603b9b2001040007c8773603b9b2000f80002e8773603b9b20005c000288773603b9b200050000228773603b9b2000440001c8773603b9ae003383756f9bab64004661dcd20005f877348003ce1dcbc0ee5d8013980038a6c4df3626c8772c80038a6c49f3624c8772c8003721dcb20ee5a8012e03b966001b8000c49b11bcd88d21dcb20ee59800ce4d84706c21f3610c800084d842e6c2110ee591b07dcd83e200009360f79b07a43b9640009d0ee5600019c3b8d01dc69000331a0dfcd06f2002910ee311a0ddcd06e200285
    else
      if x < 21 then
        if x < 20 then
          0xee9c0000cc3ba701dd333adf29d6f8c005c0002793a8e79d47243ba541dd2b3a8c29d460c00538002613a8ab9d45443ba541dd2b3a83a9d41cc003a01dcf7388729c438ce21b071077388389c41bce20d21dcf6385739c2b84e15be70ad90ee790773d4e15ce70ae13856e1c2854e142670a0d385058773d03b9da701e7380f0800b80002c21dcec0ee6f9bd314de986002ca0ee6f8005280024e1dcde000338773783b9b26ec8737640800a703b9b26ec6f376348009e03b9b26ebb7375d88007103b9b26ebaf375d48006e00023a1dcd8
        else
          0x3bf4d9dfa54efd260022b0eeaa1df9d4efce677e6d3bf3580084c3baa877e653bf319df974efcb6002130eeaa0774ecec70a763833b1be9d8decec6ea763733b1b69d8dac002b81dd3b3b1669d8b2cec58a762c3000840774ecec43a7621b3b10a9d884cec41a7620b0004e0774e4ebcce75e613af2f9d7964005441dd393af0b9d7844ebc1e75e09001390774e4ebb8e75dc13aedf9d76e40048475d853aec180084c3ba701dd393aec39d76040042475d7d3aebd80084c3ba701dd393ae939d74840036475cbd3ae5d80054c3ba7000093
      else
        if x < 22 then
          0x40a2aa0514d0289a8144b0009607779d0266a8133340996a04cac001381ddcf3fd2a9fe94cff4901ddc73fa3a9fd1cc003887f3453f9a18009cc3bb881ddc33f9a29fcd0c00ae47f33d3f99d8009cc3bb887f0b53f85980030c3bb88001af3d9839ecc043bb0c000193d6be9eb5ec3bb081dd6d3cb6b9e5b44f2d981dd6d3cb439e5a04f2cf87960d3cb059e5814f2c06795fd3cafd8775b0f2a8a795433ca9e9e54ec3bad81dd673c87a9e43cc00484000f30eeb3077564f024e78121000e300002c3bab01dd59000051dfa94efd4677e9d
        else
          0x91877b500041e8c1a5460d1877a50004068c19d460cda30655183261de94000f5a30635183161de940ef4aa2fb5d17da28becf45f648001a83bd1e8bdb545ed9a2f6b517b560015c0003ca2f17d178b21de8e000b4a2ecfd176721de8e0ef2fa230f51187688c4044567a22b251158e88ac14455fa22ae43bcbc1de5b440daa206cc006c487f8743fc0a1fdfd0fef21de5642baaa15d4c0041e8574d42ba58778b10ae5a8572b000f58778b0000d61de2c0ef168001a9077ea83bf341df6a0efac3bc201de1141d7ba0ebc5075d81dde7
  else
    if x < 26 then
      if x < 24 then
        0x4f4c1800058000929e5dd4f2ed877ee03beee9a7254d3918009c92b72a95b934adc6a56e2c004561df304adc2a56e0c004261df304adbea56dec004261df304ad8ea56c6c003961df300ef97a56c752b636004ca4ac22a5610c000661df300ef98a5611d2b0820003249a5ea4d2ec00aa61df040ef81a4d1f5268f6001f20ef81a4d1d5268e69346d49a358007983be0a9343f49a1c8013c8000329237d491bd877be0002129225d4912d877be0000c292145490a1877be03bdb2905e7482f0a4177d20bb2002ca00015877b61202ea90173
      else
        if x < 25 then
          0xf0502afa7557d360022b0f03e0781f557cdeabe69000f10781f400966abe440f029aa4ed552766a93ad549d5800a983c09aa8a4754520aa28fd514720029c0f026aa287d51432002840f025aa263551316004b8000dcaa24b5512561e04c0f021aa06d550366a81ad540d5800570000f2a801f5400c8781080048e9ff2d4ff95877f203bf929ff2f4ff948009193fc7a9fe3b000c9877f213fbfa9fdfb000c9877f203bf769ec2d4f6158006e8003be9eb474f5a0877ee80035e9eb274f590a7ac7d3d6321dfba0efdda7a6353d3169e985
        else
          0x1288785f8000461e1785d953aeca857653ebb299001158785783c276b8fe55c7f1ae3f7571fb6b8fd55c7e98006003c26ab86c75c360ae1afd70d72b86b45c25aae12cd7095ab84ab0f09a0784c5705ceb82e15c16fae0b64005d4000ab0f0980001ec3c2600004b0f0980784bc00694002a75aee7ad77243c21c1e1115aee7ad772400b4cb575d5abad8007143c2181e10b5abaead5d6c009881e1095a9e7ad4f2400a34b14bf58a5c800b4c3c19c1e0cf588d6ac46ac002441e0a1572fbab97c4003e4001270f0502b94f55ca76000df
    else
      if x < 28 then
        if x < 27 then
          0x2102fcedd7e762bf3af5f9d4afce9d7e7421e19a0f0ceafcedd7e762bf3af5f9d4afce897e73ebf3995f9cbafce457e71ebf3890f0cd2fcc157e606bf2fd5f97d8786703c336bf3055f981afcbe03c33abf2f75f978afcba83c336bf2f55f979afcba17e5cabf2e35f96eafcb6c3c3381e19b5f962afcb0d7e570bf2675f930afc97d7e4b2bf2575f928afc93d7e4921e19a0f0c6af7f9d7bfc2bdfdf5efec800ba97be1abdf0b0012d8786303c316bdf0d5ef85801568002161e18c0f0c58010297a6aebd351001408785f97a66ebd331
        else
          0x720b480061c3c7941e3cb00003078da5bbfceddfe16efefb77f64005940019f6ef02b7780c3c6d0001d16ae4fb572643c5dc1e2f1000e8b571f0006121e2f00f1778000203c5ced56e56ab71800601a698ad34c369a5eb4d2ec3c5a01e2bd68ef3b47785a3bbed1dd90017533b55d9daa20020f0f1450788d5923cec91e1648efb2476400300c2367611b0800a043c3940024561197b08ca43c3941e1cb61196b08cac00488001a360402b0200c3c3601e1b1603ffb01fe40032c1e1ab60272b0138d809bac04db000c00786b58038ec01c1
      else
        if x < 29 then
          0xf26dbdea75ef536002120f25dbd5b95eadc6002ca000ffbd561deab021e4ba0f25abd379de9bc20029c000e8bd3115e98861e4b47a4c2bd260c000ba1e4b40f255bd1395e89c600180000338791900023a1e45e000888791783c8be00110000288791780008a1e45e0001c879178004eaecc5f7662c8790f83c87eecb4d765a58007003c862ebde775ef0800b28004beebd4575ea18790c0003a6ea947754a08790883c846ea93d7549d8007183c846ea7c5753e1ba9ef5d4f760002e7495bba4ac5d255ee92a974953ba4a843c814e416f
        else
          0x1fe94eff4a1001408794d83ca72002817fa463fd21dfe902002757fa3fbfd1e43ca6c002bf7f7e2bfbf0c3ca68002917f543bfaa043ca5c1e53100148bfaa09fd08efe8410008e8794b800466fe4e57f2718794b1fb76efdbb17edd7bf6ea43ca441e5237edbabf6dcdfb6dafdb6b7edb007948dfb62afdb137ed86bf6c2dfb600fda1f7ed0cbf685dfb422fda0f7ed048794883ca2afbfe77dff0800ba8004561e4da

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

def leftover : Clauses := (List.range 668).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1071 then (item (selector i)).2
  else remaining ((selector i - 1071) % 668)

def suffix : Clauses := (List.range 1739).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 668 ∧ suffix.length = 1739 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1071) % 668,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 668)),rfl⟩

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
    [[(60529,false),(60519,true)],
     [(62797,false),(60519,true)],
     [(62798,false)],
     [(60535,false),(60504,true),(62797,true),(62798,true)],
     [(63256,false),(60574,true)],
     [(63259,false)],
     [(60501,false),(63256,true),(63259,true),(60579,true)],
     [(63337,false),(60504,true)],
     [(63338,false)],
     [(63341,false),(60573,true)],
     [(63342,false)],
     [(60595,false),(63337,true),(63338,true),(63341,true),(63342,true)],
     [(63641,false)],
     [(63642,false),(60590,true)],
     [(60579,false),(63641,true),(63642,true),(60624,true)],
     [(63825,false),(60595,true)],
     [(63826,false)],
     [(60606,false),(63825,true),(63826,true)],
     [(63848,false),(60595,true)],
     [(63851,false)],
     [(60586,false),(63848,true),(63851,true),(60632,true)],
     [(60631,false),(60585,true),(63848,true),(63851,true)],
     [(64937,false)],
     [(64938,false),(60667,true)],
     [(60650,false),(64937,true),(64938,true),(60709,true)],
     [(60710,false),(60649,true),(64937,true),(64938,true)],
     [(65169,true),(62214,false),(62117,false)],
     [(65169,false),(62226,true)],
     [(65188,false)],
     [(65191,false),(60714,true)],
     [(60734,false),(65188,true),(65191,true)],
     [(65501,false),(60731,true)],
     [(65502,false)],
     [(60740,false),(65501,true),(65502,true)],
     [(65508,false),(60731,true)],
     [(65511,false)],
     [(60755,false),(65508,true),(65511,true)],
     [(60574,false),(60867,true)],
     [(60732,false),(60922,true)],
     [(60942,false),(60740,true)],
     [(68004,true),(60619,false),(62214,false)],
     [(68005,false)],
     [(68006,false),(60620,true)],
     [(68004,false),(60968,true)],
     [(60967,false),(68005,true),(68006,true)],
     [(68117,false),(60755,true)],
     [(68118,false)],
     [(68121,false),(62117,true)],
     [(68122,false)],
     [(60922,false),(68117,true),(68118,true),(68121,true),(68122,true),(60974,true)],
     [(68293,false)],
     [(68294,false),(60929,true)],
     [(60765,false),(68293,true),(68294,true),(60974,true)],
     [(60973,false),(60766,true),(68293,true),(68294,true)],
     [(60649,false),(61018,true)],
     [(62117,false),(62345,true)],
     [(71757,false)],
     [(71758,false),(62330,true)],
     [(61159,false),(71757,true),(71758,true),(61192,true)],
     [(72136,false)],
     [(72139,false)],
     [(62330,false),(72136,true),(72139,true),(62395,true)],
     [(75308,false),(60606,true)],
     [(75311,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1711

-- cert29 section SumBatch1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1711 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
open Maths.Counterexample
open MinorDictionary1711 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1711 (db)
open ProductTrace1711 (selector remaining)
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
  4512 ≤ q.core ∧ q.core ≤ 6250 ∧ q.index < 668 ∧
    selector (q.core - 4512) = 1071 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4512 ≤ n ∧ n ≤ 6250 ∧ selector (n - 4512) = 1071 + k ∧
    ProductTrace1711.row (n - 4512) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1711.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 668))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1711.truth base B r) ProductTrace1711.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1711.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1711.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumOrder1711
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1711

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 1)) ++ (List.range' 3 1 ++ (List.range' 4 1 ++ List.range' 5 3))) ++ ((List.range' 8 2 ++ (List.range' 10 1 ++ List.range' 11 1)) ++ (List.range' 12 2 ++ (List.range' 14 1 ++ List.range' 15 1)))) ++ (((List.range' 16 1 ++ (List.range' 17 2 ++ List.range' 19 1)) ++ (List.range' 20 2 ++ (List.range' 22 1 ++ List.range' 23 1))) ++ ((List.range' 24 1 ++ (List.range' 25 1 ++ List.range' 26 2)) ++ (List.range' 28 3 ++ (List.range' 31 1 ++ List.range' 32 1)))))

def packet1 : List Nat :=
  ((((List.range' 33 1 ++ (List.range' 34 2 ++ List.range' 36 1)) ++ (List.range' 37 1 ++ (List.range' 38 1 ++ List.range' 39 1))) ++ ((List.range' 40 1 ++ (List.range' 41 1 ++ List.range' 42 1)) ++ (List.range' 43 1 ++ (List.range' 44 1 ++ List.range' 45 1)))) ++ (((List.range' 46 1 ++ (List.range' 47 1 ++ List.range' 48 2)) ++ (List.range' 50 2 ++ (List.range' 52 14 ++ List.range' 66 8))) ++ ((List.range' 74 2 ++ (List.range' 76 4 ++ List.range' 80 45)) ++ (List.range' 125 10 ++ (List.range' 135 2 ++ List.range' 137 2)))))

def packet2 : List Nat :=
  ((((List.range' 139 4 ++ (List.range' 143 2 ++ List.range' 145 24)) ++ (List.range' 169 4 ++ (List.range' 173 15 ++ List.range' 188 3))) ++ ((List.range' 191 3 ++ (List.range' 194 5 ++ List.range' 199 26)) ++ (List.range' 225 7 ++ (List.range' 232 4 ++ List.range' 236 20)))) ++ (((List.range' 256 4 ++ (List.range' 260 3 ++ List.range' 263 3)) ++ (List.range' 266 2 ++ (List.range' 268 2 ++ List.range' 270 3))) ++ ((List.range' 273 5 ++ (List.range' 278 3 ++ List.range' 281 1)) ++ (List.range' 282 36 ++ (List.range' 318 13 ++ List.range' 331 8)))))

def packet3 : List Nat :=
  ((((List.range' 339 4 ++ (List.range' 343 2 ++ List.range' 345 4)) ++ (List.range' 349 6 ++ (List.range' 355 19 ++ List.range' 374 3))) ++ ((List.range' 377 1 ++ (List.range' 378 3 ++ List.range' 381 3)) ++ (List.range' 384 1 ++ (List.range' 385 2 ++ List.range' 387 23)))) ++ (((List.range' 410 2 ++ (List.range' 412 1 ++ List.range' 413 7)) ++ (List.range' 420 3 ++ (List.range' 423 4 ++ List.range' 427 3))) ++ ((List.range' 430 7 ++ (List.range' 437 2 ++ List.range' 439 1)) ++ (List.range' 440 9 ++ (List.range' 449 2 ++ List.range' 451 2)))))

def packet4 : List Nat :=
  ((((List.range' 453 17 ++ (List.range' 470 4 ++ List.range' 474 2)) ++ (List.range' 476 3 ++ (List.range' 479 2 ++ List.range' 481 4))) ++ ((List.range' 485 1 ++ (List.range' 486 10 ++ List.range' 496 3)) ++ (List.range' 499 3 ++ (List.range' 502 3 ++ List.range' 505 2)))) ++ (((List.range' 507 4 ++ (List.range' 511 1 ++ List.range' 512 1)) ++ (List.range' 513 4 ++ (List.range' 517 1 ++ List.range' 518 1))) ++ ((List.range' 519 2 ++ (List.range' 521 2 ++ List.range' 523 4)) ++ (List.range' 527 1 ++ (List.range' 528 1 ++ List.range' 529 2)))))

def packet5 : List Nat :=
  ((((List.range' 531 3 ++ (List.range' 534 4 ++ List.range' 538 1)) ++ (List.range' 539 2 ++ (List.range' 541 3 ++ List.range' 544 4))) ++ ((List.range' 548 7 ++ (List.range' 555 1 ++ List.range' 556 1)) ++ (List.range' 557 4 ++ (List.range' 561 4 ++ List.range' 565 2)))) ++ (((List.range' 567 4 ++ (List.range' 571 1 ++ List.range' 572 3)) ++ (List.range' 575 3 ++ (List.range' 578 2 ++ List.range' 580 1))) ++ ((List.range' 581 2 ++ (List.range' 583 2 ++ List.range' 585 5)) ++ (List.range' 590 2 ++ (List.range' 592 1 ++ List.range' 593 1)))))

def packet6 : List Nat :=
  ((((List.range' 594 1 ++ (List.range' 595 2 ++ List.range' 597 5)) ++ (List.range' 602 10 ++ (List.range' 612 2 ++ List.range' 614 2))) ++ ((List.range' 616 3 ++ (List.range' 619 1 ++ List.range' 620 1)) ++ (List.range' 621 1 ++ (List.range' 622 1 ++ List.range' 623 1)))) ++ (((List.range' 624 4 ++ (List.range' 628 2 ++ List.range' 630 2)) ++ (List.range' 632 1 ++ (List.range' 633 3 ++ List.range' 636 2))) ++ ((List.range' 638 2 ++ (List.range' 640 6 ++ List.range' 646 1)) ++ (List.range' 647 1 ++ (List.range' 648 3 ++ List.range' 651 2)))))

def packet7 : List Nat :=
  ((List.range' 653 2 ++ (List.range' 655 1 ++ List.range' 656 4)) ++ ((List.range' 660 1 ++ List.range' 661 3) ++ (List.range' 664 1 ++ List.range' 665 3)))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 668 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumColumns1711
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1711

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62328,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,5,2,3,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62113,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62329,![5,0,1,2,3,4]⟩,⟨62214,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62114,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨62117,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨62330,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumPilot1711
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1711

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 5,[⟨0,4512,6,false,false,60529⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60520,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨60539,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60519,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨60540,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 3,[⟨1,4515,6,false,false,60535⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60573,![0,1,2,3,5,4]⟩,⟨60575,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60579,![0,1,2,3,5,4]⟩,⟨60581,![0,1,2,3,5,4]⟩,⟨60583,![0,1,2,3,5,4]⟩,⟨60585,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60574,![0,1,2,3,5,4]⟩,⟨60576,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60580,![0,1,2,3,5,4]⟩,⟨60582,![0,1,2,3,5,4]⟩,⟨60584,![0,1,2,3,5,4]⟩,⟨60586,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 2,[⟨2,4518,2,true,true,60501⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60574,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,2,3,5,4]⟩,⟨60589,![0,1,2,3,5,4]⟩,⟨60591,![0,1,2,3,5,4]⟩,⟨60593,![0,1,2,3,5,4]⟩,⟨60595,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60573,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,2,3,5,4]⟩,⟨60590,![0,1,2,3,5,4]⟩,⟨60592,![0,1,2,3,5,4]⟩,⟨60594,![0,1,2,3,5,4]⟩,⟨60596,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 5,[⟨3,4523,6,false,false,60595⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 3 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,2,3,4,5]⟩,⟨62113,![0,1,2,3,4,5]⟩,⟨62114,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.face 1,[⟨52,4660,0,true,true,92662⟩,⟨53,4661,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨54,4662,5,false,false,18⟩,⟨55,4663,5,true,false,402⟩,⟨56,4664,6,true,true,60501⟩]⟩,
   ⟨.face 6,[⟨57,4667,5,true,false,426⟩]⟩,
   ⟨.face 16,[⟨58,4670,5,true,false,486⟩]⟩,
   ⟨.face 44,[⟨59,4675,5,false,false,78⟩]⟩,
   ⟨.face 46,[⟨60,4680,5,false,false,90⟩,⟨61,4681,6,false,false,60502⟩]⟩,
   ⟨.face 50,[⟨62,4686,5,false,false,114⟩,⟨63,4687,6,true,true,60501⟩]⟩,
   ⟨.face 54,[⟨64,4692,5,false,false,138⟩]⟩,
   ⟨.face 60,[⟨65,4699,5,false,false,174⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 52 14) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumStress1711
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1711

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame44 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 1,[⟨80,4736,3,false,false,10⟩,⟨81,4737,3,true,false,394⟩,⟨82,4738,6,true,true,60519⟩]⟩,
   ⟨.face 2,[⟨83,4739,3,false,false,16⟩,⟨84,4740,6,true,true,60519⟩]⟩,
   ⟨.face 3,[⟨85,4741,3,false,false,22⟩,⟨86,4742,6,true,true,60519⟩]⟩,
   ⟨.face 4,[⟨87,4745,3,false,false,28⟩]⟩,
   ⟨.face 16,[⟨88,4746,3,false,false,100⟩,⟨89,4747,3,true,false,484⟩,⟨90,4748,6,true,true,60519⟩]⟩,
   ⟨.face 17,[⟨91,4749,3,false,false,106⟩,⟨92,4750,3,true,false,490⟩,⟨93,4751,6,true,true,60519⟩]⟩,
   ⟨.face 18,[⟨94,4752,3,false,false,112⟩,⟨95,4753,3,true,false,496⟩,⟨96,4754,6,true,true,60519⟩]⟩,
   ⟨.face 19,[⟨97,4755,3,false,false,118⟩,⟨98,4756,3,true,false,502⟩,⟨99,4757,6,true,true,60519⟩]⟩,
   ⟨.face 22,[⟨100,4760,3,false,false,136⟩]⟩,
   ⟨.face 23,[⟨101,4763,3,false,false,142⟩]⟩,
   ⟨.face 32,[⟨102,4764,3,false,false,196⟩,⟨103,4765,6,true,true,60519⟩]⟩,
   ⟨.face 33,[⟨104,4766,3,false,false,202⟩,⟨105,4767,6,true,true,60519⟩]⟩,
   ⟨.face 34,[⟨106,4768,3,false,false,208⟩,⟨107,4769,6,true,true,60519⟩]⟩,
   ⟨.face 35,[⟨108,4770,3,false,false,214⟩,⟨109,4771,6,true,true,60519⟩]⟩,
   ⟨.face 36,[⟨110,4776,3,false,false,220⟩,⟨111,4777,6,true,true,60519⟩]⟩,
   ⟨.face 37,[⟨112,4780,3,false,false,226⟩]⟩,
   ⟨.face 38,[⟨113,4783,3,false,false,232⟩]⟩,
   ⟨.face 45,[⟨114,4785,2,false,true,97867⟩]⟩,
   ⟨.face 48,[⟨115,4786,3,false,false,292⟩,⟨116,4787,6,true,true,60519⟩]⟩,
   ⟨.face 49,[⟨117,4788,3,false,false,298⟩,⟨118,4789,6,true,true,60519⟩]⟩,
   ⟨.face 50,[⟨119,4790,3,false,false,304⟩,⟨120,4791,6,true,true,60519⟩]⟩,
   ⟨.face 51,[⟨121,4792,3,false,false,310⟩,⟨122,4793,6,true,true,60519⟩]⟩,
   ⟨.face 53,[⟨123,4796,6,true,true,60519⟩]⟩,
   ⟨.face 55,[⟨124,4799,3,false,false,334⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 80 45) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨62327,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61817,![1,2,3,4,5,0]⟩,⟨61977,![1,2,3,4,5,0]⟩,⟨62581,![1,2,3,4,5,0]⟩,⟨62585,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨61818,![1,2,3,4,5,0]⟩,⟨61978,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 52,[⟨665,6245,6,true,true,62107⟩]⟩,
   ⟨.face 53,[⟨666,6247,3,true,true,522822⟩]⟩,
   ⟨.face 55,[⟨667,6250,6,true,true,62107⟩]⟩]

theorem match174 : passed cols frame170 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 665 3) :=
  (batch columns_checked frame170_checked match174).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover44, ``cover174] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumPacked1711_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1711

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨60590,![0,1,2,4,5,3]⟩,⟨60600,![0,1,2,4,5,3]⟩,⟨60610,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60621,![0,1,2,3,5,4]⟩,⟨60623,![0,1,2,3,5,4]⟩,⟨60625,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60579,![0,1,2,4,5,3]⟩,⟨60589,![0,1,2,4,5,3]⟩,⟨60599,![0,1,2,4,5,3]⟩,⟨60609,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60622,![0,1,2,3,5,4]⟩,⟨60624,![0,1,2,3,5,4]⟩,⟨60626,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 4,[⟨4,4526,4,false,false,60579⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 4 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60586,![0,1,2,4,5,3]⟩,⟨60596,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨60616,![0,1,2,4,5,3]⟩,⟨60626,![0,1,2,4,5,3]⟩,⟨60630,![0,1,2,4,5,3]⟩,⟨60632,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60585,![0,1,2,4,5,3]⟩,⟨60595,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨60615,![0,1,2,4,5,3]⟩,⟨60625,![0,1,2,4,5,3]⟩,⟨60629,![0,1,2,4,5,3]⟩,⟨60631,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 0,[⟨5,4529,6,false,false,60606⟩]⟩,
   ⟨.column 4,[⟨6,4532,4,true,true,60586⟩,⟨7,4533,6,true,true,60631⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 5 3) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,3,4,5,2]⟩,⟨60625,![0,1,3,4,5,2]⟩,⟨60649,![0,1,3,4,5,2]⟩,⟨60667,![0,1,3,4,5,2]⟩,⟨60685,![0,1,3,4,5,2]⟩,⟨60697,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60708,![0,1,2,4,5,3]⟩,⟨60710,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,3,4,5,2]⟩,⟨60626,![0,1,3,4,5,2]⟩,⟨60650,![0,1,3,4,5,2]⟩,⟨60668,![0,1,3,4,5,2]⟩,⟨60686,![0,1,3,4,5,2]⟩,⟨60698,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60707,![0,1,2,4,5,3]⟩,⟨60709,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 4,[⟨8,4536,4,false,false,60650⟩,⟨9,4537,6,false,false,60710⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 2) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62225,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62226,![0,1,2,3,4,5]⟩,⟨60732,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60731,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 5,[⟨10,4539,4,true,false,65169⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 10 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def groups71 : List Group :=
  [⟨.face 17,[⟨331,5253,6,false,false,60732⟩]⟩,
   ⟨.face 20,[⟨332,5254,1,false,true,506⟩,⟨333,5255,6,false,false,60732⟩]⟩,
   ⟨.face 21,[⟨334,5256,6,false,false,60732⟩]⟩,
   ⟨.face 49,[⟨335,5260,6,false,false,60732⟩]⟩,
   ⟨.face 50,[⟨336,5263,6,false,false,60732⟩]⟩,
   ⟨.face 54,[⟨337,5266,6,false,false,60732⟩]⟩,
   ⟨.face 63,[⟨338,5271,1,true,true,368⟩]⟩]

theorem match71 : passed cols frame7 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 331 8) :=
  (batch columns_checked frame7_checked match71).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,2,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60727,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60729,![0,1,2,3,5,4]⟩,⟨60731,![0,1,2,3,5,4]⟩,⟨60733,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60713,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60728,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60730,![0,1,2,3,5,4]⟩,⟨60732,![0,1,2,3,5,4]⟩,⟨60734,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 5,[⟨11,4542,6,true,true,60734⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 11 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,2,3,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60724,![0,1,2,4,5,3]⟩,⟨60732,![0,1,2,4,5,3]⟩,⟨60740,![0,1,2,4,5,3]⟩,⟨60750,![0,1,2,4,5,3]⟩,⟨60756,![0,1,2,4,5,3]⟩,⟨60762,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60765,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,4,5,3]⟩,⟨60731,![0,1,2,4,5,3]⟩,⟨60739,![0,1,2,4,5,3]⟩,⟨60749,![0,1,2,4,5,3]⟩,⟨60755,![0,1,2,4,5,3]⟩,⟨60761,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60766,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 0,[⟨12,4545,6,false,false,60740⟩]⟩,
   ⟨.column 2,[⟨13,4548,6,true,true,60755⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 12 2) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60574,![0,2,3,4,5,1]⟩,⟨60714,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60867,![0,1,2,3,5,4]⟩,⟨60869,![0,1,2,3,5,4]⟩,⟨60871,![0,1,2,3,5,4]⟩,⟨60873,![0,1,2,3,5,4]⟩,⟨60875,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60573,![0,2,3,4,5,1]⟩,⟨60713,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60868,![0,1,2,3,5,4]⟩,⟨60870,![0,1,2,3,5,4]⟩,⟨60872,![0,1,2,3,5,4]⟩,⟨60874,![0,1,2,3,5,4]⟩,⟨60876,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 1,[⟨14,4549,1,true,true,60574⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 14 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,3,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60594,![0,2,3,4,5,1]⟩,⟨60732,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60873,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60916,![0,1,2,4,5,3]⟩,⟨60922,![0,1,2,4,5,3]⟩,⟨60926,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60929,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60593,![0,2,3,4,5,1]⟩,⟨60731,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60874,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60915,![0,1,2,4,5,3]⟩,⟨60921,![0,1,2,4,5,3]⟩,⟨60925,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60930,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 2,[⟨15,4550,2,true,true,60732⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 15 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,3,6,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60604,![0,2,3,4,5,1]⟩,⟨60740,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60883,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60936,![0,1,2,4,5,3]⟩,⟨60942,![0,1,2,4,5,3]⟩,⟨60946,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60949,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60603,![0,2,3,4,5,1]⟩,⟨60739,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60884,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60935,![0,1,2,4,5,3]⟩,⟨60941,![0,1,2,4,5,3]⟩,⟨60945,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60950,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 2,[⟨16,4551,6,false,false,60942⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 16 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,3,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60620,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60953,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60967,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60972,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60619,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60954,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60968,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60971,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 4,[⟨17,4555,1,false,false,68004⟩,⟨18,4556,6,false,false,60967⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 17 2) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,3,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60624,![0,2,3,4,5,1]⟩,⟨60756,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60901,![0,1,3,4,5,2]⟩,⟨60921,![0,1,3,4,5,2]⟩,⟨60941,![0,1,3,4,5,2]⟩,⟨60957,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60970,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60973,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60623,![0,2,3,4,5,1]⟩,⟨60755,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60902,![0,1,3,4,5,2]⟩,⟨60922,![0,1,3,4,5,2]⟩,⟨60942,![0,1,3,4,5,2]⟩,⟨60958,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60969,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60974,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 5,[⟨19,4561,5,false,false,60922⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 19 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,3,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60632,![0,2,3,4,5,1]⟩,⟨60766,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60909,![0,1,3,4,5,2]⟩,⟨60929,![0,1,3,4,5,2]⟩,⟨60949,![0,1,3,4,5,2]⟩,⟨60965,![0,1,3,4,5,2]⟩,⟨60973,![0,1,3,4,5,2]⟩,⟨60975,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60631,![0,2,3,4,5,1]⟩,⟨60765,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60910,![0,1,3,4,5,2]⟩,⟨60930,![0,1,3,4,5,2]⟩,⟨60950,![0,1,3,4,5,2]⟩,⟨60966,![0,1,3,4,5,2]⟩,⟨60974,![0,1,3,4,5,2]⟩,⟨60976,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 2,[⟨20,4564,2,false,false,60765⟩,⟨21,4565,6,false,false,60973⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 20 2) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,4,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60650,![0,2,3,4,5,1]⟩,⟨60796,![0,2,3,4,5,1]⟩,⟨60904,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60987,![0,1,3,4,5,2]⟩,⟨61005,![0,1,3,4,5,2]⟩,⟨61017,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61028,![0,1,2,4,5,3]⟩,⟨61030,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60649,![0,2,3,4,5,1]⟩,⟨60795,![0,2,3,4,5,1]⟩,⟨60903,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60988,![0,1,3,4,5,2]⟩,⟨61006,![0,1,3,4,5,2]⟩,⟨61018,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61027,![0,1,2,4,5,3]⟩,⟨61029,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 1,[⟨22,4566,1,false,false,60649⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 22 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61100,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62343,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62344,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62345,![0,1,2,3,4,5]⟩,⟨61099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 5,[⟨23,4567,4,false,true,62117⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 23 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def groups106 : List Group :=
  [⟨.face 0,[⟨502,5705,4,true,true,5⟩,⟨503,5706,6,false,false,61100⟩]⟩,
   ⟨.face 37,[⟨504,5709,4,true,true,227⟩]⟩]

theorem match106 : passed cols frame17 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 502 3) :=
  (batch columns_checked frame17_checked match106).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![1,2,4,8,12],
   fun i b => (if b then ![⟨60523,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61089,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61160,![0,1,2,4,5,3]⟩,⟨61170,![0,1,2,4,5,3]⟩,⟨61178,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61185,![0,1,2,3,5,4]⟩,⟨61189,![0,1,2,3,5,4]⟩,⟨61191,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60524,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61090,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61159,![0,1,2,4,5,3]⟩,⟨61169,![0,1,2,4,5,3]⟩,⟨61177,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61186,![0,1,2,3,5,4]⟩,⟨61190,![0,1,2,3,5,4]⟩,⟨61192,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 5,[⟨24,4570,5,false,false,61159⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 24 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61216,![0,1,2,4,5,3]⟩,⟨62392,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,4,5]⟩,⟨61230,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62348,![0,1,3,4,5,2]⟩,⟨62368,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61215,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61229,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 5,[⟨25,4573,0,true,true,62330⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def groups118 : List Group :=
  [⟨.face 9,[⟨528,5793,0,false,true,433⟩]⟩]

theorem match118 : passed cols frame19 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 528 1) :=
  (batch columns_checked frame19_checked match118).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![1,3,6,11,12],
   fun i b => (if b then ![⟨60605,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61124,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61313,![0,1,3,4,5,2]⟩,⟨61353,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61396,![0,1,2,4,5,3]⟩,⟨61406,![0,1,2,4,5,3]⟩,⟨61410,![0,1,2,4,5,3]⟩,⟨61412,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60606,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61123,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61314,![0,1,3,4,5,2]⟩,⟨61354,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61395,![0,1,2,4,5,3]⟩,⟨61405,![0,1,2,4,5,3]⟩,⟨61409,![0,1,2,4,5,3]⟩,⟨61411,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 4,[⟨26,4578,4,true,true,61313⟩,⟨27,4579,6,true,true,61411⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![1,3,8,9,11],
   fun i b => (if b then ![⟨60619,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62361,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61327,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61399,![0,1,3,4,5,2]⟩,⟨61415,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61433,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61438,![0,1,2,3,4,5]⟩]
        else ![⟨60620,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61328,![0,1,3,4,5,2]⟩,⟨62435,![0,1,3,4,5,2]⟩,⟨61400,![0,1,3,4,5,2]⟩,⟨61416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61434,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61437,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 0,[⟨28,4582,0,true,true,60619⟩]⟩,
   ⟨.column 5,[⟨29,4591,0,false,false,75892⟩,⟨30,4592,4,false,true,75903⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 28 3) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![1,4,5,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,1,2,3,4,5]⟩,⟨62447,![0,1,2,3,4,5]⟩,⟨61456,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62443,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61455,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 4,[⟨31,4593,0,true,true,62329⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 31 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![1,4,8,11,12],
   fun i b => (if b then ![⟨60649,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61192,![0,2,3,4,5,1]⟩,⟨61336,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61459,![0,1,3,4,5,2]⟩,⟨61477,![0,1,3,4,5,2]⟩,⟨61489,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61502,![0,1,2,4,5,3]⟩,⟨61504,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60650,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61191,![0,2,3,4,5,1]⟩,⟨61335,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61460,![0,1,3,4,5,2]⟩,⟨61478,![0,1,3,4,5,2]⟩,⟨61490,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61501,![0,1,2,4,5,3]⟩,⟨61503,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 0,[⟨32,4596,0,false,false,60650⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 32 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,5,8,11,12],
   fun i b => (if b then ![⟨60667,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61228,![0,2,3,4,5,1]⟩,⟨61374,![0,2,3,4,5,1]⟩,⟨61460,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61517,![0,1,3,4,5,2]⟩,⟨61533,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61546,![0,1,2,4,5,3]⟩,⟨61548,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60668,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61227,![0,2,3,4,5,1]⟩,⟨61373,![0,2,3,4,5,1]⟩,⟨61459,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61518,![0,1,3,4,5,2]⟩,⟨61534,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61545,![0,1,2,4,5,3]⟩,⟨61547,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 5,[⟨33,4602,4,false,true,78051⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 33 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![2,3,4,5,12],
   fun i b => (if b then ![⟨60713,![1,2,3,4,5,0]⟩,⟨61083,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61589,![0,1,2,3,5,4]⟩,⟨61591,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61593,![0,1,2,3,5,4]⟩,⟨61595,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60714,![1,2,3,4,5,0]⟩,⟨61084,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61590,![0,1,2,3,5,4]⟩,⟨61592,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61594,![0,1,2,3,5,4]⟩,⟨61596,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨34,4603,0,true,true,60713⟩]⟩,
   ⟨.column 5,[⟨35,4606,6,true,true,61596⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 34 2) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62487,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62488,![0,1,2,3,4,5]⟩,⟨61631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 5,[⟨36,4608,4,false,true,80227⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 36 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def groups145 : List Group :=
  [⟨.face 49,[⟨595,6013,6,true,true,61631⟩]⟩,
   ⟨.face 53,[⟨596,6016,6,true,true,61631⟩]⟩]

theorem match145 : passed cols frame26 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 595 2) :=
  (batch columns_checked frame26_checked match145).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![2,3,5,10,12],
   fun i b => (if b then ![⟨60731,![1,2,3,4,5,0]⟩,⟨61107,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61593,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61632,![0,1,2,4,5,3]⟩,⟨61638,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61642,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61645,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60732,![1,2,3,4,5,0]⟩,⟨61108,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61594,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61631,![0,1,2,4,5,3]⟩,⟨61637,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61641,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61646,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨37,4609,0,false,false,60732⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 37 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![2,3,5,11,12],
   fun i b => (if b then ![⟨60733,![1,2,3,4,5,0]⟩,⟨61109,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61595,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61634,![0,1,2,4,5,3]⟩,⟨61640,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61644,![0,1,2,4,5,3]⟩,⟨61646,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60734,![1,2,3,4,5,0]⟩,⟨61110,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61596,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61633,![0,1,2,4,5,3]⟩,⟨61639,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61643,![0,1,2,4,5,3]⟩,⟨61645,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 4,[⟨38,4614,6,true,true,61645⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 38 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![2,3,6,10,12],
   fun i b => (if b then ![⟨60739,![1,2,3,4,5,0]⟩,⟨61121,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61603,![0,1,3,4,5,2]⟩,⟨61631,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61654,![0,1,2,4,5,3]⟩,⟨61660,![0,1,2,4,5,3]⟩,⟨61666,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61669,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60740,![1,2,3,4,5,0]⟩,⟨61122,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61604,![0,1,3,4,5,2]⟩,⟨61632,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61653,![0,1,2,4,5,3]⟩,⟨61659,![0,1,2,4,5,3]⟩,⟨61665,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61670,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 5,[⟨39,4619,5,true,true,61631⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 39 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![2,3,8,10,12],
   fun i b => (if b then ![⟨60755,![1,2,3,4,5,0]⟩,⟨61143,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61617,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61659,![0,1,3,4,5,2]⟩,⟨61673,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61686,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61689,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60756,![1,2,3,4,5,0]⟩,⟨61144,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61618,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61660,![0,1,3,4,5,2]⟩,⟨61674,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61685,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61690,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨40,4620,6,false,false,61659⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 40 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![2,3,10,11,12],
   fun i b => (if b then ![⟨60765,![1,2,3,4,5,0]⟩,⟨61153,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61625,![0,1,3,4,5,2]⟩,⟨61645,![0,1,3,4,5,2]⟩,⟨61669,![0,1,3,4,5,2]⟩,⟨61683,![0,1,3,4,5,2]⟩,⟨61689,![0,1,3,4,5,2]⟩,⟨61691,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60766,![1,2,3,4,5,0]⟩,⟨61154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61626,![0,1,3,4,5,2]⟩,⟨61646,![0,1,3,4,5,2]⟩,⟨61670,![0,1,3,4,5,2]⟩,⟨61684,![0,1,3,4,5,2]⟩,⟨61690,![0,1,3,4,5,2]⟩,⟨61692,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 0,[⟨41,4623,0,true,true,60765⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 41 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![3,5,8,10,12],
   fun i b => (if b then ![⟨60921,![1,2,3,4,5,0]⟩,⟨61371,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61858,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61931,![0,1,3,4,5,2]⟩,⟨61943,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61954,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61957,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60922,![1,2,3,4,5,0]⟩,⟨61372,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61857,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61932,![0,1,3,4,5,2]⟩,⟨61944,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61953,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61958,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 0,[⟨42,4624,0,false,false,60922⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 42 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![3,5,10,11,12],
   fun i b => (if b then ![⟨60929,![1,2,3,4,5,0]⟩,⟨61379,![1,2,3,4,5,0]⟩,⟨61645,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61866,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61939,![0,1,3,4,5,2]⟩,⟨61951,![0,1,3,4,5,2]⟩,⟨61957,![0,1,3,4,5,2]⟩,⟨61959,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60930,![1,2,3,4,5,0]⟩,⟨61380,![1,2,3,4,5,0]⟩,⟨61646,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61865,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61940,![0,1,3,4,5,2]⟩,⟨61952,![0,1,3,4,5,2]⟩,⟨61958,![0,1,3,4,5,2]⟩,⟨61960,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 2,[⟨43,4625,2,true,true,61645⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 43 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![3,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61399,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61963,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61977,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61982,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61400,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61964,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61978,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61981,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 4,[⟨44,4627,1,true,true,87482⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 44 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![3,6,8,10,12],
   fun i b => (if b then ![⟨60941,![1,2,3,4,5,0]⟩,⟨61403,![1,2,3,4,5,0]⟩,⟨61659,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61882,![0,2,3,4,5,1]⟩,⟨61932,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61967,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61980,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61983,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60942,![1,2,3,4,5,0]⟩,⟨61404,![1,2,3,4,5,0]⟩,⟨61660,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61881,![0,2,3,4,5,1]⟩,⟨61931,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61968,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61979,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61984,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 5,[⟨45,4634,5,true,true,61932⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 45 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![3,8,9,10,11],
   fun i b => (if b then ![⟨60967,![1,2,3,4,5,0]⟩,⟨61433,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61912,![0,2,3,4,5,1]⟩,⟨62566,![0,2,3,4,5,1]⟩,⟨61978,![0,2,3,4,5,1]⟩,⟨61988,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61998,![0,1,2,3,4,5]⟩]
        else ![⟨60968,![1,2,3,4,5,0]⟩,⟨61434,![1,2,3,4,5,0]⟩,⟨62502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61911,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61977,![0,2,3,4,5,1]⟩,⟨61987,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61997,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 0,[⟨46,4637,6,false,false,61978⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 46 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![3,8,10,11,12],
   fun i b => (if b then ![⟨60973,![1,2,3,4,5,0]⟩,⟨61439,![1,2,3,4,5,0]⟩,⟨61689,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61918,![0,2,3,4,5,1]⟩,⟨61958,![0,2,3,4,5,1]⟩,⟨61984,![0,2,3,4,5,1]⟩,⟨61994,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61997,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60974,![1,2,3,4,5,0]⟩,⟨61440,![1,2,3,4,5,0]⟩,⟨61690,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61917,![0,2,3,4,5,1]⟩,⟨61957,![0,2,3,4,5,1]⟩,⟨61983,![0,2,3,4,5,1]⟩,⟨61993,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61998,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 0,[⟨47,4640,0,false,false,60974⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 47 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![5,8,9,10,12],
   fun i b => (if b then ![⟨61045,![1,2,3,4,5,0]⟩,⟨61543,![1,2,3,4,5,0]⟩,⟨61795,![1,2,3,4,5,0]⟩,⟨61953,![1,2,3,4,5,0]⟩,⟨62029,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62082,![0,2,3,4,5,1]⟩,⟨62090,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨61046,![1,2,3,4,5,0]⟩,⟨61544,![1,2,3,4,5,0]⟩,⟨61796,![1,2,3,4,5,0]⟩,⟨61954,![1,2,3,4,5,0]⟩,⟨62030,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62081,![0,2,3,4,5,1]⟩,⟨62089,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 0,[⟨48,4641,0,false,false,61046⟩]⟩,
   ⟨.column 4,[⟨49,4645,0,false,false,91400⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 48 2) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![5,8,10,11,12],
   fun i b => (if b then ![⟨61049,![1,2,3,4,5,0]⟩,⟨61547,![1,2,3,4,5,0]⟩,⟨61799,![1,2,3,4,5,0]⟩,⟨61957,![1,2,3,4,5,0]⟩,⟨62033,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62086,![0,2,3,4,5,1]⟩,⟨62094,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62097,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61050,![1,2,3,4,5,0]⟩,⟨61548,![1,2,3,4,5,0]⟩,⟨61800,![1,2,3,4,5,0]⟩,⟨61958,![1,2,3,4,5,0]⟩,⟨62034,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62085,![0,2,3,4,5,1]⟩,⟨62093,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62098,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 3,[⟨50,4650,3,true,true,61957⟩]⟩,
   ⟨.column 5,[⟨51,4656,4,false,true,91499⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 50 2) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62116,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62117,![0,1,2,3,4,5]⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.face 1,[⟨66,4700,4,true,true,11⟩,⟨67,4701,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨68,4702,4,true,true,29⟩]⟩,
   ⟨.face 5,[⟨69,4703,4,true,true,35⟩]⟩,
   ⟨.face 33,[⟨70,4706,4,true,true,203⟩]⟩,
   ⟨.face 37,[⟨71,4709,4,true,true,227⟩]⟩,
   ⟨.face 52,[⟨72,4712,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨73,4715,6,false,false,60504⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 66 8) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover7, ``cover71, ``cover8, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover106, ``cover18, ``cover19, ``cover118, ``cover20, ``cover21, ``cover22, ``cover23, ``cover24, ``cover25, ``cover26, ``cover145, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37, ``cover38, ``cover39, ``cover41] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame42 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62114,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,5,4]⟩,⟨62127,![0,1,2,3,5,4]⟩,⟨62129,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.face 17,[⟨74,4718,6,true,true,60515⟩]⟩,
   ⟨.face 52,[⟨75,4721,5,false,false,126⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 74 2) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62117,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,5,4]⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 33,[⟨76,4724,4,true,true,203⟩]⟩,
   ⟨.face 34,[⟨77,4727,6,false,false,60518⟩]⟩,
   ⟨.face 52,[⟨78,4730,4,true,true,221⟩]⟩,
   ⟨.face 54,[⟨79,4735,6,false,false,60518⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 76 4) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62136,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.face 10,[⟨125,4800,5,false,true,450⟩,⟨126,4801,6,false,false,60526⟩]⟩,
   ⟨.face 12,[⟨127,4804,6,false,false,60526⟩]⟩,
   ⟨.face 41,[⟨128,4807,6,false,false,60526⟩]⟩,
   ⟨.face 44,[⟨129,4810,5,true,true,78⟩,⟨130,4811,6,true,true,60525⟩]⟩,
   ⟨.face 46,[⟨131,4814,5,true,true,90⟩]⟩,
   ⟨.face 56,[⟨132,4817,5,true,true,150⟩]⟩,
   ⟨.face 58,[⟨133,4820,6,false,false,60526⟩]⟩,
   ⟨.face 60,[⟨134,4825,5,true,true,174⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 125 10) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 37,[⟨135,4828,3,false,false,226⟩]⟩,
   ⟨.face 55,[⟨136,4831,3,false,false,334⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 135 2) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,3,5,4]⟩,⟨62139,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,3,4,5]⟩,⟨60536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62116,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 9,[⟨137,4832,4,false,false,59⟩]⟩,
   ⟨.face 11,[⟨138,4835,6,true,true,60535⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 137 2) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,4,5,3]⟩,⟨62136,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨62155,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60567,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 25,[⟨139,4838,6,true,true,60567⟩]⟩,
   ⟨.face 57,[⟨140,4841,6,true,true,60567⟩]⟩,
   ⟨.face 58,[⟨141,4844,6,true,true,60567⟩]⟩,
   ⟨.face 60,[⟨142,4847,5,false,false,174⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 139 4) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62142,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60560,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60570,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨60559,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 42,[⟨143,4850,6,false,false,60570⟩]⟩,
   ⟨.face 57,[⟨144,4853,6,false,false,60570⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 143 2) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62157,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,3,4,5]⟩,⟨60573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 1,[⟨145,4854,2,true,true,9⟩,⟨146,4855,6,false,false,60574⟩]⟩,
   ⟨.face 2,[⟨147,4856,2,true,true,15⟩,⟨148,4857,6,false,false,60574⟩]⟩,
   ⟨.face 3,[⟨149,4858,2,true,true,21⟩,⟨150,4859,6,false,false,60574⟩,⟨151,4860,6,true,true,60573⟩]⟩,
   ⟨.face 16,[⟨152,4861,6,false,false,60574⟩]⟩,
   ⟨.face 17,[⟨153,4862,6,false,false,60574⟩]⟩,
   ⟨.face 18,[⟨154,4863,2,true,true,111⟩,⟨155,4864,6,false,false,60574⟩]⟩,
   ⟨.face 19,[⟨156,4865,2,true,true,117⟩,⟨157,4866,6,false,false,60574⟩]⟩,
   ⟨.face 30,[⟨158,4869,2,true,true,159⟩]⟩,
   ⟨.face 34,[⟨159,4872,6,false,false,60574⟩]⟩,
   ⟨.face 39,[⟨160,4875,2,true,true,213⟩]⟩,
   ⟨.face 48,[⟨161,4879,5,false,false,111252⟩,⟨162,4880,6,false,false,60574⟩]⟩,
   ⟨.face 50,[⟨163,4885,2,true,true,303⟩,⟨164,4886,6,false,false,60574⟩]⟩,
   ⟨.face 52,[⟨165,4889,6,false,false,60574⟩]⟩,
   ⟨.face 53,[⟨166,4892,2,true,true,297⟩]⟩,
   ⟨.face 55,[⟨167,4895,2,true,true,309⟩]⟩,
   ⟨.face 63,[⟨168,4900,2,true,true,357⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 145 24) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62112,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62159,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩,⟨62162,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 6,[⟨169,4901,5,false,false,42⟩,⟨170,4902,6,true,true,60579⟩]⟩,
   ⟨.face 7,[⟨171,4905,6,true,true,60579⟩]⟩,
   ⟨.face 54,[⟨172,4908,5,false,false,138⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 169 4) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62164,![0,1,2,3,5,4]⟩,⟨62165,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 0,[⟨173,4911,6,false,false,60586⟩]⟩,
   ⟨.face 6,[⟨174,4913,5,false,true,113691⟩]⟩,
   ⟨.face 33,[⟨175,4916,6,false,false,60586⟩]⟩,
   ⟨.face 34,[⟨176,4917,2,false,true,591⟩,⟨177,4918,2,true,true,207⟩,⟨178,4919,6,false,false,60586⟩]⟩,
   ⟨.face 45,[⟨179,4924,6,true,true,60585⟩]⟩,
   ⟨.face 46,[⟨180,4927,2,true,true,255⟩]⟩,
   ⟨.face 48,[⟨181,4931,2,true,true,291⟩]⟩,
   ⟨.face 50,[⟨182,4934,6,false,false,60586⟩]⟩,
   ⟨.face 52,[⟨183,4938,4,true,true,114062⟩,⟨184,4939,6,false,false,60586⟩]⟩,
   ⟨.face 54,[⟨185,4944,2,true,true,303⟩,⟨186,4945,6,false,false,60586⟩]⟩,
   ⟨.face 60,[⟨187,4950,2,true,true,339⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 173 15) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62183,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60617,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60624,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62162,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62178,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60618,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60623,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 21,[⟨188,4953,6,false,false,60624⟩]⟩,
   ⟨.face 22,[⟨189,4956,5,true,true,138⟩]⟩,
   ⟨.face 54,[⟨190,4959,6,false,false,60624⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 188 3) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62179,![0,1,2,4,5,3]⟩,⟨62184,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60619,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62170,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60620,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 37,[⟨191,4962,6,true,true,60625⟩]⟩,
   ⟨.face 38,[⟨192,4965,6,true,true,60625⟩]⟩,
   ⟨.face 60,[⟨193,4968,6,true,true,60625⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 191 3) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62188,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62165,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62182,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 32,[⟨194,4971,6,false,false,60632⟩]⟩,
   ⟨.face 49,[⟨195,4974,6,false,false,60632⟩]⟩,
   ⟨.face 54,[⟨196,4977,6,false,false,60632⟩]⟩,
   ⟨.face 56,[⟨197,4980,6,false,false,60632⟩]⟩,
   ⟨.face 60,[⟨198,4983,2,true,true,339⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 194 5) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,2,3,4,5]⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 1,[⟨199,4986,6,true,true,60633⟩]⟩,
   ⟨.face 5,[⟨200,4987,3,false,false,34⟩,⟨201,4988,6,true,true,60633⟩]⟩,
   ⟨.face 6,[⟨202,4989,3,false,false,40⟩,⟨203,4990,6,true,true,60633⟩]⟩,
   ⟨.face 7,[⟨204,4991,3,false,false,46⟩,⟨205,4992,6,false,false,60634⟩,⟨206,4993,6,true,true,60633⟩]⟩,
   ⟨.face 18,[⟨207,4996,6,true,true,60633⟩]⟩,
   ⟨.face 20,[⟨208,4997,3,false,false,124⟩,⟨209,4998,6,true,true,60633⟩]⟩,
   ⟨.face 21,[⟨210,4999,3,false,false,130⟩,⟨211,5000,6,true,true,60633⟩]⟩,
   ⟨.face 22,[⟨212,5001,3,false,false,136⟩,⟨213,5002,6,true,true,60633⟩]⟩,
   ⟨.face 23,[⟨214,5003,3,false,false,142⟩,⟨215,5004,6,true,true,60633⟩]⟩,
   ⟨.face 38,[⟨216,5011,3,false,false,232⟩,⟨217,5012,5,false,true,127583⟩,⟨218,5013,5,true,true,127582⟩,⟨219,5014,6,true,true,60633⟩]⟩,
   ⟨.face 39,[⟨220,5017,3,false,false,238⟩]⟩,
   ⟨.face 52,[⟨221,5021,5,true,true,127670⟩,⟨222,5022,6,true,true,60633⟩]⟩,
   ⟨.face 54,[⟨223,5025,3,false,false,328⟩]⟩,
   ⟨.face 55,[⟨224,5029,3,false,false,334⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 199 26) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,3,4,5]⟩,⟨60635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 9,[⟨225,5030,2,true,true,57⟩]⟩,
   ⟨.face 10,[⟨226,5031,2,true,true,63⟩]⟩,
   ⟨.face 24,[⟨227,5032,2,true,true,147⟩]⟩,
   ⟨.face 25,[⟨228,5033,2,true,true,153⟩]⟩,
   ⟨.face 26,[⟨229,5034,2,true,true,159⟩,⟨230,5035,6,false,false,60636⟩]⟩,
   ⟨.face 27,[⟨231,5036,2,true,true,165⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 225 7) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,3,4,5,2]⟩,⟨60577,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62191,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60646,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62194,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60645,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 13,[⟨232,5039,6,true,true,60645⟩]⟩,
   ⟨.face 14,[⟨233,5040,5,true,false,474⟩,⟨234,5041,6,true,true,60645⟩]⟩,
   ⟨.face 28,[⟨235,5044,6,true,true,60645⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 232 4) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62189,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62195,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 2,[⟨236,5049,6,false,false,60650⟩]⟩,
   ⟨.face 6,[⟨237,5052,6,false,false,60650⟩]⟩,
   ⟨.face 32,[⟨238,5055,6,false,false,60650⟩]⟩,
   ⟨.face 34,[⟨239,5058,6,false,false,60650⟩]⟩,
   ⟨.face 37,[⟨240,5061,6,false,false,60650⟩]⟩,
   ⟨.face 38,[⟨241,5062,3,false,true,616⟩,⟨242,5063,3,true,true,232⟩,⟨243,5064,6,false,false,60650⟩,⟨244,5065,6,true,true,60649⟩]⟩,
   ⟨.face 39,[⟨245,5068,3,true,true,238⟩]⟩,
   ⟨.face 45,[⟨246,5073,3,true,true,226⟩,⟨247,5074,6,false,false,60650⟩,⟨248,5075,6,true,true,60649⟩]⟩,
   ⟨.face 47,[⟨249,5078,3,true,true,238⟩]⟩,
   ⟨.face 52,[⟨250,5083,3,true,true,316⟩,⟨251,5084,6,false,false,60650⟩]⟩,
   ⟨.face 54,[⟨252,5087,6,false,false,60650⟩]⟩,
   ⟨.face 55,[⟨253,5092,3,true,true,334⟩]⟩,
   ⟨.face 60,[⟨254,5095,3,true,true,316⟩]⟩,
   ⟨.face 62,[⟨255,5098,6,false,false,60650⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 236 20) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62193,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 36,[⟨256,5101,6,true,true,60653⟩]⟩,
   ⟨.face 42,[⟨257,5102,6,true,true,60653⟩]⟩,
   ⟨.face 45,[⟨258,5105,6,true,true,60653⟩]⟩,
   ⟨.face 60,[⟨259,5108,2,false,false,339⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 256 4) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,3,4,5,2]⟩,⟨62169,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60664,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,3,4,5]⟩,⟨60663,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 13,[⟨260,5109,6,false,false,60664⟩]⟩,
   ⟨.face 14,[⟨261,5112,6,false,false,60664⟩]⟩,
   ⟨.face 44,[⟨262,5115,6,false,false,60664⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 260 3) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨60666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 18,[⟨263,5118,6,true,true,60665⟩]⟩,
   ⟨.face 22,[⟨264,5119,6,true,true,60665⟩]⟩,
   ⟨.face 55,[⟨265,5122,3,false,false,334⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 263 3) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,5,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,3,4,5,2]⟩,⟨62170,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62200,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60668,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60667,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 52,[⟨266,5126,4,false,false,135536⟩]⟩,
   ⟨.face 53,[⟨267,5130,4,false,false,135544⟩]⟩]

theorem match63 : passed cols frame63 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 266 2) :=
  (batch columns_checked frame63_checked match63).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover42, ``cover43, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61, ``cover62, ``cover63] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame64 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,4,5]⟩,⟨60669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 8,[⟨268,5131,6,false,false,60670⟩]⟩,
   ⟨.face 27,[⟨269,5132,2,true,true,165⟩]⟩]

theorem match64 : passed cols frame64 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 268 2) :=
  (batch columns_checked frame64_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,3,4,5,2]⟩,⟨60617,![0,1,3,4,5,2]⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62206,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60618,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62210,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 29,[⟨270,5135,6,true,true,60705⟩]⟩,
   ⟨.face 56,[⟨271,5138,6,true,true,60705⟩]⟩,
   ⟨.face 61,[⟨272,5141,6,true,true,60705⟩]⟩]

theorem match65 : passed cols frame65 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 270 3) :=
  (batch columns_checked frame65_checked match65).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60559,![0,1,3,4,5,2]⟩,⟨60619,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62200,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60708,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60560,![0,1,3,4,5,2]⟩,⟨60620,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,3,4,5,2]⟩,⟨62211,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60707,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 45,[⟨273,5146,4,true,true,275⟩,⟨274,5147,6,false,false,60708⟩]⟩,
   ⟨.face 46,[⟨275,5150,6,false,false,60708⟩]⟩,
   ⟨.face 52,[⟨276,5153,4,true,true,221⟩]⟩,
   ⟨.face 61,[⟨277,5156,6,false,false,60708⟩]⟩]

theorem match66 : passed cols frame66 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 273 5) :=
  (batch columns_checked frame66_checked match66).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62208,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60710,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62212,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60709,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 48,[⟨278,5159,6,true,true,60709⟩]⟩,
   ⟨.face 53,[⟨279,5162,6,true,true,60709⟩]⟩,
   ⟨.face 62,[⟨280,5165,3,false,false,328⟩]⟩]

theorem match67 : passed cols frame67 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 278 3) :=
  (batch columns_checked frame67_checked match67).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62213,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,3,4,5,2]⟩,⟨62196,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62209,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 40,[⟨281,5168,6,false,false,60712⟩]⟩]

theorem match68 : passed cols frame68 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 281 1) :=
  (batch columns_checked frame68_checked match68).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 1,[⟨282,5169,1,true,false,392⟩,⟨283,5170,6,true,true,60713⟩]⟩,
   ⟨.face 4,[⟨284,5171,6,true,true,60713⟩]⟩,
   ⟨.face 5,[⟨285,5172,1,true,false,416⟩,⟨286,5173,6,true,true,60713⟩]⟩,
   ⟨.face 8,[⟨287,5174,1,true,false,434⟩,⟨288,5175,6,true,true,60713⟩]⟩,
   ⟨.face 9,[⟨289,5176,1,true,false,440⟩,⟨290,5177,6,true,true,60713⟩]⟩,
   ⟨.face 12,[⟨291,5178,1,true,false,458⟩,⟨292,5179,6,true,true,60713⟩]⟩,
   ⟨.face 13,[⟨293,5180,6,true,true,60713⟩]⟩,
   ⟨.face 32,[⟨294,5181,1,true,false,578⟩,⟨295,5182,6,true,true,60713⟩]⟩,
   ⟨.face 33,[⟨296,5183,1,true,false,584⟩,⟨297,5184,6,true,true,60713⟩]⟩,
   ⟨.face 36,[⟨298,5185,1,true,false,602⟩,⟨299,5186,6,true,true,60713⟩]⟩,
   ⟨.face 37,[⟨300,5187,1,true,false,608⟩,⟨301,5188,6,true,true,60713⟩]⟩,
   ⟨.face 40,[⟨302,5189,1,true,false,626⟩,⟨303,5190,6,true,true,60713⟩]⟩,
   ⟨.face 41,[⟨304,5191,1,true,false,632⟩,⟨305,5192,6,true,true,60713⟩]⟩,
   ⟨.face 44,[⟨306,5193,1,true,false,650⟩,⟨307,5194,6,true,true,60713⟩]⟩,
   ⟨.face 45,[⟨308,5195,1,true,false,656⟩,⟨309,5196,6,true,true,60713⟩]⟩,
   ⟨.face 49,[⟨310,5199,6,true,true,60713⟩]⟩,
   ⟨.face 51,[⟨311,5202,6,true,true,60713⟩]⟩,
   ⟨.face 52,[⟨312,5206,6,true,true,60713⟩]⟩,
   ⟨.face 53,[⟨313,5209,6,true,true,60713⟩]⟩,
   ⟨.face 54,[⟨314,5211,4,true,false,148557⟩]⟩,
   ⟨.face 55,[⟨315,5215,4,true,false,148561⟩,⟨316,5216,6,true,true,60713⟩]⟩,
   ⟨.face 63,[⟨317,5219,1,false,false,368⟩]⟩]

theorem match69 : passed cols frame69 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 282 36) :=
  (batch columns_checked frame69_checked match69).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62224,![0,1,2,3,4,5]⟩,⟨60728,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62115,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60727,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 1,[⟨318,5222,4,false,false,11⟩]⟩,
   ⟨.face 3,[⟨319,5223,4,false,false,23⟩,⟨320,5224,6,true,true,60727⟩]⟩,
   ⟨.face 6,[⟨321,5225,6,true,true,60727⟩]⟩,
   ⟨.face 7,[⟨322,5226,6,true,true,60727⟩]⟩,
   ⟨.face 34,[⟨323,5229,6,true,true,60727⟩]⟩,
   ⟨.face 35,[⟨324,5232,6,true,true,60727⟩]⟩,
   ⟨.face 38,[⟨325,5235,6,true,true,60727⟩]⟩,
   ⟨.face 39,[⟨326,5238,6,true,true,60727⟩]⟩,
   ⟨.face 46,[⟨327,5243,6,true,true,60727⟩]⟩,
   ⟨.face 50,[⟨328,5248,4,false,false,209⟩,⟨329,5249,6,true,true,60727⟩]⟩,
   ⟨.face 55,[⟨330,5252,6,true,true,60727⟩]⟩]

theorem match70 : passed cols frame70 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 318 13) :=
  (batch columns_checked frame70_checked match70).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62124,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62228,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60750,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,5,4]⟩,⟨62235,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60749,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 34,[⟨339,5274,6,true,true,60749⟩]⟩,
   ⟨.face 38,[⟨340,5279,5,false,false,42⟩]⟩,
   ⟨.face 52,[⟨341,5284,5,false,false,126⟩]⟩,
   ⟨.face 55,[⟨342,5289,5,false,false,144⟩]⟩]

theorem match72 : passed cols frame71 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 339 4) :=
  (batch columns_checked frame71_checked match72).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62125,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62224,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,2,3,5,4]⟩,⟨60745,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60752,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62229,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60746,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60751,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 51,[⟨343,5292,6,false,false,60752⟩]⟩,
   ⟨.face 54,[⟨344,5295,6,false,false,60752⟩]⟩]

theorem match73 : passed cols frame72 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 343 2) :=
  (batch columns_checked frame72_checked match73).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,2,4,5,3]⟩,⟨62226,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,4,5,3]⟩,⟨60760,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨60759,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 18,[⟨345,5298,1,false,false,98⟩]⟩,
   ⟨.face 49,[⟨346,5301,6,true,true,60765⟩]⟩,
   ⟨.face 52,[⟨347,5304,6,true,true,60765⟩]⟩,
   ⟨.face 54,[⟨348,5307,1,false,false,314⟩]⟩]

theorem match74 : passed cols frame73 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 345 4) :=
  (batch columns_checked frame73_checked match74).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,2,3,4,5]⟩,⟨60806,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62138,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60805,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 8,[⟨349,5310,4,false,false,53⟩]⟩,
   ⟨.face 11,[⟨350,5311,6,true,true,60805⟩]⟩,
   ⟨.face 42,[⟨351,5314,6,true,true,60805⟩]⟩,
   ⟨.face 43,[⟨352,5317,6,true,true,60805⟩]⟩,
   ⟨.face 46,[⟨353,5322,6,true,true,60805⟩]⟩,
   ⟨.face 58,[⟨354,5325,4,false,false,257⟩]⟩]

theorem match75 : passed cols frame74 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 349 6) :=
  (batch columns_checked frame74_checked match75).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60808,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60807,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 0,[⟨355,5326,3,true,true,4⟩]⟩,
   ⟨.face 1,[⟨356,5327,3,true,true,10⟩]⟩,
   ⟨.face 4,[⟨357,5330,6,false,false,60808⟩]⟩,
   ⟨.face 5,[⟨358,5333,6,false,false,60808⟩]⟩,
   ⟨.face 6,[⟨359,5336,6,false,false,60808⟩]⟩,
   ⟨.face 7,[⟨360,5339,6,false,false,60808⟩]⟩,
   ⟨.face 17,[⟨361,5340,3,true,true,106⟩]⟩,
   ⟨.face 19,[⟨362,5341,3,true,true,118⟩]⟩,
   ⟨.face 20,[⟨363,5344,6,false,false,60808⟩]⟩,
   ⟨.face 21,[⟨364,5347,6,false,false,60808⟩]⟩,
   ⟨.face 22,[⟨365,5350,6,false,false,60808⟩]⟩,
   ⟨.face 23,[⟨366,5353,6,false,false,60808⟩]⟩,
   ⟨.face 33,[⟨367,5354,3,true,true,202⟩]⟩,
   ⟨.face 37,[⟨368,5357,6,false,false,60808⟩]⟩,
   ⟨.face 49,[⟨369,5358,3,true,true,298⟩]⟩,
   ⟨.face 50,[⟨370,5359,3,true,true,304⟩]⟩,
   ⟨.face 51,[⟨371,5360,3,true,true,310⟩]⟩,
   ⟨.face 52,[⟨372,5363,6,false,false,60808⟩]⟩,
   ⟨.face 54,[⟨373,5366,6,false,false,60808⟩]⟩]

theorem match76 : passed cols frame75 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 355 19) :=
  (batch columns_checked frame75_checked match76).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,3,4,5,2]⟩,⟨62240,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62256,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,3,4,5]⟩,⟨60817,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 25,[⟨374,5367,6,true,true,60817⟩]⟩,
   ⟨.face 58,[⟨375,5370,6,true,true,60817⟩]⟩,
   ⟨.face 63,[⟨376,5375,1,false,false,368⟩]⟩]

theorem match77 : passed cols frame76 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 374 3) :=
  (batch columns_checked frame76_checked match77).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60844,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60854,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60746,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60853,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 59,[⟨377,5378,6,true,true,60853⟩]⟩]

theorem match78 : passed cols frame77 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 377 1) :=
  (batch columns_checked frame77_checked match78).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60856,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60855,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 0,[⟨378,5379,3,true,true,4⟩]⟩,
   ⟨.face 48,[⟨379,5380,3,true,true,292⟩]⟩,
   ⟨.face 49,[⟨380,5381,3,true,true,298⟩]⟩]

theorem match79 : passed cols frame78 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 378 3) :=
  (batch columns_checked frame78_checked match79).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,2,3,4,5]⟩,⟨60868,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62269,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60867,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 0,[⟨381,5382,6,true,true,60867⟩]⟩,
   ⟨.face 16,[⟨382,5383,2,false,false,99⟩]⟩,
   ⟨.face 33,[⟨383,5386,6,true,true,60867⟩]⟩]

theorem match80 : passed cols frame79 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 381 3) :=
  (batch columns_checked frame79_checked match80).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62217,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60890,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60887,![0,1,2,3,4,5]⟩,⟨62280,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60889,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 54,[⟨384,5389,5,false,false,138⟩]⟩]

theorem match81 : passed cols frame80 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 384 1) :=
  (batch columns_checked frame80_checked match81).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62166,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60912,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62286,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62287,![0,1,2,3,4,5]⟩,⟨60911,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 7,[⟨385,5390,6,false,false,60912⟩]⟩,
   ⟨.face 55,[⟨386,5393,6,false,false,60912⟩]⟩]

theorem match82 : passed cols frame81 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 385 2) :=
  (batch columns_checked frame81_checked match82).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,3,4,5]⟩,⟨60916,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62288,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60915,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 0,[⟨387,5394,2,false,false,3⟩,⟨388,5395,6,true,true,60915⟩]⟩,
   ⟨.face 1,[⟨389,5396,2,false,false,9⟩,⟨390,5397,6,true,true,60915⟩]⟩,
   ⟨.face 2,[⟨391,5398,2,false,false,15⟩]⟩,
   ⟨.face 3,[⟨392,5399,2,false,false,21⟩]⟩,
   ⟨.face 8,[⟨393,5402,2,false,false,51⟩]⟩,
   ⟨.face 9,[⟨394,5405,2,false,false,57⟩]⟩,
   ⟨.face 17,[⟨395,5406,2,false,false,105⟩]⟩,
   ⟨.face 19,[⟨396,5407,2,false,false,117⟩]⟩,
   ⟨.face 24,[⟨397,5410,2,false,false,147⟩]⟩,
   ⟨.face 25,[⟨398,5413,2,false,false,153⟩]⟩,
   ⟨.face 26,[⟨399,5416,2,false,false,159⟩]⟩,
   ⟨.face 27,[⟨400,5419,2,false,false,165⟩]⟩,
   ⟨.face 33,[⟨401,5422,2,false,false,201⟩]⟩,
   ⟨.face 38,[⟨402,5425,2,false,false,207⟩]⟩,
   ⟨.face 39,[⟨403,5428,2,false,false,213⟩]⟩,
   ⟨.face 48,[⟨404,5431,2,false,false,291⟩]⟩,
   ⟨.face 49,[⟨405,5434,2,false,false,297⟩]⟩,
   ⟨.face 52,[⟨406,5437,2,false,false,291⟩]⟩,
   ⟨.face 53,[⟨407,5439,5,false,true,195883⟩]⟩,
   ⟨.face 55,[⟨408,5442,2,false,false,309⟩]⟩,
   ⟨.face 63,[⟨409,5447,2,false,false,357⟩]⟩]

theorem match83 : passed cols frame82 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 387 23) :=
  (batch columns_checked frame82_checked match83).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,3,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62224,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,5,4]⟩,⟨62289,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60918,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62168,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60917,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 35,[⟨410,5452,6,true,true,60917⟩]⟩,
   ⟨.face 50,[⟨411,5456,4,false,false,196560⟩]⟩]

theorem match84 : passed cols frame83 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 410 2) :=
  (batch columns_checked frame83_checked match84).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,3,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62173,![0,2,3,4,5,1]⟩,⟨62226,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,4,5,3]⟩,⟨62292,![0,1,2,4,5,3]⟩,⟨62293,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 63,[⟨412,5463,6,true,true,60929⟩]⟩]

theorem match85 : passed cols frame84 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 412 1) :=
  (batch columns_checked frame84_checked match85).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62183,![0,2,3,4,5,1]⟩,⟨62233,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62280,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60951,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60958,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60952,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 20,[⟨413,5466,6,true,true,60957⟩]⟩,
   ⟨.face 23,[⟨414,5469,6,true,true,60957⟩]⟩,
   ⟨.face 38,[⟨415,5472,6,true,true,60957⟩]⟩,
   ⟨.face 50,[⟨416,5477,5,false,false,114⟩,⟨417,5478,6,true,true,60957⟩]⟩,
   ⟨.face 52,[⟨418,5481,5,false,false,126⟩]⟩,
   ⟨.face 55,[⟨419,5484,5,false,false,144⟩]⟩]

theorem match86 : passed cols frame85 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 413 7) :=
  (batch columns_checked frame85_checked match86).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover64, ``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumPacked1711_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1711

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame86 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62184,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62287,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60953,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60960,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62234,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60954,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60959,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 39,[⟨420,5487,6,false,false,60960⟩]⟩,
   ⟨.face 50,[⟨421,5490,4,true,true,209⟩]⟩,
   ⟨.face 55,[⟨422,5493,6,false,false,60960⟩]⟩]

theorem match87 : passed cols frame86 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 420 3) :=
  (batch columns_checked frame86_checked match87).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62299,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 38,[⟨423,5496,6,true,true,60965⟩]⟩,
   ⟨.face 51,[⟨424,5498,0,false,true,210339⟩]⟩,
   ⟨.face 52,[⟨425,5501,6,true,true,60965⟩]⟩,
   ⟨.face 55,[⟨426,5503,0,false,true,210355⟩]⟩]

theorem match88 : passed cols frame87 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 423 4) :=
  (batch columns_checked frame87_checked match88).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62237,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨60968,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60974,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,3,4,5,2]⟩,⟨62292,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60967,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60973,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 50,[⟨427,5506,6,false,false,60974⟩]⟩,
   ⟨.face 63,[⟨428,5512,1,true,true,368⟩,⟨429,5513,3,true,true,212338⟩]⟩]

theorem match89 : passed cols frame88 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 427 3) :=
  (batch columns_checked frame88_checked match89).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,4,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,4,5]⟩,⟨60978,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62238,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60977,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 7,[⟨430,5514,3,false,false,46⟩]⟩,
   ⟨.face 21,[⟨431,5515,3,false,false,130⟩]⟩,
   ⟨.face 22,[⟨432,5516,3,false,false,136⟩]⟩,
   ⟨.face 37,[⟨433,5519,6,true,true,60977⟩]⟩,
   ⟨.face 38,[⟨434,5522,6,true,true,60977⟩]⟩,
   ⟨.face 53,[⟨435,5525,6,true,true,60977⟩]⟩,
   ⟨.face 54,[⟨436,5528,6,true,true,60977⟩]⟩]

theorem match90 : passed cols frame89 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 430 7) :=
  (batch columns_checked frame89_checked match90).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60980,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,3,4,5]⟩,⟨60979,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 8,[⟨437,5529,2,true,true,51⟩,⟨438,5530,6,false,false,60980⟩]⟩]

theorem match91 : passed cols frame90 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 437 2) :=
  (batch columns_checked frame90_checked match91).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62245,![0,2,3,4,5,1]⟩,⟨60887,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 12,[⟨439,5531,6,false,false,61014⟩]⟩]

theorem match92 : passed cols frame91 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 439 1) :=
  (batch columns_checked frame91_checked match92).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61018,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62247,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62304,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62316,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61017,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 0,[⟨440,5536,6,true,true,61017⟩]⟩,
   ⟨.face 2,[⟨441,5541,6,true,true,61017⟩]⟩,
   ⟨.face 4,[⟨442,5543,5,false,false,221468⟩]⟩,
   ⟨.face 32,[⟨443,5546,6,true,true,61017⟩]⟩,
   ⟨.face 36,[⟨444,5547,3,false,false,220⟩,⟨445,5548,3,true,false,604⟩,⟨446,5549,6,true,true,61017⟩]⟩,
   ⟨.face 37,[⟨447,5552,6,true,true,61017⟩]⟩,
   ⟨.face 45,[⟨448,5555,6,true,true,61017⟩]⟩]

theorem match93 : passed cols frame92 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 440 9) :=
  (batch columns_checked frame92_checked match93).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62317,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62282,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 40,[⟨449,5556,2,false,true,627⟩,⟨450,5557,6,false,false,61022⟩]⟩]

theorem match94 : passed cols frame93 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 449 2) :=
  (batch columns_checked frame93_checked match94).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,2,3,4,5]⟩,⟨61034,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨62252,![0,2,3,4,5,1]⟩,⟨62286,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61033,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 15,[⟨451,5558,6,true,true,61033⟩]⟩,
   ⟨.face 62,[⟨452,5561,6,true,true,61033⟩]⟩]

theorem match95 : passed cols frame94 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 451 2) :=
  (batch columns_checked frame94_checked match95).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62253,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,2,3,4,5]⟩,⟨61035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 4,[⟨453,5562,3,false,true,412⟩,⟨454,5563,6,false,false,61036⟩]⟩,
   ⟨.face 5,[⟨455,5564,3,true,true,34⟩,⟨456,5565,6,false,false,61036⟩]⟩,
   ⟨.face 6,[⟨457,5566,3,true,true,40⟩,⟨458,5567,6,false,false,61036⟩]⟩,
   ⟨.face 7,[⟨459,5568,3,true,true,46⟩,⟨460,5569,6,false,false,61036⟩]⟩,
   ⟨.face 20,[⟨461,5570,3,true,true,124⟩,⟨462,5571,6,false,false,61036⟩]⟩,
   ⟨.face 21,[⟨463,5572,3,true,true,130⟩,⟨464,5573,6,false,false,61036⟩]⟩,
   ⟨.face 23,[⟨465,5574,6,false,false,61036⟩]⟩,
   ⟨.face 36,[⟨466,5577,3,true,true,220⟩]⟩,
   ⟨.face 37,[⟨467,5580,3,true,true,226⟩]⟩,
   ⟨.face 52,[⟨468,5583,3,true,true,316⟩]⟩,
   ⟨.face 55,[⟨469,5587,3,true,true,334⟩]⟩]

theorem match96 : passed cols frame95 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 453 17) :=
  (batch columns_checked frame95_checked match96).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,3,4,5]⟩,⟨61040,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61039,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 8,[⟨470,5588,6,true,true,61039⟩]⟩,
   ⟨.face 24,[⟨471,5589,6,true,true,61039⟩]⟩,
   ⟨.face 27,[⟨472,5590,2,false,false,165⟩]⟩,
   ⟨.face 59,[⟨473,5593,2,false,false,357⟩]⟩]

theorem match97 : passed cols frame96 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 470 4) :=
  (batch columns_checked frame96_checked match97).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62322,![0,1,2,3,4,5]⟩,⟨61046,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨62291,![0,2,3,4,5,1]⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61045,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 29,[⟨474,5594,6,false,false,61046⟩]⟩,
   ⟨.face 63,[⟨475,5597,1,true,true,368⟩]⟩]

theorem match98 : passed cols frame97 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 474 2) :=
  (batch columns_checked frame97_checked match98).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,5,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62201,![0,2,3,4,5,1]⟩,⟨62257,![0,2,3,4,5,1]⟩,⟨62292,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62322,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61050,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 52,[⟨476,5602,6,false,false,61050⟩]⟩,
   ⟨.face 63,[⟨477,5608,1,true,true,230766⟩,⟨478,5609,6,true,true,61049⟩]⟩]

theorem match99 : passed cols frame98 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 476 3) :=
  (batch columns_checked frame98_checked match99).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,5,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,2,3,4,5,1]⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61052,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62202,![0,2,3,4,5,1]⟩,⟨62258,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,3,4,5,2]⟩,⟨62322,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 56,[⟨479,5614,6,true,true,61051⟩]⟩,
   ⟨.face 63,[⟨480,5618,1,false,false,231532⟩]⟩]

theorem match100 : passed cols frame99 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 479 2) :=
  (batch columns_checked frame99_checked match100).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62212,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62316,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61078,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62268,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62320,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61077,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 38,[⟨481,5621,3,false,false,232⟩]⟩,
   ⟨.face 50,[⟨482,5624,6,true,true,61077⟩]⟩,
   ⟨.face 55,[⟨483,5628,3,false,false,334⟩]⟩,
   ⟨.face 60,[⟨484,5631,6,true,true,61077⟩]⟩]

theorem match101 : passed cols frame100 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 481 4) :=
  (batch columns_checked frame100_checked match101).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60858,![0,2,3,4,5,1]⟩,⟨60968,![0,2,3,4,5,1]⟩,⟨62318,![0,2,3,4,5,1]⟩,⟨62322,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61082,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60857,![0,2,3,4,5,1]⟩,⟨60967,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62327,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 63,[⟨485,5634,1,false,false,368⟩]⟩]

theorem match102 : passed cols frame101 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 485 1) :=
  (batch columns_checked frame101_checked match102).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,3,4,5]⟩,⟨62330,![0,1,2,3,4,5]⟩,⟨61084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 4,[⟨486,5635,6,false,false,61084⟩]⟩,
   ⟨.face 12,[⟨487,5636,6,false,false,61084⟩]⟩,
   ⟨.face 28,[⟨488,5639,6,false,false,61084⟩]⟩,
   ⟨.face 37,[⟨489,5642,0,true,true,217⟩]⟩,
   ⟨.face 44,[⟨490,5645,6,false,false,61084⟩]⟩,
   ⟨.face 45,[⟨491,5650,0,true,true,265⟩,⟨492,5651,6,false,false,61084⟩]⟩,
   ⟨.face 49,[⟨493,5656,0,true,true,289⟩]⟩,
   ⟨.face 53,[⟨494,5661,0,true,true,313⟩]⟩,
   ⟨.face 57,[⟨495,5666,0,true,true,337⟩]⟩]

theorem match103 : passed cols frame102 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 486 10) :=
  (batch columns_checked frame102_checked match103).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61086,![0,1,2,3,4,5]⟩]
        else ![⟨62111,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,2,3,4,5]⟩,⟨62333,![0,1,2,3,4,5]⟩,⟨62334,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61085,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 44,[⟨496,5673,5,false,false,78⟩]⟩,
   ⟨.face 53,[⟨497,5678,5,false,false,132⟩]⟩,
   ⟨.face 60,[⟨498,5687,5,false,false,174⟩]⟩]

theorem match104 : passed cols frame103 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 496 3) :=
  (batch columns_checked frame103_checked match104).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61093,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62338,![0,1,2,3,5,4]⟩,⟨62340,![0,1,2,3,5,4]⟩,⟨62342,![0,1,2,3,5,4]⟩,⟨61094,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 44,[⟨499,5692,6,false,false,61098⟩]⟩,
   ⟨.face 45,[⟨500,5697,6,false,false,61098⟩]⟩,
   ⟨.face 47,[⟨501,5704,6,false,false,61098⟩]⟩]

theorem match105 : passed cols frame104 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 499 3) :=
  (batch columns_checked frame104_checked match105).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61101,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61108,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61102,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62348,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62350,![0,1,2,3,4,5]⟩,⟨61107,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 20,[⟨505,5710,6,true,true,61107⟩]⟩,
   ⟨.face 49,[⟨506,5713,0,false,false,289⟩]⟩]

theorem match107 : passed cols frame105 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 505 2) :=
  (batch columns_checked frame105_checked match107).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨62117,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62345,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61110,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62347,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62349,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 36,[⟨507,5718,6,false,false,61110⟩]⟩,
   ⟨.face 44,[⟨508,5725,6,false,false,61110⟩]⟩,
   ⟨.face 49,[⟨509,5729,0,true,true,248638⟩]⟩,
   ⟨.face 53,[⟨510,5733,0,true,true,248678⟩]⟩]

theorem match108 : passed cols frame106 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 507 4) :=
  (batch columns_checked frame106_checked match108).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61111,![0,1,2,3,5,4]⟩,⟨62355,![0,1,2,3,5,4]⟩,⟨62357,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61122,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62334,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61112,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61121,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 33,[⟨511,5736,6,false,false,61122⟩]⟩]

theorem match109 : passed cols frame107 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 511 1) :=
  (batch columns_checked frame107_checked match109).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61117,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨62121,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62345,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62356,![0,1,2,3,5,4]⟩,⟨61118,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 35,[⟨512,5739,6,true,true,61123⟩]⟩]

theorem match110 : passed cols frame108 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 512 1) :=
  (batch columns_checked frame108_checked match110).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61094,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨61136,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61093,![0,1,2,4,5,3]⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61135,![0,1,2,4,5,3]⟩,⟨62362,![0,1,2,4,5,3]⟩,⟨61147,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61153,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 17,[⟨513,5742,6,false,false,61154⟩]⟩,
   ⟨.face 52,[⟨514,5745,6,false,false,61154⟩]⟩,
   ⟨.face 53,[⟨515,5748,0,false,true,697⟩,⟨516,5749,6,false,false,61154⟩]⟩]

theorem match111 : passed cols frame109 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 513 4) :=
  (batch columns_checked frame109_checked match111).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61156,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61155,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 37,[⟨517,5752,3,false,false,226⟩]⟩]

theorem match112 : passed cols frame110 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 517 1) :=
  (batch columns_checked frame110_checked match112).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,2,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61160,![0,1,2,3,4,5]⟩]
        else ![⟨62130,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,3,4,5]⟩,⟨62367,![0,1,2,3,4,5]⟩,⟨61159,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 37,[⟨518,5756,0,false,false,261412⟩]⟩]

theorem match113 : passed cols frame111 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 518 1) :=
  (batch columns_checked frame111_checked match113).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61172,![0,1,2,3,4,5]⟩]
        else ![⟨62132,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62375,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61171,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 44,[⟨519,5761,5,false,false,78⟩]⟩,
   ⟨.face 56,[⟨520,5766,5,false,false,150⟩]⟩]

theorem match114 : passed cols frame112 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 519 2) :=
  (batch columns_checked frame112_checked match114).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,4,8,11],
   fun i b => (if b then ![⟨62135,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61187,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61192,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62367,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62378,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62382,![0,1,2,3,5,4]⟩,⟨61188,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61191,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 32,[⟨521,5770,0,true,true,269686⟩]⟩,
   ⟨.face 45,[⟨522,5775,6,false,false,61192⟩]⟩]

theorem match115 : passed cols frame113 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 521 2) :=
  (batch columns_checked frame113_checked match115).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62344,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61206,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,3,5,4]⟩,⟨62385,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62388,![0,1,2,3,4,5]⟩,⟨61205,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 8,[⟨523,5776,4,true,true,53⟩,⟨524,5777,6,false,false,61206⟩]⟩,
   ⟨.face 40,[⟨525,5780,6,false,false,61206⟩]⟩,
   ⟨.face 43,[⟨526,5785,6,false,false,61206⟩]⟩]

theorem match116 : passed cols frame114 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 523 4) :=
  (batch columns_checked frame114_checked match116).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,5,8,11],
   fun i b => (if b then ![⟨62141,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62394,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61228,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62393,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61227,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 49,[⟨527,5790,6,true,true,61227⟩]⟩]

theorem match117 : passed cols frame115 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 527 1) :=
  (batch columns_checked frame115_checked match117).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame116 : Frame :=
  ⟨![1,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62391,![0,1,2,4,5,3]⟩,⟨62393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61232,![0,1,2,3,4,5]⟩]
        else ![⟨62142,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,3,4,5,2]⟩,⟨62369,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62388,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61231,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 44,[⟨529,5800,6,true,true,61231⟩]⟩,
   ⟨.face 57,[⟨530,5804,4,false,false,280096⟩]⟩]

theorem match119 : passed cols frame116 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 529 2) :=
  (batch columns_checked frame116_checked match119).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62357,![0,1,3,4,5,2]⟩,⟨62375,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61240,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61256,![0,1,2,3,4,5]⟩]
        else ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61239,![0,1,2,4,5,3]⟩,⟨62399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61255,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 29,[⟨531,5807,6,true,true,61255⟩]⟩,
   ⟨.face 41,[⟨532,5810,6,true,true,61255⟩]⟩,
   ⟨.face 60,[⟨533,5815,5,false,false,174⟩]⟩]

theorem match120 : passed cols frame117 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 531 3) :=
  (batch columns_checked frame117_checked match120).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨62149,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61117,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62388,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61258,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61118,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,1,2,4,5,3]⟩,⟨61247,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61257,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 8,[⟨534,5820,4,true,true,53⟩]⟩,
   ⟨.face 40,[⟨535,5823,6,false,false,61258⟩]⟩,
   ⟨.face 42,[⟨536,5828,6,false,false,61258⟩]⟩,
   ⟨.face 43,[⟨537,5831,6,false,false,61258⟩]⟩]

theorem match121 : passed cols frame118 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 534 4) :=
  (batch columns_checked frame118_checked match121).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61147,![0,1,3,4,5,2]⟩,⟨61193,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61273,![0,1,3,4,5,2]⟩,⟨61281,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61290,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61148,![0,1,3,4,5,2]⟩,⟨61194,![0,1,3,4,5,2]⟩,⟨62395,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61274,![0,1,3,4,5,2]⟩,⟨61282,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61289,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 25,[⟨538,5834,6,false,false,61290⟩]⟩]

theorem match122 : passed cols frame119 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 538 1) :=
  (batch columns_checked frame119_checked match122).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62401,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61292,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,3,4,5]⟩,⟨61291,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 3,[⟨539,5835,6,false,false,61292⟩]⟩,
   ⟨.face 63,[⟨540,5840,2,true,true,357⟩]⟩]

theorem match123 : passed cols frame120 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 539 2) :=
  (batch columns_checked frame120_checked match123).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨62159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61306,![0,1,2,3,4,5]⟩,⟨62414,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61308,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62332,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62411,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61305,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61307,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 7,[⟨541,5843,6,false,false,61308⟩]⟩,
   ⟨.face 21,[⟨542,5846,6,false,false,61308⟩]⟩,
   ⟨.face 33,[⟨543,5849,6,false,false,61308⟩]⟩]

theorem match124 : passed cols frame121 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 541 3) :=
  (batch columns_checked frame121_checked match124).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61314,![0,1,2,3,4,5]⟩]
        else ![⟨62161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62416,![0,1,2,3,5,4]⟩,⟨62417,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61313,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 41,[⟨544,5852,2,true,false,633⟩]⟩,
   ⟨.face 44,[⟨545,5857,2,false,false,243⟩]⟩,
   ⟨.face 45,[⟨546,5860,2,false,false,249⟩]⟩,
   ⟨.face 49,[⟨547,5863,6,false,false,61314⟩]⟩]

theorem match125 : passed cols frame122 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 544 4) :=
  (batch columns_checked frame122_checked match125).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62340,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61327,![0,1,2,3,5,4]⟩,⟨61331,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61336,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62419,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61328,![0,1,2,3,5,4]⟩,⟨61332,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61335,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 5,[⟨548,5868,0,true,true,25⟩,⟨549,5869,6,false,false,61336⟩]⟩,
   ⟨.face 38,[⟨550,5872,0,false,true,613⟩,⟨551,5873,6,false,false,61336⟩]⟩,
   ⟨.face 44,[⟨552,5876,6,false,false,61336⟩]⟩,
   ⟨.face 45,[⟨553,5879,6,false,false,61336⟩]⟩,
   ⟨.face 46,[⟨554,5884,6,false,false,61336⟩]⟩]

theorem match126 : passed cols frame123 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 548 7) :=
  (batch columns_checked frame123_checked match126).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61356,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61372,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61355,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62434,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62436,![0,1,2,3,4,5]⟩,⟨61371,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 53,[⟨555,5887,0,false,false,313⟩]⟩]

theorem match127 : passed cols frame124 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 555 1) :=
  (batch columns_checked frame124_checked match127).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62178,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61384,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61397,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61404,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62355,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62414,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61383,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61398,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61403,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 37,[⟨556,5890,6,false,false,61404⟩]⟩]

theorem match128 : passed cols frame125 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 556 1) :=
  (batch columns_checked frame125_checked match128).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61399,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61406,![0,1,2,3,4,5]⟩]
        else ![⟨62179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61400,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61405,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 17,[⟨557,5895,4,false,false,11⟩]⟩,
   ⟨.face 35,[⟨558,5900,6,true,true,61405⟩]⟩,
   ⟨.face 39,[⟨559,5903,6,true,true,61405⟩]⟩,
   ⟨.face 52,[⟨560,5906,4,false,false,221⟩]⟩]

theorem match129 : passed cols frame126 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 557 4) :=
  (batch columns_checked frame126_checked match129).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨62182,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61392,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62440,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61412,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61391,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61411,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 33,[⟨561,5909,6,false,false,61412⟩]⟩,
   ⟨.face 37,[⟨562,5912,6,false,false,61412⟩]⟩,
   ⟨.face 48,[⟨563,5917,2,true,true,291⟩,⟨564,5918,6,false,false,61412⟩]⟩]

theorem match130 : passed cols frame127 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 561 4) :=
  (batch columns_checked frame127_checked match130).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨61306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61474,![0,1,2,3,4,5]⟩]
        else ![⟨62191,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61305,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62453,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61473,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 41,[⟨565,5921,6,true,true,61473⟩]⟩,
   ⟨.face 60,[⟨566,5926,5,false,false,174⟩]⟩]

theorem match131 : passed cols frame128 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 565 2) :=
  (batch columns_checked frame128_checked match131).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨62192,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62374,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62441,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62454,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61478,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62451,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61477,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 36,[⟨567,5929,6,false,false,61478⟩]⟩,
   ⟨.face 44,[⟨568,5932,3,false,true,604⟩]⟩,
   ⟨.face 53,[⟨569,5935,3,true,true,322⟩]⟩,
   ⟨.face 55,[⟨570,5940,3,true,true,334⟩]⟩]

theorem match132 : passed cols frame129 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 567 4) :=
  (batch columns_checked frame129_checked match132).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62452,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61482,![0,1,2,3,4,5]⟩]
        else ![⟨62193,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62455,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61481,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 60,[⟨571,5945,2,false,false,339⟩]⟩]

theorem match133 : passed cols frame130 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 571 1) :=
  (batch columns_checked frame130_checked match133).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62382,![0,2,3,4,5,1]⟩,⟨61328,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61497,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61327,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62447,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62457,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61498,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 37,[⟨572,5947,3,true,true,352034⟩]⟩,
   ⟨.face 40,[⟨573,5950,0,true,true,241⟩]⟩,
   ⟨.face 46,[⟨574,5953,6,false,false,61502⟩]⟩]

theorem match134 : passed cols frame131 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 572 3) :=
  (batch columns_checked frame131_checked match134).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨61519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 18,[⟨575,5956,6,false,false,61520⟩]⟩,
   ⟨.face 24,[⟨576,5957,6,false,false,61520⟩]⟩,
   ⟨.face 41,[⟨577,5960,2,true,true,249⟩]⟩]

theorem match135 : passed cols frame132 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 575 3) :=
  (batch columns_checked frame132_checked match135).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨62434,![0,2,3,4,5,1]⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61525,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61544,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61526,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62467,![0,1,2,3,4,5]⟩,⟨61543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 24,[⟨578,5963,0,false,false,145⟩]⟩,
   ⟨.face 60,[⟨579,5966,6,true,true,61543⟩]⟩]

theorem match136 : passed cols frame133 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 578 2) :=
  (batch columns_checked frame133_checked match136).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61248,![0,2,3,4,5,1]⟩,⟨61400,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62468,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61572,![0,1,2,3,4,5]⟩]
        else ![⟨62207,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61247,![0,2,3,4,5,1]⟩,⟨61399,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62463,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61571,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 60,[⟨580,5969,4,true,false,653⟩]⟩]

theorem match137 : passed cols frame134 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 580 1) :=
  (batch columns_checked frame134_checked match137).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨62208,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62400,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62464,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61555,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61556,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 37,[⟨581,5972,3,false,true,610⟩,⟨582,5973,6,false,false,61574⟩]⟩]

theorem match138 : passed cols frame135 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 581 2) :=
  (batch columns_checked frame135_checked match138).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,2,3,4,5,1]⟩,⟨62455,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61561,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61576,![0,1,2,3,4,5]⟩]
        else ![⟨62209,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61562,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 60,[⟨583,5976,2,true,false,723⟩,⟨584,5977,6,true,true,61575⟩]⟩]

theorem match139 : passed cols frame136 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 583 2) :=
  (batch columns_checked frame136_checked match139).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![2,3,4,5,7],
   fun i b => (if b then ![⟨1,id⟩,⟨62328,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,1,2,3,4,5]⟩,⟨62471,![0,1,2,3,4,5]⟩,⟨61592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 6,[⟨585,5978,0,false,true,421⟩,⟨586,5979,6,false,false,61592⟩]⟩,
   ⟨.face 10,[⟨587,5980,6,false,false,61592⟩]⟩,
   ⟨.face 14,[⟨588,5981,6,false,false,61592⟩]⟩,
   ⟨.face 63,[⟨589,5986,0,true,true,373⟩]⟩]

theorem match140 : passed cols frame137 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 585 5) :=
  (batch columns_checked frame137_checked match140).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![2,3,4,5,10],
   fun i b => (if b then ![⟨62214,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,2,3,4,5]⟩,⟨61594,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62329,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61593,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 28,[⟨590,5991,6,false,false,61594⟩]⟩,
   ⟨.face 51,[⟨591,5997,0,true,true,377690⟩]⟩]

theorem match141 : passed cols frame138 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 590 2) :=
  (batch columns_checked frame138_checked match141).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61598,![0,1,2,3,4,5]⟩]
        else ![⟨62215,![1,2,3,4,5,0]⟩,⟨62331,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62473,![0,1,2,3,4,5]⟩,⟨62474,![0,1,2,3,4,5]⟩,⟨62475,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 63,[⟨592,6004,5,false,false,192⟩]⟩]

theorem match142 : passed cols frame139 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 592 1) :=
  (batch columns_checked frame139_checked match142).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62471,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62480,![0,1,2,3,5,4]⟩,⟨62482,![0,1,2,3,5,4]⟩,⟨61611,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61616,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62338,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61612,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 47,[⟨593,6009,6,true,true,61615⟩]⟩]

theorem match143 : passed cols frame140 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 593 1) :=
  (batch columns_checked frame140_checked match143).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62343,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61628,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62485,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62486,![0,1,2,3,4,5]⟩,⟨61627,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 2,[⟨594,6010,6,false,false,61628⟩]⟩]

theorem match144 : passed cols frame141 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 594 1) :=
  (batch columns_checked frame141_checked match144).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨61101,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62489,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62491,![0,1,2,3,4,5]⟩,⟨61638,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61102,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61637,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 22,[⟨597,6017,0,false,true,517⟩,⟨598,6018,6,false,false,61638⟩]⟩,
   ⟨.face 50,[⟨599,6021,0,false,true,685⟩,⟨600,6022,6,false,false,61638⟩]⟩,
   ⟨.face 63,[⟨601,6027,0,true,true,373⟩]⟩]

theorem match146 : passed cols frame142 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 597 5) :=
  (batch columns_checked frame142_checked match146).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![2,3,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62350,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62492,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61646,![0,1,2,3,4,5]⟩]
        else ![⟨62226,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62488,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61645,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 45,[⟨602,6036,6,true,true,61645⟩]⟩,
   ⟨.face 49,[⟨603,6040,0,false,false,391516⟩]⟩,
   ⟨.face 51,[⟨604,6045,6,false,false,61646⟩]⟩,
   ⟨.face 52,[⟨605,6052,0,false,false,391540⟩,⟨606,6053,0,true,false,391541⟩]⟩,
   ⟨.face 53,[⟨607,6059,0,false,false,391548⟩,⟨608,6060,6,false,false,61646⟩]⟩,
   ⟨.face 60,[⟨609,6067,6,true,true,61645⟩]⟩,
   ⟨.face 61,[⟨610,6075,0,true,false,391633⟩,⟨611,6076,6,true,true,61645⟩]⟩]

theorem match147 : passed cols frame143 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 602 10) :=
  (batch columns_checked frame143_checked match147).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨61111,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61654,![0,1,2,3,4,5]⟩]
        else ![⟨62228,![1,2,3,4,5,0]⟩,⟨61112,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62494,![0,1,2,3,5,4]⟩,⟨62496,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 23,[⟨612,6079,5,true,false,528⟩]⟩,
   ⟨.face 63,[⟨613,6084,5,false,false,192⟩]⟩]

theorem match148 : passed cols frame144 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 612 2) :=
  (batch columns_checked frame144_checked match148).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨62229,![1,2,3,4,5,0]⟩,⟨62353,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62486,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,3,5,4]⟩,⟨61649,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61650,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 33,[⟨614,6087,4,true,true,203⟩]⟩,
   ⟨.face 34,[⟨615,6090,6,false,false,61656⟩]⟩]

theorem match149 : passed cols frame145 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 614 2) :=
  (batch columns_checked frame145_checked match149).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨62231,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,3,4,5,2]⟩,⟨62488,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,4,5,3]⟩,⟨61664,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61663,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 48,[⟨616,6095,1,false,false,290⟩,⟨617,6096,6,true,true,61669⟩]⟩,
   ⟨.face 55,[⟨618,6099,6,true,true,61669⟩]⟩]

theorem match150 : passed cols frame146 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 616 3) :=
  (batch columns_checked frame146_checked match150).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨62242,![1,2,3,4,5,0]⟩,⟨62371,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62512,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62515,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62474,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 63,[⟨619,6104,5,true,true,192⟩]⟩]

theorem match151 : passed cols frame147 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 619 1) :=
  (batch columns_checked frame147_checked match151).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![2,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62522,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62525,![0,1,2,3,4,5]⟩,⟨61766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62384,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62485,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 43,[⟨620,6107,6,true,true,61765⟩]⟩]

theorem match152 : passed cols frame148 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 620 1) :=
  (batch columns_checked frame148_checked match152).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover119, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame149 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨61215,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62529,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,3,4,5]⟩,⟨61790,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61216,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62489,![0,2,3,4,5,1]⟩,⟨62508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61789,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 63,[⟨621,6112,0,true,true,373⟩]⟩]

theorem match153 : passed cols frame149 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 621 1) :=
  (batch columns_checked frame149_checked match153).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,5,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62394,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62531,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62533,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61800,![0,1,2,3,4,5]⟩]
        else ![⟨62257,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62510,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62527,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 49,[⟨622,6117,6,false,false,61800⟩]⟩]

theorem match154 : passed cols frame150 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 622 1) :=
  (batch columns_checked frame150_checked match154).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨61239,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62496,![0,2,3,4,5,1]⟩,⟨62515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61812,![0,1,2,3,4,5]⟩]
        else ![⟨62262,![1,2,3,4,5,0]⟩,⟨61240,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62534,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 63,[⟨623,6120,5,false,false,192⟩]⟩]

theorem match155 : passed cols frame151 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 623 1) :=
  (batch columns_checked frame151_checked match155).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62535,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 0,[⟨624,6121,3,false,false,4⟩,⟨625,6122,6,false,false,61816⟩]⟩,
   ⟨.face 38,[⟨626,6124,2,true,true,437822⟩]⟩,
   ⟨.face 46,[⟨627,6127,6,true,true,61815⟩]⟩]

theorem match156 : passed cols frame152 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 624 4) :=
  (batch columns_checked frame152_checked match156).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨62276,![1,2,3,4,5,0]⟩,⟨62413,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62537,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62550,![0,1,2,3,5,4]⟩,⟨62551,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 34,[⟨628,6130,6,false,false,61876⟩]⟩,
   ⟨.face 63,[⟨629,6135,2,true,true,357⟩]⟩]

theorem match157 : passed cols frame153 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 628 2) :=
  (batch columns_checked frame153_checked match157).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62558,![0,1,2,3,4,5]⟩,⟨61926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62556,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 0,[⟨630,6136,2,false,false,3⟩]⟩,
   ⟨.face 32,[⟨631,6139,6,true,true,61925⟩]⟩]

theorem match158 : passed cols frame154 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 630 2) :=
  (batch columns_checked frame154_checked match158).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![3,5,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62436,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62564,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61958,![0,1,2,3,4,5]⟩]
        else ![⟨62292,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62546,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62560,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 61,[⟨632,6146,6,true,true,61957⟩]⟩]

theorem match159 : passed cols frame155 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 632 1) :=
  (batch columns_checked frame155_checked match159).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62495,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61963,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61970,![0,1,2,3,4,5]⟩]
        else ![⟨62296,![1,2,3,4,5,0]⟩,⟨62438,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62555,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61964,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61969,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 19,[⟨633,6151,4,false,false,23⟩]⟩,
   ⟨.face 37,[⟨634,6154,4,false,false,227⟩]⟩,
   ⟨.face 38,[⟨635,6157,6,true,true,61969⟩]⟩]

theorem match160 : passed cols frame156 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 633 3) :=
  (batch columns_checked frame156_checked match160).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨62299,![1,2,3,4,5,0]⟩,⟨61391,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62558,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62567,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61976,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61392,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62551,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61975,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 50,[⟨636,6161,6,false,false,61976⟩]⟩,
   ⟨.face 63,[⟨637,6164,2,true,true,357⟩]⟩]

theorem match161 : passed cols frame157 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 636 2) :=
  (batch columns_checked frame157_checked match161).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨62301,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62552,![0,2,3,4,5,1]⟩,⟨62560,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61978,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61984,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62498,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61977,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61983,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 37,[⟨638,6167,1,false,false,224⟩]⟩,
   ⟨.face 52,[⟨639,6170,6,true,true,61983⟩]⟩]

theorem match162 : passed cols frame158 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 638 2) :=
  (batch columns_checked frame158_checked match162).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![4,5,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62568,![0,1,2,3,4,5]⟩,⟨62000,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62503,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61999,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 4,[⟨640,6171,6,true,true,61999⟩]⟩,
   ⟨.face 5,[⟨641,6172,6,true,true,61999⟩]⟩,
   ⟨.face 6,[⟨642,6173,6,true,true,61999⟩]⟩,
   ⟨.face 22,[⟨643,6174,3,false,false,136⟩,⟨644,6175,6,true,true,61999⟩]⟩,
   ⟨.face 23,[⟨645,6176,6,true,true,61999⟩]⟩]

theorem match163 : passed cols frame159 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 640 6) :=
  (batch columns_checked frame159_checked match163).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![4,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62002,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62536,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62569,![0,1,2,3,4,5]⟩,⟨62001,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 8,[⟨646,6177,6,false,false,62002⟩]⟩]

theorem match164 : passed cols frame160 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 646 1) :=
  (batch columns_checked frame160_checked match164).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![4,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62512,![1,2,3,4,5,0]⟩,⟨61867,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62038,![0,1,2,3,4,5]⟩]
        else ![⟨62309,![1,2,3,4,5,0]⟩,⟨62450,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61868,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62578,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62037,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 63,[⟨647,6180,5,false,false,192⟩]⟩]

theorem match165 : passed cols frame161 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 647 1) :=
  (batch columns_checked frame161_checked match165).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨62310,![1,2,3,4,5,0]⟩,⟨62451,![1,2,3,4,5,0]⟩,⟨62514,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62568,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62579,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62042,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62041,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 7,[⟨648,6183,6,false,false,62042⟩]⟩,
   ⟨.face 38,[⟨649,6186,6,false,false,62042⟩]⟩,
   ⟨.face 63,[⟨650,6189,3,true,true,334⟩]⟩]

theorem match166 : passed cols frame162 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 648 3) :=
  (batch columns_checked frame162_checked match166).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62550,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62046,![0,1,2,3,4,5]⟩]
        else ![⟨62311,![1,2,3,4,5,0]⟩,⟨62452,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62569,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62580,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62045,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 42,[⟨651,6192,6,true,true,62045⟩]⟩,
   ⟨.face 63,[⟨652,6195,2,false,false,357⟩]⟩]

theorem match167 : passed cols frame163 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 651 2) :=
  (batch columns_checked frame163_checked match167).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61893,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62574,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62062,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62457,![1,2,3,4,5,0]⟩,⟨62520,![1,2,3,4,5,0]⟩,⟨61894,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62061,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 44,[⟨653,6198,0,false,false,265⟩]⟩,
   ⟨.face 47,[⟨654,6199,6,true,true,62061⟩]⟩]

theorem match168 : passed cols frame164 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 653 2) :=
  (batch columns_checked frame164_checked match168).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![5,7,8,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨61525,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62586,![0,1,2,3,4,5]⟩,⟨62090,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61526,![1,2,3,4,5,0]⟩,⟨62529,![1,2,3,4,5,0]⟩,⟨62562,![1,2,3,4,5,0]⟩,⟨62573,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 63,[⟨655,6202,0,true,true,373⟩]⟩]

theorem match169 : passed cols frame165 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 655 1) :=
  (batch columns_checked frame165_checked match169).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![5,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62467,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62586,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,4,5]⟩]
        else ![⟨62322,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62533,![1,2,3,4,5,0]⟩,⟨62566,![1,2,3,4,5,0]⟩,⟨62577,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62585,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 44,[⟨656,6209,6,true,true,62097⟩]⟩,
   ⟨.face 53,[⟨657,6215,0,false,false,519552⟩]⟩,
   ⟨.face 57,[⟨658,6221,0,false,false,519600⟩]⟩,
   ⟨.face 60,[⟨659,6226,6,true,true,62097⟩]⟩]

theorem match170 : passed cols frame166 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 656 4) :=
  (batch columns_checked frame166_checked match170).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨62324,![1,2,3,4,5,0]⟩,⟨62468,![1,2,3,4,5,0]⟩,⟨61803,![1,2,3,4,5,0]⟩,⟨61963,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62582,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61804,![1,2,3,4,5,0]⟩,⟨61964,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62101,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 46,[⟨660,6229,6,false,false,62102⟩]⟩]

theorem match171 : passed cols frame167 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 660 1) :=
  (batch columns_checked frame167_checked match171).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61555,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62579,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,3,4,5]⟩]
        else ![⟨62325,![1,2,3,4,5,0]⟩,⟨61556,![1,2,3,4,5,0]⟩,⟨62535,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62583,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 23,[⟨661,6232,6,true,true,62103⟩]⟩,
   ⟨.face 54,[⟨662,6236,0,true,false,521537⟩,⟨663,6237,6,true,true,62103⟩]⟩]

theorem match172 : passed cols frame168 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 661 3) :=
  (batch columns_checked frame168_checked match172).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62326,![1,2,3,4,5,0]⟩,⟨61561,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62584,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61562,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62567,![1,2,3,4,5,0]⟩,⟨62580,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 58,[⟨664,6240,6,false,false,62106⟩]⟩]

theorem match173 : passed cols frame169 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 664 1) :=
  (batch columns_checked frame169_checked match173).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section SumComplete1711
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1711_00
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1711_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1711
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
  (Covers.append (Covers.append cover168 (Covers.append cover169 cover170)) (Covers.append (Covers.append cover171 cover172) (Covers.append cover173 cover174)))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered packet7_covered)))

theorem complete : Covers (List.range 668) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1711

-- cert29 section MultiArith1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1711

/-! Interpret the four determinant blocks of the point 1711 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1711 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1711.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1711.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1711.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1711.bindings base B r
  have low' : Trace414.Low (MinorProducts1711.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1711.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1711.truth base B r,MinorProducts1711.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1711.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1711.sound prod
    (SumBatch1711.all SumBatch1711.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section MultiEnd1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1711

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1711
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x563d28460,0x63920000) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1711

-- cert29 section Point1711Section
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1711Keys
-- cert29 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1711

/-! Qualitative permanence for all 6 signed applications of point 1711.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1711Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1711Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1711.required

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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1711Section

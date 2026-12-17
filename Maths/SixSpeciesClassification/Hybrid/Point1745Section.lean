import Maths.SixSpeciesClassification.Hybrid.DirectRefute1745
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
import Maths.SixSpeciesClassification.Hybrid.LastThreeConnective
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
import Maths.SixSpeciesClassification.Hybrid.PortfolioFinalKeys

-- cert38 section MultiRefute1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1745 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section MultiPrefix1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4588
def cramer : Clauses := (raw.drop 4588).take 246
def walls : Clauses := (raw.drop 4834).take 162
def columns : Clauses := (raw.drop 4996).take 186
def incidence : Clauses := (raw.drop 5182).take 2210
def gains : Clauses := (raw.drop 7392).take 677
def ordered : Clauses := (raw.drop 8069).take 97
def connected : Clauses := (raw.drop 8166).take 1506
def saturation : Clauses := (raw.drop 9672).take 63
def portfolios : Clauses := raw.drop 9735
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9736 ∧
    weak.length = 4588 ∧
    cramer.length = 246 ∧
    walls.length = 162 ∧
    columns.length = 186 ∧
    incidence.length = 2210 ∧
    gains.length = 677 ∧
    ordered.length = 97 ∧
    connected.length = 1506 ∧
    saturation.length = 63 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9736 := by decide +kernel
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
  refine join 4588 h0 ?_
  refine join 246 h1 ?_
  rw [List.drop_drop]
  refine join 162 h2 ?_
  rw [List.drop_drop]
  refine join 186 h3 ?_
  rw [List.drop_drop]
  refine join 2210 h4 ?_
  rw [List.drop_drop]
  refine join 677 h5 ?_
  rw [List.drop_drop]
  refine join 97 h6 ?_
  rw [List.drop_drop]
  refine join 1506 h7 ?_
  rw [List.drop_drop]
  refine join 63 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section MultiGraph1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1745.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section MultiPortfolio1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1745Resident
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1745 excludes subsets of the given
8-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1745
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (Portfolio1745Resident.group))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (Portfolio1745Resident.key) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine Portfolio1745Resident.not_saturated diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (Portfolio1745Resident.key) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (Portfolio1745Resident.key) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1745

-- cert38 section MultiTrace1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1745

/-! One group of 8 faces at point 1745. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62742,574883,622766,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1702,5482,6742,20602,23122,25642,26902,1722,5502,6762,20622,23142,25662,26922,28202,29462,1822,5602,6862,20722,23242,25762,
    27022,30802,1842,5622,6882,20742,23262,25782,27042,30822,28382,29642,35942,37202,1962,5742,7002,20862,23382,25902,27162,30942,
    42282,28442,29702,36002,37262,44822,2022,5802,7062,20922,23442,25962,27222,31002,42342,46122,28682,29942,36242,37502,45062,48842,
    28762,30022,36322,37582,45142,48922,2382,6162,7422,21282,23802,26322,27582,31362,42702,46482,61602,66642,2422,6202,7462,21322,
    23842,26362,27622,31402,42742,46522,61642,66682,443,1703,2963,4223,5483,6743,8003,9263,10523,11783,13043,14303,15563,16823,
    18083,19343,20603,21863,23123,24383,25643,26903,29423,346944,346945,346946,267564,267565,267566,188184,188185,188186,108804,108805,29424,29426,
    29428,30683,31943,33203,34463,35723,353244,353245,353246,273864,273865,273866,194484,194485,194486,115104,115105,35724,35726,35728,36983,354504,
    354505,354506,275124,275125,275126,195744,195745,195746,116364,116365,36984,36986,36987,38243,39503,40763,42023,43283,44543,45803,47063,48323,
    49583,50843,52103,53363,54623,55883,57143,58403,59663,60923,62183,63443,64703,65963,67223,68483,69743,71003,72263,73523,74783,76043,
    77303,78563,449,463,1723,2983,4243,5503,6763,8023,9283,10543,11803,13063,14323,15583,16843,18103,19363,20623,21883,23143,
    24403,25663,26923,28183,30703,31963,33223,34483,35743,354524,354525,354526,275144,275145,275146,195764,195765,195766,116384,116385,37004,37006,
    37007,38263,39523,40783,42043,43303,44563,45823,47083,48343,49603,50863,52123,53383,54643,55903,57163,58423,59683,60943,62203,63463,
    64723,65983,67243,68503,69763,71023,72283,73543,74803,76063,77323,78583,469,563,1823,3083,4343,5603,6863,8123,9383,10643,
    11903,13163,14423,15683,16943,18203,19463,20723,21983,23243,24503,25763,27023,28283,29543,30803,32063,33323,34583,37103,354624,354625,
    354626,275244,275245,275246,195864,195865,195866,116484,116485,37104,37106,37107,38363,39623,40883,42143,43403,44663,45923,47183,48443,49703,
    50963,52223,53483,54743,56003,57263,58523,59783,61043,62303,63563,64823,66083,67343,68603,69863,388644,388645,388646,309264,309265,309266,
    229884,229885,229886,150504,150505,71124,71126,71127,72383,73643,74903,76163,77423,78683,569,583,1843,3103,4363,5623,6883,8143,
    9403,10663,11923,13183,14443,15703,16963,18223,19483,20743,22003,23263,24523,25783,27043,28303,29563,30823,32083,33343,34603,35863,
    38383,39643,40903,42163,43423,44683,45943,47203,48463,49723,50983,52243,53503,54763,56023,57283,58543,59803,61063,62323,63583,64843,
    66103,67363,68623,69883,388664,388665,388666,309284,309285,309286,229904,229905,229906,150524,72403,73663,74923,76183,77443,78703,589,703,
    1963,3223,4483,5743,7003,8263,9523,10783,12043,13303,14563,15823,17083,18343,19603,20863,22123,23383,24643,25903,27163,28423,
    29683,30943,32203,33463,34723,35983,37243,38503,39763,41023,42283,43543,46063,47323,366104,366105,366106,286724,286725,286726,207344,207345,
    207346,127964,127965,127966,48584,48585,48586,48587,48588,49843,51103,52363,53623,54883,56143,57403,58663,59923,61183,62443,63703,64963,
    66223,67483,68743,70003,71263,72523,73783,75043,76303,77563,78823,709,763,2023,3283,4543,5803,7063,8323,9583,10843,12103,
    13363,14623,15883,17143,18403,19663,20923,22183,23443,24703,25963,27223,346004,346005,346006,266624,266625,266626,187244,187245,187246,107864,
    107865,107866,28484,28486,28487,28488,29743,31003,32263,33523,34783,36043,37303,38563,39823,41083,42343,43603,44863,46123,47383,49903,
    51163,52423,53683,54943,56203,57463,58723,59983,61243,62503,63763,65023,66283,67543,68803,70063,71323,72583,73843,75103,76363,77623,
    78883,769,1123,2383,3643,4903,6163,7423,8683,9943,11203,12463,13723,14983,16243,17503,18763,20023,21283,22543,23803,25063,
    26323,27583,28843,30103,31363,32623,33883,35143,36403,37663,38923,40183,41443,42703,43963,45223,46483,47743,49003,50263,51523,52783,
    54043,55303,56563,57823,59083,60343,61603,62863,64123,65383,66643,67903,69163,70423,72943,391724,391725,391726,312344,312345,312346,232964,
    232965,232966,153584,153586,74204,74205,74208,75463,76723,77983,79243,1129,1163,2423,3683,4943,6203,7463,8723,9983,11243,12503,
    13763,15023,16283,17543,18803,20063,21323,22583,23843,25103,26363,27623,28883,30143,31403,32663,33923,35183,36443,37703,38963,40223,
    41483,42743,44003,362784,362785,362786,283404,283405,283406,204024,204025,204026,124644,124645,124646,45264,45265,45267,45268,46523,47783,49043,
    50303,51563,52823,54083,55343,56603,57863,59123,60383,61643,62903,64163,65423,66683,67943,69203,70463,71723,72983,75503,76763,78023,
    79283,1169,33,2553,3813,5073,6333,7593,8853,10113,11373,12633,13893,15153,16413,17673,18933,20193,21453,22713,23973,25233,
    26493,27753,29013,30273,31533,32793,34053,35313,36573,37833,39093,40353,41613,42873,44133,45393,46653,47913,49173,50433,51693,52953,
    54213,55473,56733,57993,59253,60513,61773,63033,64293,65553,66813,68073,69333,70593,71853,73113,74373,75633,76893,78153,39,93,
    1353,2613,3873,6393,7653,8913,10173,11433,12693,13953,15213,16473,17733,18993,20253,21513,22773,24033,25293,26553,27813,29073,
    30333,31593,32853,34113,35373,36633,37893,39153,40413,41673,42933,44193,45453,46713,47973,49233,50493,51753,53013,54273,55533,56793,
    58053,59313,60573,61833,63093,64353,65613,66873,68133,69393,70653,71913,73173,74433,75693,76953,78213,99,113,1373,2633,3893,
    5153,7673,8933,10193,11453,12713,13973,15233,16493,17753,19013,20273,21533,22793,24053,25313,26573,27833,29093,30353,31613,32873,
    34133,35393,36653,37913,39173,40433,41693,42953,44213,45473,46733,47993,49253,50513,51773,53033,54293,55553,56813,58073,59333,60593,
    61853,63113,64373,65633,66893,68153,69413,70673,71933,73193,74453,75713,76973,78233,119,333,1593,2853,4113,5373,6633,7893,
    9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,26793,28053,29313,30573,31833,33093,34353,35613,36873,
    38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,54513,55773,57033,58293,59553,60813,62073,63333,64593,
    65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,373,1633,2893,4153,5413,6673,7933,9193,10453,11713,
    12973,14233,15493,16753,18013,19273,20533,21793,24313,25573,26833,28093,29353,30613,31873,33133,34393,35653,36913,38173,39433,40693,
    41953,43213,44473,45733,46993,48253,49513,50773,52033,53293,54553,55813,57073,58333,59593,60853,62113,63373,64633,65893,67153,68413,
    69673,70933,72193,73453,74713,75973,77233,78493,379,413,1673,2933,4193,5453,6713,7973,9233,10493,11753,13013,14273,15533,
    16793,18053,19313,20573,21833,23093,24353,26873,28133,29393,30653,31913,33173,34433,35693,36953,38213,39473,40733,41993,43253,44513,
    45773,47033,48293,49553,50813,52073,53333,54593,55853,57113,58373,59633,60893,62153,63413,64673,65933,67193,68453,69713,70973,72233,
    73493,74753,76013,77273,78533,419,433,1693,2953,4213,5473,6733,7993,9253,10513,11773,13033,14293,15553,16813,18073,19333,
    20593,21853,23113,24373,25633,28153,29413,30673,31933,33193,34453,35713,36973,38233,39493,40753,42013,43273,44533,45793,47053,48313,
    49573,50833,52093,53353,54613,55873,57133,58393,59653,60913,62173,63433,64693,65953,67213,68473,69733,70993,72253,73513,74773,76033,
    77293,78553,439,493,1753,3013,4273,5533,6793,8053,9313,10573,11833,13093,14353,15613,16873,18133,19393,20653,21913,23173,
    24433,25693,26953,28213,29473,31993,33253,34513,35773,37033,38293,39553,40813,42073,43333,44593,45853,47113,48373,49633,50893,52153,
    53413,54673,55933,57193,58453,59713,60973,62233,63493,64753,66013,67273,68533,69793,71053,72313,73573,74833,76093,77353,78613,499,
    673,1933,3193,4453,5713,6973,8233,9493,10753,12013,13273,14533,15793,17053,18313,19573,20833,22093,23353,24613,25873,27133,
    28393,29653,30913,32173,33433,34693,35953,37213,38473,39733,40993,43513,44773,46033,47293,48553,49813,51073,52333,53593,54853,56113,
    57373,58633,59893,61153,62413,63673,64933,66193,67453,68713,69973,71233,72493,73753,75013,76273,77533,78793,679,733,1993,3253,
    4513,5773,7033,8293,9553,10813,12073,13333,14593,15853,17113,18373,19633,20893,22153,23413,24673,25933,27193,28453,29713,30973,
    32233,33493,34753,36013,37273,38533,39793,41053,42313,43573,44833,47353,48613,49873,51133,52393,53653,54913,56173,57433,58693,59953,
    61213,62473,63733,64993,66253,67513,68773,70033,71293,72553,73813,75073,76333,77593,78853,739,973,2233,3493,4753,6013,7273,
    8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,21133,22393,23653,24913,26173,27433,28693,29953,31213,32473,33733,34993,
    36253,37513,38773,40033,41293,42553,43813,45073,46333,47593,48853,50113,51373,52633,53893,55153,56413,57673,58933,60193,62713,63973,
    65233,66493,67753,69013,70273,71533,72793,74053,75313,76573,77833,79093,979,1053,2313,3573,4833,6093,7353,8613,9873,11133,
    12393,13653,14913,16173,17433,18693,19953,21213,22473,23733,24993,26253,27513,28773,30033,31293,32553,33813,35073,36333,37593,38853,
    40113,41373,42633,43893,45153,46413,47673,48933,50193,51453,52713,53973,55233,56493,57753,59013,60273,61533,62793,64053,65313,67833,
    69093,70353,71613,72873,74133,75393,76653,77913,79173,1059 ]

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

theorem portfolio_checked : MultiPortfolio1745.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x1eacb0524,0x140400500) t arithmetic) :
    WallInput.Required (0x1eacb0524,0x140400500) :=
  MultiPortfolio1745.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section MultiCramer1745
-- Generated by generate.py from the portfolio core at 1745 and model.py.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1745
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x1eacb0524,0x140400500)

private def page (p : Nat) : Nat :=
  if p < 18 then
    if p < 9 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x92bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92abc2490509923c3148957891cca04825e7915d0f47b65692339c488ce391c40b481d5291547a47adc190e4e9473e30922b0748844e91bb764814bd914be547a52c90dc5447359b92920348eb4a922272487bb991b2e1480c28914350479c9790642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c4803938655923caed9913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x8c927d42ebc491cd494826908c22ec427c3386788f3cd1d6915db847b6ff92a3d648fd1d923445488d8c8c89e842e32f91c4b4481dfb8c1a5742739e866ffa3cc94191552347ae6a8baac642040d90e592473ed98b3b3541947c8590d83bea1f7fe67b363fc2929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd473644906d6c46c6b39292ac48ebf392231b487c6291b38a480cd19143f9479d4090d468472daf9064d746be1e8aba7a4113c18ff546464e8d92c581491ec8
        else
          if p < 3 then
            0x92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a892a47f48fdc69234ee488e358c8a9142e3d891c55d481ea48c1b004274479155cc47af1390e63b473f82929bea48f531922c594885a091bcc848160f914d3747a67e90dda64736ed906e1546c75c92c62a491f7192bd954916dc924e0448a74b8ca3a742fcee92b500490e4792456f489eb691d5de482f258681243cda6b92ac6b4905b2923cda489621
          else
            0x91d8824831c992c82549216c92bf904918d7924fff48a9468ca5a242fee992b6fb49104292476a48a0b18c9d0d42f65491d7d94831208c2d7c4286c392ae664907ad923ed548981c8c947842edbf91cf4448288b8c24e7427e2e867a8a3cd3d1915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e2915f0a47b851923597488ede91c606481f4d91567547afbc90e6e447402b92c6d349201a
      else
        if p < 6 then
          if p < 5 then
            0x915dc547b70c8bb368420caf92a3e348fd2a923452488d9991c4c1481e088670073cc94e91553047ae7790e59f473ee6929b4e48f495922bbd48850491bc2c4815738667723cc0b9914c9b47a5e290dd0a4736519292b948ec00922328487c6f91b397480cde865edd3cb824914406479d4d90d475472dbc9064e446be2b8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef8ca64b42ff9292b7a44910eb92481348a15a
          else
            0x91cea84827ef915f1747b85e92c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b592a48c48fdd39234fb488e4291c56a481eb190e648473f8f929bf748f53e922c664885ad91bcd548161c90ddb34736fa92c637491f7e92bda24916e9924e1148a7588ca3b442fcfb92b50d490e5492457c489ec391d5eb482f328681313cda7892ac784905bf923ce748962e91cd5648269d86789c3cd1e3
        else
          if p < 7 then
            0x90ddc0473707906e2f46c77692ca2d49237492c9844922cb92c0ef491a3692515e48aaa592c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a1678c9dc342f70a91d88f4831d68c2e3242877992c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be91d7e648312d92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a01591d73d48308492adca490711923e39489780
          else
            if p < 8 then
              0x91c620481f678671663ccaad91568f47afd690e6fe47404592c6ed49203492be5849179f924ec748a80e8ca46a42fdb192b5c3490f0a924632489f7991d6a1482fe88681e73cdb2e92ad2e490675923d9d4896e491ce0c4827538679523cd299915e7b47b7c28609c13c6308805f6436b8ab92a49948fde0923508488e4f8c8aab42e3f291c577481ebe8c1b1a4274618670bd3cca049155e647af2d90e655473f9c8b3bf841953f929c0448f54b922c734885ba91bce2481629914d5147a698
            else
              0x8ca5bc42ff0392b71549105c92478448a0cb8c9d2742f66e91d7f348313a8c2d964286dd8683393cdc8092ae804907c7923eef4898368c949242edd991cf5e4828a58c2501427e48867aa43cd3eb915fcd47b9148bb570420eb792c7964920dd92bf01491848924f7048a8b78ca51342fe5a92b66c490fb39246db48a0228c9c7e42f5c591d74a4830918c2ced4286348682903cdbd792add749071e923e4648978d91ceb54827fc8679fb3cd342915f2447b86b92a54248fe899235b1488ef8
    else
      if p < 13 then
        if p < 11 then
          if p < 10 then
            0x8c250e427e55915fda47b92192c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892a54f48fe969235be488f0591c62d481f7490e70b47405292ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be49110592482d48a17491d89c4831e38683e23cdd2992c83f49218692bfaa4918f192501948a960
          else
            0x92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d48315492ae9a4907e1923f0948985091cf784828bf915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a18191d8a94831f08683ef3cdd3692c84c49219392bfb74918fe92502648a96d8ca5c942ff1092b72249106992479148a0d891d80048314792ae8d4907d4923efc4898438c949f42ede691cf6b4828b2
        else
          if p < 12 then
            0x9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa308ca68c42ffd392b7e549112c92485448a19b8c9df742f73e91d8c348320a8c2e664287ad92ca5449239b92c9ab4922f292c116491a5d92518548aacc8ca72843006f92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd
          else
            0x9155da47af21929bf848f53f922c674885ae91bcd648161d906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec491d5ec482f3392ac794905c0923ce848962f91cd5748269e915dc647b70d92a3e448fd2b923453488d9a91c4c2481e098670083cc94f91553147ae7890e5a0473ee7929b4f48f496922bbe48850591bc2d481574914c9c47a5e390dd0b473652906d7a46c6c19292ba48ec01922329487c7091b398480cdf914407479d4e
      else
        if p < 15 then
          if p < 14 then
            0x92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92ae744907bb923ee348982a91cf52482899915fc147b90892c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a01691d73e48308592adcb490712923e3a48978191cea94827f09235a5488eec91c614481f5b91568347afca90e6f247403992c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc92a48d48fdd49234fc488e4391c56b481eb2
          else
            0x9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a092b5c4490f0b924633489f7a91d6a2482fe992ad2f490676923d9e4896e591ce0d482754915e7c47b7c392a49a48fde1923509488e5091c578481ebf9155e747af2e90e656473f9d929c0548f54c914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa692c8dc49222392c04749198e9250b648a9fd92b7b24910f992482148a16891d8904831d7
        else
          if p < 16 then
            0x92c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a17591d89d4831e492c84049218792bfab4918f292501a48a9618ca5bd42ff0492b71649105d92478548a0cc91d7f448313b86833a3cdc8192ae814907c8923ef04898378c949342edda91cf5f4828a68c2502427e49867aa53cd3ec915fce47b91592c7974920de92bf0249184992b66d490fb49246dc48a02391d74b48309292add849071f923e4748978e91ceb64827fd915f2547b86c92a54348fe8a
          else
            if p < 17 then
              0x9250d048aa1792b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3915fdb47b92292c7a44920eb92bf0f49185692b67a490fc19246e948a03091d75848309f92ade549072c923e5448979b91cec348280a92a55048fe979235bf488f0691c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f430056
            else
              0x92c07b4919c29250ea48aa318ca68d42ffd492b7e649112d92485548a19c91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd92c90349224a92c06e4919b59250dd48aa2492b7d949112092484848a18f91d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac092c8f649223d92c0614919a8
  else
    if p < 27 then
      if p < 22 then
        if p < 20 then
          if p < 19 then
            0x92c6ef49203692be5a4917a1924ec948a8108ca46c42fdb392b5c5490f0c924634489f7b91d6a3482fea92ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde292350a488e5191c579481ec08670bf3cca069155e847af2f90e657473f9e929c0648f54d922c754885bc91bce448162b90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae792ca624923a992c9b949230092c124491a6b92519348aada92c910492257
          else
            0x91d89e4831e592c84149218892bfac4918f392501b48a9628ca5be42ff0592b71749105e92478648a0cd91d7f548313c86833b3cdc8292ae824907c9923ef148983891cf604828a7867aa63cd3ed915fcf47b9168bb572420eb992c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a02491d74c48309392add9490720923e4848978f91ceb74827fe915f2647b86d92a54448fe8b9235b3488efa91c622481f698671683ccaaf91569147afd890e700474047
        else
          if p < 21 then
            0x91d8ab4831f292c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692ade649072d923e5548979c91cec448280b92a55148fe989235c0488f0791c62f481f7690e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a176
          else
            0x8c9df942f74091d8c548320c8c2e684287af92ca5649239d92c9ad4922f492c118491a5f92518748aace92c90449224b92c06f4919b69250de48aa2592b7da49112192484948a19091d8b84831ff92c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c1915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a183
      else
        if p < 24 then
          if p < 23 then
            0x867ab43cd3fb915fdd47b924860b233c646a8060c636ba0d92c7a64920ed92bf1149185892b67c490fc39246eb48a03291d75a4830a192ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f0891c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae892ca634923aa92c9ba49230192c125491a6c92519448aadb92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d
          else
            0x8c2db34286fa8683563cdc9d92ae9d4907e4923f0c48985391cf7b4828c2867ac13cd408915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a1848c9de042f72791d8ac4831f38c2e4f42879692c84f49219692bfba49190192502948a9708ca5cc42ff1392b72549106c92479448a0db91d80348314a8683493cdc9092ae904907d7923eff48984691cf6e4828b5
        else
          if p < 25 then
            0x92c9bb49230292c126491a6d92519548aadc8ca73843007f92c91249225992c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d86840c3cdd5392ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d8ca5d942ff2092b7324910799247a148a0e88c9d4442f68b91d810483157
          else
            if p < 26 then
              0x9250ed48aa3492b7e949113092485848a19f91d8c748320e86840d3cdd5492ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab
            else
              0x92ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb92ca664923ad92c9bd49230492c128491a6f92519748aade8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c5
    else
      if p < 31 then
        if p < 29 then
          if p < 28 then
            0x79c3f82a72e242d20542627485ef3f8044e2418352857fae7fd5517a2af43b696435bf073014aa2a6a4d8a4ae973a17524505f8c9a6942841f86807b42eb1b8c22433cd12d3c619c805df8866f513c590780556385902f363f1985f72b36a6153be0e17fdd3d42d15c3cb76e3c47dd8044393b68bb7f6517849fe34259368b905e3c3f483694eb417a148576707fcc137a21b63b602635b5c979b2252a610f7eecf12f9bdb7398378427bd7e7d6078d3036d7e4992ca824923c992ca814923c8
          else
            0x3084484113ce3b697135bf147411138a4af684a0997ef63c8c9db642876c8683c83cdc66860af936b9e38ca4f942f5ab8c2cd38c93cf427d858679e13c6397805ff33cca938601bb36b0a53beb717fe7cd8ca4508c9bbb8681cd8c9326427cdc8679388609a736b8913cc9ea3c5a598056b53beac87fe72442db438c126b85f87d8588ec3637d63b72a27f6efe8c2b81420ca28608fe805ea13c59b036af537a3c1e42da9a426b098ba231804d77418be78588437fdde6308cd03b71f935c79c
        else
          if p < 30 then
            0x3cdd1c42fef68c9d1a4286d03cdc7342edcc8c24f4867a973c644d8060a98ca50642f5b88c2ce08682838c93dc427d92860a5d36b9478ca45d8c9bc842857e3cdb2142ec7a3cd28c3c62fb805f578c8a9e4274543cc9f785918e36407842db508c127886681b3be2408c9b1f8c2b8e427c403c625236b7f58c89f58c1a6442041a3c59bd36af608b3b428590e57fe68830957242daa7426b168ba23e85f7e1804d84418bf436373a7a339642d21242628141f2f03c4893369e363bd902362ea5
          else
            0x3cd405860b2d36ba1743006242ffb942f7248c9d344286ea3cdc8d3cd3f83c64678060c38ca52042f5d28c2cfa86829d42ed3d8c2465867a08860a778c8b614275173ccaba85925136413b4287863c645a36b9fd42ed30427d9f8bb4c780600d8c8b548c1bc34205793c5b1c36b0bf8b3ca18592447fe7e73096d142f51c42858b42ec87427cf68bab8986012c8056cf85919b7fe73e7a3ce18c82168c128541fc3b3c51de36a781418caa3be24d3637f08ac3d28519757f6f182a73a5430048
      else
        if p < 33 then
          if p < 32 then
            0x8c9d1b4286d186832d42edcd8c24f53cd3df3c644e8060aa8ca50742f5b98c2ce18c93dd427d933c5b1080576c8592383641228ca45e8c9bc942857f8c8a9f8670b186012036b00a42db518c12798519698c9b208c2b8f42ebd2427c41420cb08c1a6542041b86007780561a8b3b433bea2d363fd030957342daa8426b178ba23f418bf57f6e63301d4d7419a942d21342628241f2f185102b7f65ce79bb718a4af786840942ffc68c9dea4287a08ca5d642f6888c2db08683538c94ac427e62
          else
            0x867abf3c64758060d143006342ffba42f7258c2e4d8ca5ca8c9d358683478c94a0427e56867ab2860b2136ba0b42f5d38c2cfb42ed3e8c24668c8b624275183c5b2a3beb997fe7f542f7184287878c2d97420eb8860b148060b742f5c642863542ed31427da08bb4c88c8b558c1bc442057a36b0c08b3ca23beb8c36412f7a3d8b42f51d42858c42ec88427cf7420d668c8aac8c1b1b3c5a7436b0178b3bf93beae336408630962941fc3c418cab8ac3d3741a5f4300498ca6598c9dc442877a
        else
          if p < 34 then
            0x3cdc8f42ede83cd3fa3c64698060c542fe698c93f8427dae8c8b634275193ccabc8592538c9dd28c2e418c9d298c2d98427e4a3c645c36b9ff42f5c74286368c93eb8c245a420e108c8b568c1bc542057b3c5b1e36b0c18b3ca37fe7e93096d38c9bd78c2c468c93428c23b18bb4208c8aad8c1b1c8bab8b86012e8056d185919d7fe7407a3ce342db5f426bce8b33658ac3d48519777f6f1a43008a42f73f8c2e673cdd5143007042ffc78c9deb4287a18ca5d742f6898c2db18c94ad427e63
          else
            if p < 35 then
              0x8ca69142f7438c2e6b8ca7398ca6908c9dfb43007342ffca42f7358c2e5d8ca5da42f68c8c2db486835742edf78c251f867ac2860b318c2e6942f7344287a342edf6427e658bb58d8060d342f67e4286ed42ede9427e588c9c8e8c2cfd8c93f98c24688bb4d742e4ab42751a8bac428601e58057888b3cb18592547fe7f78ca7448ca73786840b4300718ca68142f7338c2e5b8ca5d842f68a8c2db28683558c94ae427e64860b2f36ba198ca71d8ca6748c9ddf4287958ca5cb8c9d364286ec
            else
              0x8ca747

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62741 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62741 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1745

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1745 (table)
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

theorem cramer_checked : cramer.length = 246 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section WallGroup1745
-- Generated by generate.py from 1745 and model.py.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1745

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1745
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1745 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4835 through 4849.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,4],false,5), ⟨60501,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60501,false)]⟩,
   ⟨2,[(835,false),(60501,false)]⟩,
   ⟨4,[(837,false),(60501,false)]⟩,
   ⟨5,[(838,false),(60501,false)]⟩,
   ⟨6,[(839,false),(60501,false)]⟩,
   ⟨16,[(849,false),(60501,false)]⟩,
   ⟨18,[(851,false),(60501,false)]⟩,
   ⟨19,[(852,false),(60501,false)]⟩,
   ⟨20,[(853,false),(60501,false)]⟩,
   ⟨22,[(855,false),(60501,false)]⟩,
   ⟨23,[(856,false),(60501,false)]⟩,
   ⟨24,[(857,false),(60501,false)]⟩,
   ⟨26,[(859,false),(60501,false)]⟩,
   ⟨28,[(861,false),(60501,false)]⟩,
   ⟨30,[(863,false),(60501,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4850 through 4851.
def bundle1 : Bundle :=
  ⟨(![0,1,2,3,8],true,5), ⟨60510,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,2,3,5,4]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨22,[(855,false),(60510,false),(62238,false)]⟩,
   ⟨30,[(863,false),(60510,false),(62238,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4852 through 4881.
def bundle2 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60519,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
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
   ⟨54,[(887,false),(60519,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4882 through 4887.
def bundle3 : Bundle :=
  ⟨(![0,1,2,4,10],false,5), ⟨60527,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨25,[(858,false),(60527,false),(62252,false)]⟩,
   ⟨26,[(859,false),(60527,false),(62252,false)]⟩,
   ⟨27,[(860,false),(60527,false),(62252,false)]⟩,
   ⟨28,[(861,false),(60527,false),(62252,false)]⟩,
   ⟨29,[(862,false),(60527,false),(62252,false)]⟩,
   ⟨30,[(863,false),(60527,false),(62252,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4888 through 4889.
def bundle4 : Bundle :=
  ⟨(![0,1,2,5,9],false,4), ⟨60535,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62239,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62259,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨43,[(876,false),(60535,false),(62259,true)]⟩,
   ⟨46,[(879,false),(60535,false),(62259,true)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4890 through 4891.
def bundle5 : Bundle :=
  ⟨(![0,1,2,8,10],true,5), ⟨60558,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,4,5,3]⟩,⟨62256,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨28,[(861,false),(60558,false),(62262,false)]⟩,
   ⟨30,[(863,false),(60558,false),(62262,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4892 through 4910.
def bundle6 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60777,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨4,[(837,false),(60777,false)]⟩,
   ⟨5,[(838,false),(60777,false)]⟩,
   ⟨16,[(849,false),(60777,false)]⟩,
   ⟨17,[(850,false),(60777,false)]⟩,
   ⟨20,[(853,false),(60777,false)]⟩,
   ⟨24,[(857,false),(60777,false)]⟩,
   ⟨25,[(858,false),(60777,false)]⟩,
   ⟨28,[(861,false),(60777,false)]⟩,
   ⟨29,[(862,false),(60777,false)]⟩,
   ⟨32,[(865,false),(60777,false)]⟩,
   ⟨36,[(869,false),(60777,false)]⟩,
   ⟨37,[(870,false),(60777,false)]⟩,
   ⟨48,[(881,false),(60777,false)]⟩,
   ⟨49,[(882,false),(60777,false)]⟩,
   ⟨52,[(885,false),(60777,false)]⟩,
   ⟨53,[(886,false),(60777,false)]⟩,
   ⟨56,[(889,false),(60777,false)]⟩,
   ⟨57,[(890,false),(60777,false)]⟩,
   ⟨60,[(893,false),(60777,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4911 through 4914.
def bundle7 : Bundle :=
  ⟨(![0,2,3,4,7],true,5), ⟨60782,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨1,[(834,false),(60782,false)]⟩,
   ⟨17,[(850,false),(60782,false)]⟩,
   ⟨19,[(852,false),(60782,false)]⟩,
   ⟨24,[(857,false),(60782,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4915 through 4920.
def bundle8 : Bundle :=
  ⟨(![0,2,4,5,10],true,1), ⟨60850,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62252,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨25,[(858,false),(60850,false),(62252,false)]⟩,
   ⟨28,[(861,false),(60850,false),(62252,false)]⟩,
   ⟨29,[(862,false),(60850,false),(62252,false)]⟩,
   ⟨56,[(889,false),(60850,false),(62252,false)]⟩,
   ⟨57,[(890,false),(60850,false),(62252,false)]⟩,
   ⟨60,[(893,false),(60850,false),(62252,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4921 through 4942.
def bundle9 : Bundle :=
  ⟨(![0,4,5,7,8],false,3), ⟨61117,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨1,[(834,false),(61117,false)]⟩,
   ⟨3,[(836,false),(61117,false)]⟩,
   ⟨5,[(838,false),(61117,false)]⟩,
   ⟨7,[(840,false),(61117,false)]⟩,
   ⟨17,[(850,false),(61117,false)]⟩,
   ⟨18,[(851,false),(61117,false)]⟩,
   ⟨19,[(852,false),(61117,false)]⟩,
   ⟨20,[(853,false),(61117,false)]⟩,
   ⟨22,[(855,false),(61117,false)]⟩,
   ⟨32,[(865,false),(61117,false)]⟩,
   ⟨33,[(866,false),(61117,false)]⟩,
   ⟨34,[(867,false),(61117,false)]⟩,
   ⟨35,[(868,false),(61117,false)]⟩,
   ⟨36,[(869,false),(61117,false)]⟩,
   ⟨37,[(870,false),(61117,false)]⟩,
   ⟨38,[(871,false),(61117,false)]⟩,
   ⟨39,[(872,false),(61117,false)]⟩,
   ⟨48,[(881,false),(61117,false)]⟩,
   ⟨49,[(882,false),(61117,false)]⟩,
   ⟨50,[(883,false),(61117,false)]⟩,
   ⟨52,[(885,false),(61117,false)]⟩,
   ⟨54,[(887,false),(61117,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4943 through 4960.
def bundle10 : Bundle :=
  ⟨(![0,4,7,8,11],false,3), ⟨61169,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨1,[(834,false),(61169,false)]⟩,
   ⟨3,[(836,false),(61169,false)]⟩,
   ⟨5,[(838,false),(61169,false)]⟩,
   ⟨6,[(839,false),(61169,false)]⟩,
   ⟨7,[(840,false),(61169,false)]⟩,
   ⟨18,[(851,false),(61169,false)]⟩,
   ⟨19,[(852,false),(61169,false)]⟩,
   ⟨20,[(853,false),(61169,false)]⟩,
   ⟨22,[(855,false),(61169,false)]⟩,
   ⟨33,[(866,false),(61169,false)]⟩,
   ⟨34,[(867,false),(61169,false)]⟩,
   ⟨35,[(868,false),(61169,false)]⟩,
   ⟨36,[(869,false),(61169,false)]⟩,
   ⟨37,[(870,false),(61169,false)]⟩,
   ⟨48,[(881,false),(61169,false)]⟩,
   ⟨50,[(883,false),(61169,false)]⟩,
   ⟨52,[(885,false),(61169,false)]⟩,
   ⟨54,[(887,false),(61169,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4961 through 4965.
def bundle11 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61266,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,3,4,5]⟩]⟩

def rows11 : List Row :=
  [⟨38,[(871,false),(61266,false),(62495,true)]⟩,
   ⟨48,[(881,false),(61266,false),(62495,true)]⟩,
   ⟨50,[(883,false),(61266,false),(62495,true)]⟩,
   ⟨54,[(887,false),(61266,false),(62495,true)]⟩,
   ⟨56,[(889,false),(61266,false),(62495,true)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4966 through 4968.
def bundle12 : Bundle :=
  ⟨(![1,2,3,5,10],false,0), ⟨61285,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62508,![0,1,2,3,4,5]⟩]⟩

def rows12 : List Row :=
  [⟨38,[(871,false),(61285,false),(62508,true)]⟩,
   ⟨54,[(887,false),(61285,false),(62508,true)]⟩,
   ⟨56,[(889,false),(61285,false),(62508,true)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4969 through 4974.
def bundle13 : Bundle :=
  ⟨(![1,3,4,5,11],false,0), ⟨61423,![0,1,2,3,4,5]⟩,
   ![⟨62278,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62495,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨14,[(847,false),(61423,false),(62278,false)]⟩,
   ⟨28,[(861,false),(61423,false),(62278,false)]⟩,
   ⟨30,[(863,false),(61423,false),(62278,false)]⟩,
   ⟨38,[(871,false),(61423,false),(62278,false)]⟩,
   ⟨54,[(887,false),(61423,false),(62278,false)]⟩,
   ⟨60,[(893,false),(61423,false),(62278,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4975 through 4980.
def bundle14 : Bundle :=
  ⟨(![1,3,5,7,11],false,2), ⟨61469,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62505,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62298,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨17,[(850,false),(61469,false),(62505,false)]⟩,
   ⟨19,[(852,false),(61469,false),(62505,false)]⟩,
   ⟨25,[(858,false),(61469,false),(62505,false)]⟩,
   ⟨27,[(860,false),(61469,false),(62505,false)]⟩,
   ⟨49,[(882,false),(61469,false),(62505,false)]⟩,
   ⟨57,[(890,false),(61469,false),(62505,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4981 through 4981.
def bundle15 : Bundle :=
  ⟨(![1,3,5,8,10],false,0), ⟨61473,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62582,![0,1,2,3,4,5]⟩]⟩

def rows15 : List Row :=
  [⟨38,[(871,false),(61473,false),(62582,true)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4982 through 4982.
def bundle16 : Bundle :=
  ⟨(![1,3,5,10,11],false,2), ⟨61479,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62302,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨35,[(868,false),(61479,false),(62508,false),(62580,true)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4983 through 4983.
def bundle17 : Bundle :=
  ⟨(![1,5,7,10,11],true,2), ⟨61632,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62537,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62339,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62580,![0,2,3,4,5,1]⟩,⟨62595,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨57,[(890,false),(61632,false),(62537,false)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4984 through 4984.
def bundle18 : Bundle :=
  ⟨(![2,3,4,5,6],false,1), ⟨61673,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨21,[(854,false),(61673,false)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4985 through 4985.
def bundle19 : Bundle :=
  ⟨(![2,4,5,7,9],false,0), ⟨61811,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62669,![0,1,2,3,4,5]⟩]⟩

def rows19 : List Row :=
  [⟨46,[(879,false),(61811,false),(62669,true)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4986 through 4986.
def bundle20 : Bundle :=
  ⟨(![2,4,5,10,11],false,3), ⟨61821,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62631,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62389,![1,2,3,4,5,0]⟩,⟨62524,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨23,[(856,false),(61821,false),(62631,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4987 through 4987.
def bundle21 : Bundle :=
  ⟨(![2,5,7,9,11],false,4), ⟨61891,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62669,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨62405,![1,2,3,4,5,0]⟩,⟨62536,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62654,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows21 : List Row :=
  [⟨43,[(876,false),(61891,false),(62669,false)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

-- Optional core positions 4988 through 4988.
def bundle22 : Bundle :=
  ⟨(![3,4,5,6,8],false,1), ⟨61939,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows22 : List Row :=
  [⟨33,[(866,false),(61939,false)]⟩]

theorem verified22 : checked key table bundle22 = true := by decide +kernel

theorem accepts22 : rows22.all (accepts bundle22) = true := by decide +kernel

theorem decoded22 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows22, Satisfied v w :=
  group diag fit bound active verified22 accepts22

-- Optional core positions 4989 through 4992.
def bundle23 : Bundle :=
  ⟨(![3,4,5,7,8],true,0), ⟨61948,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62707,![0,1,2,3,4,5]⟩]⟩

def rows23 : List Row :=
  [⟨38,[(871,false),(61948,false),(62707,true)]⟩,
   ⟨54,[(887,false),(61948,false),(62707,true)]⟩,
   ⟨56,[(889,false),(61948,false),(62707,true)]⟩,
   ⟨58,[(891,false),(61948,false),(62707,true)]⟩]

theorem verified23 : checked key table bundle23 = true := by decide +kernel

theorem accepts23 : rows23.all (accepts bundle23) = true := by decide +kernel

theorem decoded23 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows23, Satisfied v w :=
  group diag fit bound active verified23 accepts23

-- Optional core positions 4993 through 4993.
def bundle24 : Bundle :=
  ⟨(![3,5,7,8,10],false,0), ⟨62055,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62721,![0,1,2,3,4,5]⟩]⟩

def rows24 : List Row :=
  [⟨54,[(887,false),(62055,false),(62721,true)]⟩]

theorem verified24 : checked key table bundle24 = true := by decide +kernel

theorem accepts24 : rows24.all (accepts bundle24) = true := by decide +kernel

theorem decoded24 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows24, Satisfied v w :=
  group diag fit bound active verified24 accepts24

-- Optional core positions 4994 through 4994.
def bundle25 : Bundle :=
  ⟨(![4,5,7,8,9],true,0), ⟨62136,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62731,![0,1,2,3,4,5]⟩]⟩

def rows25 : List Row :=
  [⟨46,[(879,false),(62136,false),(62731,true)]⟩]

theorem verified25 : checked key table bundle25 = true := by decide +kernel

theorem accepts25 : rows25.all (accepts bundle25) = true := by decide +kernel

theorem decoded25 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows25, Satisfied v w :=
  group diag fit bound active verified25 accepts25

-- Optional core positions 4995 through 4995.
def bundle26 : Bundle :=
  ⟨(![4,5,7,8,11],false,3), ⟨62139,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62707,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows26 : List Row :=
  [⟨54,[(887,false),(62139,false),(62707,false)]⟩]

theorem verified26 : checked key table bundle26 = true := by decide +kernel

theorem accepts26 : rows26.all (accepts bundle26) = true := by decide +kernel

theorem decoded26 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows26, Satisfied v w :=
  group diag fit bound active verified26 accepts26

-- Optional core positions 4996 through 4996.
def bundle27 : Bundle :=
  ⟨(![5,6,8,10,11],false,3), ⟨62207,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62040,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62489,![1,2,3,4,5,0]⟩,⟨62616,![1,2,3,4,5,0]⟩,⟨62690,![1,2,3,4,5,0]⟩,⟨62039,![1,2,3,4,5,0]⟩,⟨62729,![1,2,3,4,5,0]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows27 : List Row :=
  [⟨23,[(856,false),(62207,false),(62040,false)]⟩]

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1745

-- cert38 section WallGroups1745
-- Generated by generate.py from 1745 and model.py.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1745

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1745
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1745 (key table)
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
  rw [MinorLinks.extend,MinorDictionary1745.free] at h
  exact active s h

theorem rows_length : rows.length = 162 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1745

-- cert38 section MinorProducts1745
-- Generated by generate.py from 1745 and model.py.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,562 product atoms used by the optional
point-1745 core. A second packed table selects 1,578 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1745
open Maths.Counterexample
open MinorDictionary1745 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 106662 then
    if x < 98468 then
      if x < 75390 then
        if x < 67155 then
          0xf31a0000104b60000f39e104b30000ed6a103baf31ded69103b70000ec561036df38fec551036c0000ec8d10222f346ec8e1021ff346ec8b101cd0000ec8c101cc0000ec5d0fa3af346ec5e0fa37f346ec550f7b90000ec560f7b80000ec7a0f71df31aec790f71c0000ec700f719f31eec6f0f7180000ec700f716f31dec6f0f713f31ef3320f708f32cec580f5ee0000ec580f5edf32cec570f5ec0000ec570f5ebf31ef32c0f5daf31bec670f5be0000ec680f5bbf31aec570f5860000ec580f583f31eec550f5820000ec560f57f
        else
          0xee8d1267bf38eed45126780000f40e12662f31d00001265f0000f3d21265ef34500001265bf3190000116220000f3f61161ff344ed921161e0000ed911161b0000f3f21144df31c00001144c0000ecbc11449f38eecbb11448f31dee19112790000ee1a11278f345ed82112750000ed81112740000ed7811042f345ed771103f0000ed6a10d66f345ed6910d630000ec8810b3df38fec8710b3c0000f3bd10a89f31e000010a880000ed9110a55f32ced9210a540000edb1108bef31dedb2108bb0000ed7810656f31ded7710653
      else
        if x < 90912 then
          0xf31df2011631ff345f1271631d0000f1281631c0000f1a6159caf31df1a5159c70000f1921572af31df19115727f31cf17d1514e0000f17e1514bf32cf1141514a0000f11315147f38eefa6151440000f0fd14b06f31df0fe14b03f31a00001493a0000f4b714937f41ff38e145c3f31ef06613dde0000f06513ddbf41fec5812b43f41ff31d12b1f0000f41c1286df31900001286c0000edfe12869f344edfd12868f31900001280a0000f41b12807f344edfa128060000edf912803f31c0000126820000f4191267ff32cee8e1267e
        else
          0xcff31a17fb9024f000017fb80010f31b17ed10190000017ed0000ff31a17eb9018f000017eb80181f31917ea60001000017ea30000f2c117902f31ff2c2178fff38df0bf178fe0000f0c0178fbf31ef2c1178fa0000f2c2178f70000f2c1178f6f31df2c1178f5f31df2c2178f30000f1c5178f2f345f1c6178eff31df2c0178c7f345f1c3178c50000f1c4178c4f32cf24d175a60000f24e175a3f38ef0a5175a20000f0a61759ff319f2c6173e20000f2c5173dff344f1a1173de0000f1a2173dbf31df202163210000f20116320
    else
      if x < 102893 then
        if x < 98694 then
          0xc400001818300c300001816d0243f31e1816c00c3f31e1816b0248f31d1816a00c8f31d18169024800001816800c800001816700c2f31d18165024200001816401f0f31f18132007000001812f0212f31d1812e009200001812b01f50000181220075f31e1811f0200f31d1811e008000001811b000af31f180c9018a0000180c80184f31f180c60004f31f180c501840000180c400040000180c300030000180ad0183f31e180ac0188f31d180aa0008f31d180a901880000180a800080000180a70002f31d180a501820000180a4
        else
          0x243f32a191ec01220000190a902a2f326190a801e9f32918f7e0069000018f7b01f9f32318f7a0079000018f7701e3f32918f760063000018f7301e1f32318f660061000018f6302c2f31f1820a014200001820702d90000182060159f31e1820302b0f31f181f201300000181ef02d2f31d181ee01520000181eb02aaf31f181ea012a0000181e702a90000181d20129f31e181cf02a30000181ce0123f31e181cb02a8f31d181ca0128f31d181c902a80000181c801280000181c702a2f31d181c601220000181c30244f31f18186
      else
        if x < 105061 then
          0x2a4000019a6400f50000197e50275f331197e4003f00001967901bff32f19678003300001966d01b3f32f1966c010df32c19315028d00001931400f5f32c19305027500001930400eff32c19301026f00001930000ddf32c192f5025d0000192f400d7f32c192f102570000192f00251f32c192ee00d1f32c192ed02510000192ec00d10000192eb00cbf32c192e9024b0000192e800c5f32c192e502450000192e40029f32c192bd01a90000192bc0017f32c192b101970000192b0000bf32c192a9018b0000192a800c30000191ed
        else
          0x6200001a0a302d3f3351a00e015300001a00b02d800001a00a0158f3331a007015200001a00502d2f3331a00402aaf31f19fca012a000019fc70273f33519fae00f3f33519fad0273000019fac00f3000019fab00f2000019fa50272f33319fa40098000019f490218f33319f480092000019f450212f33319f4401b3f33519eee0033000019eeb0038000019ee901b8f33319ee80032000019ee501b2f33319ee400eff33219b81026f000019b800072f33219a7b0130f31c19a7902b0000019a780066f33219a670124f31c19a65
  else
    if x < 119224 then
      if x < 114849 then
        if x < 106891 then
          0x158f3341a18902d800001a18802d2f3341a1860152f3341a18502d200001a184015200001a18302a900001a17202a9f3361a1700129f3361a16f02a300001a16e012300001a16d02a3f3361a16c0123f3361a16b02a8f3341a16a0128f3341a16902a800001a168012800001a16702a2f3341a166012200001a16300c5f32c1a0e5024500001a0e40218f3341a0ca0098f3341a0c9021800001a0c8009800001a0c70212f3341a0c60092f3341a0c5021200001a0c4009200001a0c3006300001a0ad01e3f3361a0ac01e2f3341a0a6
        else
          0x2e500001c0a0017000001c09d02f0f3401c09c024b00001bfea00cbf3321bfe7018b00001bf2a000bf3321bf27018500001bf260005f3321bf2302d3f3411bd86015300001bd8302d200001bd7a015200001bd7902d2f33e1bd780152f33e1bd770213f3411bc46009300001bc430211f33b1bc36009100001bc33007ef3431b91902bc00001b916013cf3291b91302e500001a1a20165f3361a19f02f0f3341a19e017000001a19b02d900001a1920159f3361a18f02d300001a18e015300001a18d02d3f3361a18c0153f3361a18b
      else
        if x < 115155 then
          0x2baf3451c1d2013a00001c1cf01fef3461c1c6007ef3461c1c501fe00001c1c4007e00001c1c301daf3461c196005a00001c193028af3451c192010a00001c18f01aaf3461c156002a00001c153025af3451c15200da00001c14f019ef3461c146001e00001c1430006f3461c125018600001c124022af3451c11a00aaf3451c119022a00001c11800aa00001c1170212f3451c10a0092f3451c109021200001c10801faf3451c0fa007a00001c0f70062f3451c0e901e200001c0e801caf3451c0da004a00001c0d70165f3431c0a1
        else
          0x25df3501ca9600dd00001ca9300da00001ca09025af34b1ca0801cdf3501c9ba004d00001c9b701fcf34f1c9b6007c00001c9b301a3f3501c95e002300001c95b01f9f3481c95a007900001c957019a00001c8ca001af34b1c8c70199f3481c8c6001900001c8c30234f3461c20e00b4f3461c20d023400001c20c00b400001c20b02e900001c20a016900001c20902e9f3441c2080169f3441c207022ef3461c20600aef3461c205022e00001c20400ae00001c2030096f3461c1e5021600001c1e4020af3461c1d6008a00001c1d3
    else
      if x < 121594 then
        if x < 121450 then
          0x6600001da6702a3f31e1da66012300001da6301aaf35c1d9e6002a00001d9e3025af3571d9e200da00001d9df0208f35b1d996008800001d993022af3571d99200aa00001d98f01f0f35b1d972007000001d96f021ff31e1d96e009f00001d96b0212f3571d96a009200001d96701e4f35b1d95a006400001d9570213f31e1d956009300001d95301faf3571d94a007a00001d947001cf35b1d905019c00001d9040003f31e1d8a50269f3521d23600e900001d23302baf34e1d232013a00001d22f00daf34e1d1b9025a00001d1b8
        else
          0xae00001daf702bcf35b1daf6013c00001daf30222f35c1dade00a200001dadb02b0f35b1dada013000001dad702dff31e1dad6015f00001dad302d2f3571dad2015200001dacf0216f35c1dabe009600001dabb02a4f35b1daba012400001dab702d3f31e1dab6015300001dab3020af35c1daa6008a00001daa302baf3571daa2013a00001da9f0204f35c1da9e008400001da9b02b900001da9a0139f3541da9701f2f35c1da82007200001da7f02aff31e1da7e012f00001da7b02a2f3571da7a012200001da7701e6f35c1da6a
      else
        if x < 133172 then
          0x12200002083102a2f36420830025c00002080600dcf36520803025a0000207ca00daf364207c701fef35c20716007e0000207130006f35c2062901860000206280003f32a2062302baf363205ca013a0000205c702aff329205b6012f0000205b302a2f363205b201220000205af0269f3502052600e9000020523025af3632052200da00002051f007900002048501f9f36120484018600001de260006f35e1de230234f35c1db0600b400001db0302c2f35b1db02014200001daff02e900001dafe0169f3541dafb022ef35c1dafa
        else
          0x9f000025305021ff3362530400920000253010212f3802530000930000252f50213f336252f401fa0000252ea007af380252e7021ff33525086009f0000250830212f37f25082009200002507f010a000023059028af3722305801c9f36f22f160049000022f130005f36a21425018500002142400dd000021045025df35221044007e000020fa501fef35e20fa4012400002085902a4f36520858015300002085502d3f32a2085402ba00002084a013a00002084902baf36420848013af36420847012f00002083502aff32a20834

private def productPage1 (x : Nat) : Nat :=
  if x < 201691 then
    if x < 182830 then
      if x < 168481 then
        if x < 167168 then
          0x2d3000028cf60153f34128cf3004d000028b4501cdf37728b440222f3862577600a200002577302d2f38125772015200002576f01cef38625706004e00002570300b400002548d0234f3852548c0169f37d2548902e900002548800ae000025485022ef3852548400a20000254710222f38525470015f00002546d02dff3362546c015200002546902d2f3802546800960000254590216f38525458015300002545502d3f33625454008400002543d0204f3852543c0139f37d2543902b900002543800aa000025319022af38025318
        else
          0x2f0f38c292200175ed462921b02ea00002921a016af38c29217015f00002920502dff34329204015200002920102d2f38c29200013a0000291e902baf38c291e80139ed45291e502b9ed46291e402a30000291c60123f343291c3025d00002915600ddf37829153008af385290c5020a0000290c4007a0000290c101faf38c290c001fef385290b6007e0000290b300f3f34228ef50273000028ef4023a000028e9600baf38428e93022af38b28e9200aa000028e8f015f000028d0502dff34128d040152000028d0102d2f38a28d00
      else
        if x < 173942 then
          0x12f39e2a773007000002a73501f0f39d2a734019600002a6da0016f39d2a6d7018ff39c2a6be000f00002a6bb0002f31d2a6a5018200002a6a40243f3992a5ae00c300002a5ab0241f3932a5a600c100002a5a30204f38f295b200840000295af0263f38e295ae00e30000295ab001ef38f29535019e00002953401d3f38e29512005300002950f0202f38d2950e008200002950b0023f38e294d901a30000294d8001df38e294d5019d0000294d4010d000029425028df3792942400ae000029385022ef386293840170000029221
        else
          0x100002ca2b02aff3ae2c9ca012f00002c9c70122f3262c9a502a200002c9a401eff3ae2c88a006f00002c88701edf3a62c872006d00002c86f007200002afad01f2f3a32afac006600002afa501e6f3a32afa4006900002aea901e9f3a02aea8006300002aea501e3f3a02aea400a200002a8610222f39e2a860013000002a85d02b0f39d2a85c01f800002a81a007800002a81901f8f39e2a8180078f39e2a81701f200002a816007200002a81501f2f39e2a8140072f39e2a813019800002a77a0018f39e2a777019200002a776
    else
      if x < 189604 then
        if x < 188823 then
          0x1cdf3b32e196004d00002e19301c7f3b32e192004700002e18f01bbf3b32e18a003b00002e187026f00002e10200eff3b22e0ff02aff3b12e05a012f00002e05702a1f3ac2e046012100002e04302b0f3af2cc6a013000002cc67012200002cc2502a2f3272cc2400d0f3af2cbe9025000002cbe800cfed922cbc7024df3a72cbb200cd00002cbaf024800002cbae00c8f3272cbab0241f3a72cbaa00c100002cba7007200002caf901f2f39e2caf8018c00002ca36000cf39e2ca33018800002ca320008f3272ca2f0181f3a72ca2e
        else
          0x140f32c2e4a102c000002e4a0020800002e35a0088f38e2e357007af3b22e35501fc00002e34a007cf38e2e347007af32c2e34501f600002e3420076f38e2e33f0068f3b22e33d01f000002e33a0070f38e2e3370062f3b22e33501ea00002e332006af38e2e32f0068f32c2e32d01e400002e32a0064f38e2e3270062f32c2e32501cef3b42e1f6004ef3b42e1f501ce00002e1f4004e00002e1f301c8f3b42e1f2004800002e1ef01c2f3b42e1ee004200002e1eb01d9f3b32e19e005900002e19b01d3f3b32e19a005300002e197
      else
        if x < 198901 then
          0x222f3c5308f400a2f3c5308f301bff3c33077e003f00003077b00f50000301e50275f3c2301e401050000301810285f3c030180011500003017d0295f3b93017c00ff000030179027ff3c03017800f300003016d0273f3c03016c00f10000301650271f3b93016401c2f3b430012004200003000f004500002f08101c5f3bb2f080005500002f07d01d5f3b62f07c003900002f07501b9f3bb2f074004900002f07101c9f3b62f070003100002f06501b1f3b62f064008400002e4a90204f3b52e4a8014200002e4a502c2f38e2e4a4
        else
          0x219f3c7313da00990000313d70213f3c7313d600930000313d3003500003137501b5f3b33137400a8f3c630af90228000030af80222f3c630af600a2f3c630af50222000030af400a2000030af301f8f3c630aba0078f3c630ab901f8000030ab80078000030ab701f2f3c630ab60072f3c630ab501f2000030ab40072000030ab301e6f3c630aaa0066000030aa702a2000030aa60122f33430aa3009f0000309dd021ff3c4309dc006f0000309bd01eff3c4309bc0011f3b230935019100003093402220000308f600a20000308f5
  else
    if x < 254329 then
      if x < 227636 then
        if x < 216715 then
          0x2ddf3d334e8a015d000034e87022e000034d8200aef3ca34d7f0213f3d534d7e0093000034d7b02ddf3cf34182015d00003417f012fedfd3416700a20000340690222f3c63406800ffedfa33e9900fd000033e81027df3ce33e80015f000033c9902dff3d433c980152000033c7502d2f33e33c740281f3bd33bea0101000033be7021f000033b5a009f000033b59021ff3d433b58009ff3d433b57009d000033b41021df3cd33b400228f3ca3150200a80000314ff0222f3ca314fe00a20000314fb021ff3c7313de009f0000313db
        else
          0x2a0000377d901aaf3dc377d801920000377ba0012f3dc377b7025af34b36f8600da000036f8301a5f3e236e520025000036e4f01aaf3e1358f2002a0000358ef024ff3de358ee00cf0000358eb025af3db358ea00da0000358e7008a000035315020af3dc3531400e90000353110269f3db35310019200003523a0012f3dc35237005900003521501d9f3db3521400880000352110208f3da3521001a90000351ba0029f3db351b700110000351990191f3db3519802dff3d534e9a015f000034e9702d3f3d534e8e0153000034e8b
      else
        if x < 236531 then
          0x21ff39c39bf2009f000039bef007a000039bc501faf35739bc4006ff39c39bb901ef000039bb8019a000039b46001af35739b43028df3eb38382010d00003837f02bcf3ea3837e013c00003837b026ff3eb3834200ef00003833f02c5f3e73833e014500003833b0269f3eb3833a00e9000038337025df3eb3832e00dd00003832b0265f3e7382c200e50000382bf00cf0000382b1024ff399382b001a40000381560024f3df381530199f3e738152001900003814f00d0f3e837959025000003795800da000037935025af34e37934
        else
          0x1eff3ae3e178002aee783bc39026900003bc3600e9f3e23bc330090f3ec3bb61021000003bb60002f00003bb5d01aff3fa3bb5c007900003ab5d01f9f3f13ab5c020a00003a33a008a00003a339020af3f83a338008af3f83a33701edf3ee3a1d2006d00003a1cf01a9f3db3a15a002900003a157008af3f639d29020a000039d2801f2f3f639d060072000039d0302aff39c39d02012f000039cff01b0f3f639c720030000039c6f0265000039c6e00e5f3ec39c6b01aaf3f639c6a002a000039c6701f0f3f539bf60070000039bf3
    else
      if x < 290294 then
        if x < 260191 then
          0x2b9ee8d3f85e0139ee8e3f85b02a3f3b13f8460123f3b13f84502a300003f844012300003f843026ff3eb3f7e200ef00003f7df00e5ee8d3f7dd0269f3eb3f7da00e900003f7d70269f3e93ee5a00e900003ee57020af3f83edba008a00003edb702cef3fb3e5a2014e00003e59f02f5ee773e59e0175ee783e59b02c5ee783e55000e8f3fb3e519026800003e5180265ee783e4d000da00003e4c5025af3643e4c4002a00003e36901aaf3f63e36802baf3633e2c6013a00003e2c30205f3fa3e192008500003e18f006f00003e179
        else
          0x92f38046df3022af37f46b9600aa000046b930208f3f546b6a0088000046b67028df41144c0e010d000044c0b0295f40d44b820115000044b7f0273000044b6600f3000044b650273f3c044b6400f3f3c044b63005a000044a3901daf40644a38010a0000441f5028af375441f400550000436a101d5f409436a001daf40640cfe005a000040cfb01d3f40540c9a0053000040c9701b5f40540c860035000040c830042f4034061901c200004061801d9f4024059a00590000405970145ee8d3f86102c5ee8e3f8600145ee8e3f85f
      else
        if x < 307172 then
          0x13a00004afe3020af41c4aeca008af41c4aec9020a00004aec8008a00004aec7005a00004abd901daf41b4abd8016af38a4ab1502ea00004ab1402df00004ab0a015ff3d44ab0700a9000047b9d0229f41747b9c0213f3c747b860093000047b83022af3814721600aa00004721301d9f402471ba00590000471b70222f41c46f7600a2000046f7302dff3c446f72015f000046f6f0210f41c46f520090000046f4f02c5000046f4e0145f41346f4b00aa000046e15022af38046e140213f3c446dfa0093000046df70212000046df6
        else
          0x6900004b6270197f4224b61a001700004b617018bf4224b60e000b00004b60b0195f4204b5c2001500004b5bf0189f4204b5b6000900004b5b30240f41f4b5a200c000004b59f00aef41f4b595022e00004b594009cf41f4b589021c00004b588008af41f4b57d020a00004b57c01fef41f4b57601f2f41f4b56e015f00004b51102dff3d54b51002d300004b506015300004b50502d3f3d54b5040153f3d54b503028d00004b4ae010d00004b4ad028df4114b4ac010df4114b4ab02baf38c4afe6013af38c4afe502ba00004afe4

private def productPage2 (x : Nat) : Nat :=
  if x < 418771 then
    if x < 347356 then
      if x < 327700 then
        if x < 313050 then
          0x13000004c6d702d2f4294c6d6015200004c6d300d7f41f4c5f9025700004c5f800c8f4294c5f5024800004c5f4029ff4254be22011f00004be1f02cef4244be1e014e00004be1b02e5f4234be1a016500004be1700d7f4254bdb1025700004bdb000d1f4254bdad025100004bdac00c3f4234bd65024300004bd64026ff4224b74200ef00004b73f02b5f4204b73e013500004b73b00d7f4224b719025700004b71801aff4224b642002f00004b63f01f5f4204b63e007500004b63b01a3f4224b62e002300004b62b01e9f4204b62a
        else
          0x124f4255000902a40000500080121f3325000502a1000050004011f00004fda1029ff4434fda0016500004fd9d02e5f4414fd9c027f00004fd1e00fff4414fd1b027300004fd1600f3f4414fd130107f43f4f1f9028700004f1f801c5f43d4f082004500004f07f01b9f43d4f076003900004f0730123f4394ea4d02a300004ea4c012a00004d4e902aaf4344d4e8007000004d43101f0f4344d430009200004d42d0212f4304d42c02a8f42f4d332012800004d32f006900004d1fd01e9f4324d1fc0101f42c4c6dd02b0f42b4c6da
      else
        if x < 343330 then
          0x11f000053d1f02f0f45553d1e0170000053d1b0175f45353d19010df44153c41028d000053c400109f34253c3d0289000053c3c02e5000052aa20165f45352a9f02f0f45052a9e0170000052a9b0136f42c514b902b60000514b80128f449514b502a80000514b40124f42c514a501850000505260005f43a5052302cef443500a2014e00005009f02e5f4425009e016500005009b0175f44050099012af4435006102aa0000500600151f4405005d02d100005005c0130f4255001902b0000050018012df3325001502ad000050014
        else
          0x159f45c5490902d90000549080169f45a549030159f41f548e102d90000548e00151f45a548db0153f41f548d902d30000548d80151f346548d300f3f41f54839027300005483800f1f3465483301b3f41f546fa00330000546f701b10000546f60031f346546f30240f45a544a200c000005449f02f0f4595449e017000005449b009cf45a5446d021c00005446c014e0000540a102cef458540a0017000005409d02f0f4565409c017500005409902f5f4545409802a400005400a0124f4395400702a1f34354004029ff45853d22
    else
      if x < 362013 then
        if x < 358944 then
          0x6ff42957a1f01edf35a57a1e006d000057a1b0200f46c571020068f46c570f101e80000570f000c0000056e210240f46f56e20014e000056e1d02cef46e56e1c0170000056e1902f0f46a56e180293f4695630a011300005630702c2f4685630601420000563030263f469562b200e30000562af00e00000562410260f4655624000da00005623d025af4655623c011f000055621029ff46455620014e00005561d02cef4635561c017000005561902f0f460556180260f45d54d9200e0000054d8f0023000054cdd01a3f46254cdc
        else
          0x26500005861c0281f47457c520101000057c4f02b0f47357c4e0130000057c4b02df000057c4a015ff42957c4702ddf35a57c46015d000057c430251f47457be600d1000057be302af000057be2012ff42957bdf02adf35a57bde012d000057bdb01c1f47457a920041000057a8f01f0f47357a8e0070000057a8b021f000057a8a009ff42957a87021df35a57a86009d000057a830029f47457a5501ef000057a52006ff47257a4f0205f35a57a4e0085000057a4b0191f47457a260011000057a2301ef000057a2201eff42957a20
      else
        if x < 401443 then
          0x21f000062022009ff4486201f021df3826201e009d00006201b00c00000610a10240f498610a0017000006109d02f0f4936109c0240f49760e2200c0000060e1f02f0f49260e1e0170000060e1b01ea000060796006af46c6079301e9f44560792006900006078f011f00005e821029ff48d5e820017000005e81d02f0f4895e81c004900005dd1501c9f36f5dd140263f4695bbd200e300005bbcf014e000059da102cef47a59da00170000059d9d02f0f47959d9c00cff4765862300da000058621025af4745862000e5f35e5861d
        else
          0x1eaf4a9663d2006a0000663cf018bf4aa6638e000b00006638b0195f4a866342001500006633f0189f4a86633600090000663330113000065ab10293f49165ab002f0f4a064a220170000064a1f0129f454649cd02a90000649cc01700000647a102f0f49f647a002f0f49e64522017000006451f013000006256502b0f49c62564015ff4496256102df000062560015d00006255d02ddf3836255c0281f49c621e601010000621e302df0000621e2015ff448621df02ddf382621de015d0000621db01c1f49c620260041000062023
  else
    if x < 493743 then
      if x < 451317 then
        if x < 439083 then
          0xcd00006b2b1024df3a76b2b0022800006b26200a8f4b76b25f01f6f4c46b25e007600006b25b007800006b20101f8f4b76b20002b5f4c36b0d2013500006b0cf02a8f42f6b0ae012800006b0ab025700006978a00d7f4a569787024df4b76978600cd00006978301e9f4b968e2a0069000068e270122f4256856902a20000685680121f39b6856502a100006856400fb0000670d5027bf4af670d4012a0000670d102aaf4ae670d0025700006709a00d7f4af6709700c90000670350249f4ad6703401bbf4aa663d6003b0000663d3
        else
          0x1cef4cb6e2f4005300006e29901d3f4ca6e298012ff4c86d55d02af00006d55c0128f4376d54902a800006d5480122f4376d54502a200006d54402b5f4c66c762013500006c75f02a9f4c66c756012900006c75302a3f4c66c7520123f4c66c751012300006c74f02b900006c74e0139f3ac6c74b02a100006c746012100006c74502a1f3ac6c7440121f3ac6c74300cb00006c6ad024bf4af6c6ac00c500006c6a90245f4af6c6a800c100006c6a50241f3ac6c6a4007800006c61901f8f4bc6c61802a800006b32e0128f4306b32b
      else
        if x < 475013 then
          0x2adf4df73f8400d7f4ce73e990257000073e9800d6f4bf73e950256000073e9400cd000073e91024df4df73e900219f4e072dda0099000072dd701ef0000723be006ff4dd723bb01b8f44171692003800007168f01b1f4d57168e003100007168b02870000705fa0107f4d7705f700fb0000705ed027bf4d7705ec00f90000705750279f4d5705740271f3b97056600f1000070563010700006f5f90287f4d26f5f8003b00006f4ed01bbf4d26f4ec004500006f48101c5f4d06f48001bdf3b66f46a003d00006f467004e00006e2f5
        else
          0xe5f4ed788ad02650000788ac00cf0000788a9024ff4f3788a800cff4f3788a700e5f3dc788a502650000788a40240f4ed7792200c000007791f029ff4ec7791e011f00007791b02cef4eb7791a014e000077917016500007732102e5f4ea7732002d800007730a0158f4577730702d20000773060152f457773030151f3d37680502d1000076804021cf4e3766ee009c0000766eb02ddf3cf75b02015d000075aff02a8f45175ace0128000075acb01f8f4df759a2007800007599f0136f4bf73f8902b6000073f88012d000073f85
    else
      if x < 543755 then
        if x < 526738 then
          0x8500008098f012ff5017f9a70145f3f87f9a502c500007f9a40240f4fd7cfa200c000007cf9f02cef4fc7cf9e014e00007cf9b0260f4657b8c200e000007b8bf0263f4fb7aa3600e300007aa3300e500007a9c10265f3e77a9c0025900007a9be00d9f3e77a9bb00c900007a9ad0249f4ad7a9ac029ff4f97a122011f00007a11f02cef4f87a11e014e00007a11b00d7f4f97a0a1025700007a0a000e90000789850269f4f578984012ff4f37897f0145f3dc7897d02c500007897c00d50000788b10255f4f3788b000d5f4f3788af
        else
          0x1d3f50783b1a0053000083b17008e000083721020ef5048372000a5f5038371b0240f505835a200c000008359f029ff5048359e011f00008359b013af47c82b5d02ba000082b5c02a900008204e0129f4c68204b02a300008204a0123f4c68204702a1ee8d820460121ee8e8204300e3000081fd50263f4fb81fd400cb000081fb5024bf4fb81fb400c9000081fb10249f4c681fb00090f25881f410210f25781f4000780000815a101f8f4ff815a0014e000080da102cef50280da00255f13780cc200d5f13880cbf0205f3fa80992
      else
        if x < 554237 then
          0x2890000874fc0279f4d5874ee00f90000874eb01e0f508873c200600000873bf01daf508873be005a0000873bb01d5f40d873ba00550000873b7011f000086c21029ff51086c20003800008579101b8f48485790003100008578d01b1f5088578c014e00008553102cef4f5855300135f50c8552b0145f5068552902c5000085528014800008552502c8f4f585524012f00008552102aff50c855200145f4048551d02c500008551c00fff50b8511902950000851160115f403851130023f50c84c1101a3000084c100082f4f384c0b
        else
          0x140f4988a42902c000008a42800a9000089c1d0229f41789c1c0099000089c0d0219f4e089c0c0093000089c090213f4e089c080091000089c050211f41789c040240f5148942200c000008941f00c00000890210240f5138902001f5000088e620075f4dd88e5f0240f51288da200c0000088d9f0136f511878f902b60000878f801650000878f502e5f4d6878f40158f50f878ef02c2f4fb878ae01420000878ab02c00000878aa0140f48c878a7028700008758a0107f5118758702e5f4d58758601650000875830109f40d874fd

private def productPage3 (_x : Nat) : Nat :=
  0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff016af4a18c59d02ea00008c59c014ef2978c58102cef2988c58002c8f2978c57e02d900008c30e0159f4e98c30b02f5ef2f8be220175ef308be1f0165f1d38be1102b5f1d38bde20135f1d48bddf0175ef2b8bba102f5ef2c8bba002df00008b2f2015ff4e68b2ef02ddf41d8b2ee015d00008b2eb021f00008b132009ff4e68b12f021df41d8b12e009d00008b12b014ef5018af4102c500008af3e0145f5138af3b0142f2588a42b

private def productPage (x : Nat) : Nat :=
  if x < 308778 then
    if x < 152344 then
      productPage0 x
    else
      productPage1 x
  else
    if x < 566315 then
      productPage2 x
    else
      productPage3 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1dbb19baf8edcccdd7476da6618e3b6a330bd1db2194198ed84ca0a476b0643703b55321b41da798fce0ed30c7e60768c63e003b4331efc1d9d18d1d8ecdcc68c4765c626063b2b312f91d92987110ec88c386876386165e3b1930b251d89985240ec40c2910761460cce3b073065d1d80982b40ebf8c159475ea5dd5e3af22eea51d76173958eba4b9ca475c05cab03add2e5541d6d172a60eb5cb952075a25ca863ace2e5391d641728d0eafcb872875785c3903ab92e1c41d5b170e10eac0b864075485c2743aa12e1321d4c170490ea54b822875245c10c3a8f2e07e
        else
          0x1e28a14af8f1390a55c7896852aa3c4240d5f1e1fa06ab0f0e5015fc786c80aec3c303f3ea1e169f9f10f0a8fcf78784e7e7ac3c243f3ce1e0d9f0898f060f842478247b75c3c0f3dba61e049e8a58f00cee66c7800773243be8381cb1def9c0af8ef64de52077ac6f2883bd33793c1de81bc9c0ef28de078778e6f02c3bc4378121de09bc050eeecdce1877706e6fc3bb53737a1dd91b9b90eebcdcda877526e64e3ba63731d1dd19b98d8ee80dcc447734684cc3b973425e1dca1a12d0ee44d09487716679d03b8833ce41dc299e6e0ee08cf36476f866ed63b7933769
      else
        if x < 3 then
          0x1e97a41a88f4a5209707a4c904b03d1d482531e8d241280f45d209307a28904923d0e482071e85a41028f4212081079fe903fe3cfc481fc1e7ca40fc0f3d9207d479e0903e03ced481ec1e6f23f960f36d1fca079aa8f8e83cd247c701e6623e158f3251f0a079808f7e63cbd47be91e5ba35838f2d11abf479628d5f43cae46af21e54235770f2951ab9879388d5c63c9946ae11e4b2356c8f24d1ab5c79208d59a3c8a46a571e43a35278f2111a93478fc8c1e43c7b460ea1e3c230730f1d51837878de8b74c3c6c45b9e1e34a2dcd0f19916e4878ae852c63c5442961
        else
          0x1f09a573d8f8412b9c47c1a95cde3e0a4ae651f02257318f8052b9647bf695c663df84ae291ef92430f8f7bd218547bd890c243de94860a1ef0242eb8f775217347bb490b963dd7485c11ee8a42df8f739216d47b9090aec3dc54856e1edfa42b50f6f1215887b6690abe3db04855c1ed6a42ac0f6a9215547b4290aa63d9e485491ecc242498f655212247b129088e3d86484451ec1a42220f6012110c7aee9087e3d744843c1eb8a421d8f5b9210e07ad69086a3d65484301eb1242160f51d20e5c7a889071a3d414838b1e9f241c08f4e120d987a6a906bc3d324835b
    else
      if x < 6 then
        if x < 5 then
          0x1f93a6e658fc91373047e3c9b9763f1b4dcb91f8aa6e578fc49372b47e069a5063f004d2801f7d267b98fbdd33db07de899ed03eee4cf371f75a67980fba133cb07dc498f5e3edf4c7ad1f6ca61b58fb5930da47da09868e3ecd4c3451f6225ca00fb052e4f07d76972203eb84b90c1f5925c818fabd2e4007d52971c03ea64b8dc1f5025c6a0fa752e3407d28971943e914b8c81f4725c620fa2d2e3047d0a971783e824b8b81f3e25c580f9e52e2b07cb0970703e554b8341f27a5c0a0f9312e0407c8c96ff83e434b7f81f1425ae38f8952d7107c3e963f63e1c4b1f9
        else
          0x201aa7244900b13915880529c8a440264e44e200ea7225100693911c802e9c88a40144e4422005a721f90021390f0800a9c87040024e4351ffe272198ffe5390a47fc29c5603fde4e2ac1feaa712f8ff49389707f9e9c4b03fcc4e2551fe1a71298ff01389407f7a9c4983fba4e2491fda271038fec5388147f569c3e63fa84e1e91fcca70158fe59380847f209c03c3f8d4e0161fc3a70078fe11380347efc9bebe3f7b4df551fb626f858fda537c287ecc9be123f634df081fb026f820fd7537c047eae9bdde3f544deed1f9e26eed8fce5377647e609bb9e3f2d4ddcd
      else
        if x < 7 then
          0x209baa190104d150c708262a8636412e54318208e2a1779046550b948226a85784110542b8207f2a147903ed50a1481d8a83c640e9541e020732a0eb9038d5075481aea7f7c40d453fb6206429ebf103154f5d8817ea7ae440bc53d6a2056a9c49902a94e2248142a70dc409e5386b204da9c34902614e1988124a69a6408f534c92044a9a51902194d2648100a569a407d52b42203d2959d101d13939880e29c9ba406e4e4db2035a726890195392d880c49c95c40594e4aa202b272539014d3929480a09c944404a4e49c2023a724c100f93924c80769c92040384e48c
        else
          0x210aaae0d9084957044841eab81e420c55c0521032ad2f1080d5695883faab4a641fa55a4920f8aa315907b95189c83d6a8c4841e85462120f2aa30f107895186c83bea8c3241dc5461620e9aa3099074151840839aa8c1841ca5460920e0aa2d8106f9516bc8376a8b5841b25458320d7aa2bc906b1515dc8352a8ada419d5455320cd2a2a81065d515308328a8a92418b544c320c42a25c90615512dc8304a895a41795440320bb2a1fc905cd50fdc82e0a87da416a543d320b3aa1e49057950dc082b6a86d8414c5435020a4aa1a79051950d308286a8690414054345
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x21692c7e310b3163e1c8592b1efa42c658f7b2161ac7b890b0163dbc857ab1eca42b758f3f215a2c79a90ac563ccc855cb1e5242a858db32152ac6d490a896369c853eb1b3a429958cc3214b2c65c90a4d632dc8520b195a428a58c572143ac62690a116312c8502b1882427e58c3f213dac61a909d56303c84e4b180a426f58c0321362c5fc9099962f7c84c6b17aa425d58b10212d2c58610951627c4849caed46424b5769921242bb4b909155da34847eaea58423c57528211b2afe1908cd57ee4845aabc36422a55e1921122ae979088557494843caba46421b55d19
        else
          0x21c93093e10e3d849e08718c24d643836115f21c0308aa90de98448c86eec223243746111721b8b088690dad83dcc86d0c1ed2436560f6721b1307ae90d658363c86acc1b1a435059a7221a6acd3510cf96444c8676b2212433859107219aac87e90cc9643e8865eb21e44329590ef21932c87290c8d6438c8640b21b2431a5909b218bac84890c516423c8622b210a430e590832185ac83c90c21641dc860ab20da42ff5903b217e2c81890be5640bc85ecb204a42f35902321782c80c90ba963fcc85ceb1fd242e458fe72170ac7ee90b6d63f6c85b0b1fa242d558fce
      else
        if x < 11 then
          0x222f37e7f9116dbf3f488aadf96e44526fcb52227b7e5611131bf2a0888cdf29644436f949221eb7c87910e9be434886edf20644346f901221737c6f910adbe374884adf17c44226f8b6220e378c991065bc624882cde30e44136f17d2206b488591029a44248808d1a86440168d3921fdb1e3810fe18f1b087e4c619e43ef630cd21f4b177790f998bbb487c0c321643dd6190921ed30c7f90f5d863f48796c31bc43c8618db21e2b0c6c90f09863588778c313e43b96189d21db30c4990ecd86244875ac302443aa6180a21d230baf10e8585d588736c2a86439861539
        else
          0x228f3dadd9146ded6e48a2af6b6045127b5ac22863daa911425ed5288a06f680445007b3fa227d3d928113ddec93089e8f648644f17b2412275bd911913a1ec86489c4f59c044df7acdc226cbd5e111359eaee889a6f576e44d07abad22653d3879131de9c348988f4e0644c17a701225dbd371112e1e9b688964f439e44af7a1cd2254b833191299c19648946e0cae44a07064d224d382899125dc14248922dfb4e448e6fda52245b7ece11221bf6608904dfb1e447f6fd8d223cb7ea9911d9bf54488e6dfa8e44706fd452236b7e9d911a9bf4e488c8dfa1644616fd09
    else
      if x < 14 then
        if x < 13 then
          0x22ffbfc23117d9fe1088be6ff07e45f07f83d22f6bfc1d1179dfd9b88bc8feccc45de7f66222edbfb2d11755fd67c8ba4feb3a45cc7f48e22e4bfa431170dfd0ec8b80fe86245b47f3f022d8bf9f6116adfc42c8b50fe20245a27f0f322cfbf87491665f045c8b2cf821a45937c10b22c83e08091629efe808b0ef7f3845817bf3722bf3df96915edefcac8af0f7e4245727be8b22b7bdf44115a5efa008accf7cf845547bc6f22a8bde369152deea3c8a90f751a45427b663229fbdb30914f1ed94c8a6cf6c9c45337b6462296bdb07914a9ed8348a4ef6c0645247b601
        else
          0x236d4508791b5e284148da3141a646ce8a0c92362c329f91b0a194d48d790c8de46b98646d2359c31de11ac218ee08d550c6ae46a186317234f4318691a6218c288d2b0c6044692862ff2347c317a91a1a183ac8d070c1d2467d85ea2233d42f4d119de17a588ce90bd1c467185e8b233742f40919a21757c8ccb0baaa465f85cf0232e42e761195a1667c8ca70b32a464d85957232542ca69191203c1c8c8301e0a463b80eef231c40776918ca02fec8c5f017f2462980bef2313405f691869fe48c8c2eff24246147f9172308bfc8a91821fe1388c0aff09646027f849
      else
        if x < 15 then
          0x23ddc68a991ee2345448f651a25e47af8d12d23d3456fd91e8e2b7e48f4115bde479d8aded23cd456f211e5e2b7808f231541c478e8aa0623c5c550091e162a7788f05153ac477f8a9d123bcc54e311dda2a6f88ee715372476d8a9ae23b5454d311d9e2a6848ec31532c475e8a98e23adc54c491d562a5f88ea5152ec474f8a97123a3452f191d0e297808e8114bb8473d8a5d9239bc52eb91cd2297348e5d14b96472b8a5c12392c526d91c8a293448e391499e47198a4c52389c526191c42292e48e151496e47078a4ad2380c524f91bfa292548dc71460c46e08a2fd
        else
          0x2449c90719224248380911b241b8488a920d92440c9017921fa480b090f7240504878920252437c9011921b24808090d324038486692019243048fff9217647fd490b523fe4485791fea2428c8ecb9213a47654909123a6e484591d35241b48dd0120ce46e709055235c4482791adf241248d6e9208646b68903722cf64818916712406482d792026416b490072090648009048123fec823b91fea411d48fe9208d647f19046923f5c822391fa2411148fc52085e47df9042d23ecc801b91f5a400b48fa11a30647cd8d18123e5468bb91f1e345d48f831a2be47be8d15d

private def refPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x24becfa93125de7d32c92e93e992496e9ebcf24b5cf5e2925967aea892c53d742495c9eb9f24accf5ca9254e7a21892a13d0fc494d9e87b24a54f438925067121c927d388fa49389c4372497ce09d924b2704e4924d3779a49209bb83248ecddc09245e6d72c922936b92490e9b55f2485cdaae924166cefc92053676a48f69b20e2479cd905923c26c82491db3640e48ea9b20624724d8e1923866c70491b727e0e48d893efd246949f7d9233e4fbc491932773648c693b91246049dc7922f64ee14916f2770648b493b79245449d2f922964e974913f241d8489c920e8
        else
          0x2521d453e92902a29ec947b514e24a37a89c7251a544de928c6a26ec945d513624a25a89af2511544d292872a262c9433513024a13a884725085441e9282aa204c940f510224a01a840224ff541fd127eea0fdc93f1507da49f2a6c0c24f7d3604127a69ae7c93cd4d73a49e0a678b24eed33c49275e99cb893a94ce4c49cea4e9324e5d27449271692bdc9385495da49bca0ad724dcd0566926da82b2c93674158249b0a0abf24d6d055a9269e7e4fc93493f27a49a19f93324cf4fc98926627dab8932b3ed4c498f9f63f24c64fb1e926267d8cc930d3ec6249809f52e
      else
        if x < 19 then
          0x2587dd51d92c32ea8e4960d750a64b03ba849257d5d25b92bdee92b495e3748d64aeeba469257459a5692b96cd28895c5669344adcb3224256cd991012b5acc85c95a76642a4acdb021725655810a92b06ba6b8957d5d3564abbae9a9255c574d312acab95dc955f5cada4aa9ae40f25535720292a82b5df0953b5aef04a97ad713254a56b8492a46b5c1c951d5adfa4a88ad5572542d6aa692a0ab552894ff5aa844a79ad53f253b56a9a929c2b4f8c94db5a7b24a6aad3d72533d69e692986b4d3c94bd5a69a4a58ad32c252ad69941293eb474894995a3944a46a8a87
        else
          0x25f9e711912fc3388bc97db9c45a4beace22a25f266f5592f8737aa497b198bbe4bd5cc5dd25e7e51f192f3328f84978d84df64bc3c26f125dee12e792eeb09714976984b264bb1c258925d16092612e7f0492097338219e4b96c10c525c6df49192e2afa484970f7d23e4b81be91a25bf5f48912dd6fa34c96e57d1a04b6fbe8cc25b65f46492d9af9e9c96c77cf3a4b60be79925ad5f3c792d5ef9e1496a37961e4b4ebcb0525a2de49792d0af24949679761ce4b39bb0dd259b5d86d92cceec344965b75fe44b27baf4c25925d7a412c7aeb9c8963175c9e4b15bae4d
    else
      if x < 22 then
        if x < 21 then
          0x266170f05132ff8781c9979c3c0a4cb9e1e022658707d9932b783ec09955c1f584ca7e0fa9264f7062f9326f831709931c18b04c95e0c552647f01c59323380e24990dc02804c83e013c263ef008f131eb8045898e9ae5ae4c71d72d52635eb949931a35ca2498c5aac864c5fd5639262ceaa979315b5549498a1a9cc64c4dd4e5926256a72b9311f539349883a9bee4c3ed4ded261dea6f5130e3537889865a947e4c2fd4a3d2614ea4f79309b527949847a93c44c20d49da260d6a1619305f50ae49823a847e4c0ed4235260467215930173908497ff9c50e4bfcce27d
        else
          0x26fbf1d28937d38e93c9be3c748a4de8e391426f2f1c881377f8e4209bb9c72084dd6e383026e9f1c161371f8971c9b89c4b7a4dc1e25bb26df712d8936e3895309b6bc4a904dafe22c726d67115e936a788aec9b4dc45624da0e228b26cef11409366b889fc9b2fc44ea4d91e224f26c77112293623888ac9b0bc44424d7fe214726be7109e935db8848c9ae7c42324d6ae20e726b3f106e93587883009abdc41784d58e209c26aaf104c1353f881e09a99c40e84d46e206426a0710261339b87ccc99c7c3e624cd7e1f12266a70f879334787c34999dc3e164ccbe1f0a
      else
        if x < 23 then
          0x276af808c13b4bc04509d99e00984ec9f004827637802013b0fc00f09d7be00384ebaf0018275bf800813ad3c00309d5ddf1c64eabef8e1275477c6b93a97be3549d3fdeeb44e9cef752274b77ba113a4fbdce89d0fdabd84e84ed5e8273f768c3939efb45f49cebda2c64e72ed1592734f5f741399bafb909cc1cfd764e5de7eb92728f3e499393b9f2449c97cf90e4e48e7c85271cf3ccb938db9e6349c5bcebee4e2ae75f5271272a4c938879523c9c3dca90a4e1be5483270c72a3c9384b947b09c1fca3d04e0ce51df2704f28ee138038e99c9bfbc74ba4dfae3a5b
        else
          0x27dffec4d93ee7f53bc9f6dfa9ca4fb3fd4e227d87ea6c93eabf379c9f4ff9bba4fa4fcddb27d0fe6e893e6ff35209f31f9a8e4f95fcd4427befe0f193debf07849eeff83ae4f74fc1d527b8fe0e593dbbf07249ed1f803c4f65fc01627b17e00713d73edd9c9eb3f6eba4f56fb75b27a9fdba893d43edd349e95f69884f47fb4c027a27da5c13d07ed2d09e65effcc4f2ff7fdd27967bfed93ca7dff449e35e7c584f17f3e28278a79f0f93c47cf8709e17e7be24ef6f0f722779f87b513bb7c079c9dd5e03ba4ee7f01db2772780e893b87c07349db7e02484ed8f0120
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x284003770941dc1b9cca0e80dcd2507106e66283703731141ac1b978a0d00dcb6506506e51282f829841416414b4ca0ac0a5a0505004a63282682530941281295ca08e094aa504404a4b282082524940ec0a47ca0700522a503502913281901484940b00a05ca0520501a5023026c32810013609406809adca02e04d6a5011002632807001309402c0095ca010004aa50050024b28010012493feffa2dc9ff1fd15a4ff2fe69727f7ff34a93fa7f6c709fcdfb6304fe3fdb0b27eefed5213f6bf6a809faffb5264fd1fda8c27e77ed4413f2ff69ec9f8bfb1584fc2fd8a8
        else
          0x289891528944ac85b08a25042d745125216b7289110b56944706e18ca232370c251161b85728898dc2a9442865cfca20e32e7a510113377287f099b6943e03638ca1ea1b1c250f20d8d7287786c6a943a4249aca1cc124c650e30926128700492c1437424950a1ae0e9ee50d4074ed286883a75943381d384a1960e9bc50c8074d6286283a69943081d324a1780e76650b9073a9285b039d3142cc1ce78a1600e73650ad073912853837db942901beb4a1420df56509e06fa1284d837cf142601be58a12a0df26509206f89284603780942241bbd8a10c0dddc508306eeb
      else
        if x < 27 then
          0x28fb9a8e3147b8d427ca3d66a13a51e532b8328f1195bc9477ccaddca3b8656da51d632aab28e99955094734ca71ca3946537a51c4329a328e0994cc946d4c404ca3646202251ac2de6728d496f2e9468cb75a0a3405bac8519a2d6e328cb96b7094644b3d9ca31c59eba51882702f28c293816946089c090a2fe4e040517c2701728bc9380a945cc996cca2e04cb52516d265a628b5132cf1459c9966ca2c84cb22515e2607328ad930349456098198a2aa4c0bc51522605b28a793028945248c78ca28c463c25143231d728a0118ea944e88a99ca26e454ba513422a5b
        else
          0x295ea2afb14ae9157d4a56e8abda52b4455ea2958a2af114a9515748a5448ab9e529f455cd294e22ae614a651572ca52c8ab945290454072946a2a0294a1d14feca5088a7f25281453ef293f229f6949e11492ca4ea8a492526f4198a293620cc1149990604ca4c683022525d41726292d20b8f1495d05c6ca4a882e22524e416032925a0b0094915049dca484824da523c4120b291ca0900948ccf1a78a46078d2c522d3c69329151e34494890ea9fca442754ea52183903c290a9c81c14848e40c0a41e7205852093527f29031a93e9480cd49cca4006a4e251fa351ce
    else
      if x < 30 then
        if x < 29 then
          0x29c92df4794e3d6fa34a712b779853865bbc829c1adde014e016eef0a6fab7766537a5bbb129ba2c4c794dc562614a6d6ad674536856b3229afaa1db94d7150eb4a6b2a87565356543a129a8288f714d3544798a68ea238e5344511c5299f2882f94ced44174a66aa20665332510292996270f594ca5387a4a6469bd8e53204dec5298d26ec194c5d37604a6229ba7e530e4dd3529842546f94c152a374a5fe94f9652fc4a7c92979a400c14bc120050a5d48ffb852e747fd82970a3fe814b791ff30a5b08ac4e52d54561d2967a2b0194b3115808a5928abf252c0455f7
        else
          0x2a2f37e9915161bf41ca8aadfa0a544f6e3672a26371ae95125b8d6ca88cdc6a2543d6e1e42a1d370f0150d1a723ca862d391a542e69c7f2a15b4e3c150a1a71d0a83ed3426541c69a112a0cb4d0795059a6820a826d3408540a699fb2a03b4cfc95011a67dca802d33e053fe699ec29fab35b394fc99ad74a7decd6b653ec66b5129f4b35a794f999ad14a7c0cb2c653dd6596129ebb2c8f14f5196458a79ccb22453cb6590a29e2b1c0814f098e030a778c699653b9634c129d9b088394ec1843f4a754c20d653a76106129d0b067394e7983374a730b7d3853955be98
      else
        if x < 31 then
          0x2a93c58a7954922c514aa3d14ac6551b8a5612a8c452a99544a2839caa1f141ba550c8a0db2a84c50689540e20860aa011042854f7860ea2a7a43071953c618388a9d70c1bc54e8860d62a72c30691538a18328a9b90befe54d985f7d2a69c2f8f9534217c74a99b0be2654ca85f112a6242ee19530617704a977081c654b8840e12a5941471952be0a384a95304c8e54a68263d2a5040e5b95276072b4a92efd9ee54947ecf02a48bf6761522ddbb9ca910eddba548576edb2a413b768951f1ca91ca8f2e547a54736fea32a3837f4c951a9bf50ca8cedfa8254616fd3a
        else
          0x2af24d473957866a374abb72d5d855d896ae82aeacb56f9574a5ab74ab9f2d59e55c996a0b2ae34b5009570e5a7f8ab812d3ec55ba9609e2adbcb04b156d25824cab632c11255a895ef82ad2caf7a1567e57b2cab392bd82559695b472ac9cad9e9563656cecab152b662558795b2f2ac24ad92955fa5118caaf7288c25575906b32ab948358955be41a9caad920d4a55668ff932ab1c7fc8955823fe0caabb1fef8555a8ff782aaa47fb7955463fdb4aa9d1fec6554b8ff612aa447fac155163fd50aa7f1e69a553c8f3422a9cc799d154ce390ccaa611c860552d8e423

private def refPage2 (_x : Nat) : Nat :=
  0xad374a1b05698a50d42b495284195a3e94204ad134a0f85683a492a2b4052491159ea8e99cacef474ba5671a3a352b35d1cd3159a28e678acc5465c6565fa32e12b2cd0c6b1595a86338aca7431965650a18c12b25509cb1591e84e38ac89427165641a13812b1dd06e2958e2836e8ac6b41b64562f9ec832b164f63e158a67b1e0ac413a8ae561d9d4552b0bcea139585275094ac1d3a836560b9d4192b044ea079581675034abff378ce55fc9bc5d2afb4d831957ce6c184abdb3564c55ea9ab1e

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

def db : Database := MinorProducts.database 62743 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1578).map item

theorem count : rows.length = 1578 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 2,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4997,[(62847,false)]) ∧
    item 1 = (4998,[(62850,false),(60501,true)]) ∧
    item 6 = (5008,[(62938,true),(62252,false),(62238,false)]) ∧
    item 23 = (5035,[(65997,false),(62278,true)]) ∧
    item 129 = (5200,[(98469,false),(2,true)]) ∧
    item 1577 = (7390,[(574877,false),(362,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62743 by omega),
    MinorLinks.extend,MinorDictionary1745.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62743 := by
    by_contra! h
    rw [MinorDictionary1745.outside _ (Or.inr (show 62741 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1745

-- cert38 section ProductTrace1745
-- Generated by generate.py from 1745 and model.py.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1745

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4997. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1745
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1745 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x196404f196004e01346571958655195065319486510130650193c04b193804a0124048011c64d011804501100431930042010404000fc03e192c03d00f003b00e864a00e403800dc036192403500d003300c864800c403000bc02e191c02d00b064600ac02a191464400a4028190c027009864200940241904640008c02218fc63e008402018f401f007863c007401c18ec01b006863a006401818e4017005863818dc0150050636004c01218d46340044010003c00e18cc00d0030632002c63118c000a0024008001c62f001862e18b462c001400418ac62a000c0020004000
        else
          0x1a1c0a1028009f02786861a1409d027009b02680991a10098025c6831a086811a0067f19f867d19f00960254094024c67b0248091024008f19e808e023467919e008c022c08a02246770220087021867619d408502100830208674020408019cc67219c467001fc07e19bc07d01f066e01ec07a19b466c01e407819ac07701d807501d066a01cc07219a466801c407001bc06e01b466701b006b01a866601a4068019c066199406501900630188664198c6621984061018005f017805d198065f017005b197805a016465d01600570158055015065c196c053014865a0144050
      else
        if x < 3 then
          0x1afc6be1af40e903a06bc039c0e603946bb03900e303886ba03840e01ae40df03786b803740dc1adc6b6036c0da1ad40d903606b4035c0d61acc0d503506b2034c0d21ac46b003440d0033c0ce1abc0cd03306ae032c0ca1ab46ac1aac6aa1aa46a81a9c6a61a946a403240c81a8c0c703186a203140c41a846a01a7c69e1a7469c1a6c69a030c0c21a640c103006981a5c0bf02f80bd02f069602ec0ba1a540b902e069402dc0b602d40b41a4c69202cc0b202c40b01a440af02b869002b40ac1a3c0ab02a868e1a340a902a00a7029868c1a2c0a5029068a028c0a21a24688
        else
          0x1bd413304c86f404c413004bc6f304b812d04b012b1bc812a04a46f11bc0128049c12604946ef04901231bb86ed0488121048011f1bb06eb047811d04706ea1ba411b046811904606e81b9c117045811504506e6044c1121b946e41b8c6e21b846e01b7c11104406de1b7410f043810d04306dc1b6c10b042810904206da041c1061b6410504106d81b5c6d61b5410304086d404041001b4c0ff03f86d203f40fc1b446d01b3c6ce03ec0fa03e40f803dc0f61b340f503d06cc1b2c6ca1b246c81b1c6c603cc0f21b146c403c40f01b0c0ef03b86c203b40ec1b040eb03a86c0
    else
      if x < 6 then
        if x < 5 then
          0x5f072c05ec17a1cac17905e072a1ca417705d817505d017305c817105c07281c9c16f05b816d05b07261c9416b05a81691c9072305a016705981651c887211c80164058c162058471f1c78160057c15e057471d1c7015c056c15a056471b05601571c6871905581551c607171c587150550153054815105407141c4c14f053814d05307121c447101c3c70e052c14a1c34149052070c1c2c70a1c24708051c1461c1c7061c147040514144050c1421c0c7021c0414105007001bfc6fe04fc13e1bf413d04f06fc1bec6fa1be413b04e86f81bdc13904e013704d86f604d4134
        else
          0x77474b1d281dc076c74907681d907601d71d201d607541d4074c7471d181d2074474507401cf1d107431d0874107381cd07301cb07281c91d001c8071c1c6071473f07101c307081c107001bf06f81bd1cf81bc06ec1ba06e41b806dc73d06d81b506d01b31cf01b206c41b006bc73b06b81ad06b01ab06a81a91ce81a8069c1a6069473906901a306881a11ce01a0067c19e0674737067019b066819906601971cd81960654194064c73506481911cd0190063c7330638732063418c062c18a1cc41890620730061c1861cbc185061072e060c18206041801cb417f05f817d
      else
        if x < 7 then
          0x8ec23a1db423908e076c08dc23608d42341dac23308c876a08c42301da422f08b822d08b076808ac22a08a42281d9c227089876608942241d9422308882210880764087c21e1d8c21d087021b086876208642181d842170858215085021308487600844210083c20e1d7c20d083020b082875e08242081d742070818205081075c080c2021d6c201080075a07fc1fe07f41fc1d641fb07e875807e41f81d5c1f707d875607d41f41d541f307c875407c41f007bc1ee1d4c7521d441ed07b01eb07a875007a41e8079c1e61d3c1e5079074e078c1e21d341e1078074c077c1de
        else
          0x1e687990a3828d1e6028c0a2c28a0a242880a1c7970a182851e582840a0c7950a082811e5028009fc79309f827d1e4827c09ec79109e82791e4027809dc78f1e3878d09d827509d02731e3078b09c827109c026f1e2878909b826d09b026b1e2026a09a478709a02671e18266099478509902631e1026209847831e08781098025f1e0025e097477f097025b1df825a0964258095c77d09582551df0254094c252094477b094024f1de824e09347791de07771dd8775093024b1dd024a09247730920247091877209142441dc42430908241090077008fc23e1dbc23d08f076e
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb8c2e21f142e10b802df0b787c40b742dc1f0c2db0b687c20b642d81f042d70b587c00b542d40b4c2d21efc2d10b402cf0b387be0b342cc1ef47bc0b2c2ca0b242c80b1c2c61eec2c50b102c31ee82c20b042c01ee42bf0af82bd1ee02bc0aec2ba1edc2b90ae02b71ed82b60ad42b41ed47b40acc2b20ac42b01ecc2af0ab87b20ab42ac1ec42ab0aa87b00aa42a81ebc2a70a987ae0a942a41eb42a30a887ac1eac7aa1ea47a81e9c7a61e942a10a807a40a7c29e1e8c29d0a707a21e8429b0a687a00a642981e7c2970a5879e0a5479d1e702940a4c79b0a482910a4028f
        else
          0xccc3320cc47f50cc032f1fd032e0cb47f30cb032b1fc832a0ca47f10ca03271fc03260c943240c8c7ef1fb83220c847ed0c807ec1fac31f0c787ea0c747e90c7031b1fa031a0c647e70c603171f983160c547e51f907e30c503130c483110c407e20c3c30e1f8430d0c307e00c2c30a1f7c3090c207de0c1c3061f743050c107dc1f6c7da0c0c3021f643010c007d81f5c2ff0bf82fd0bf07d61f542fb0be82f90be07d41f4c2f70bd82f50bd07d20bcc2f20bc42f01f442ef0bb87d00bb42ec1f3c7ce1f347cc0bac2ea1f2c7ca0ba42e80b9c2e61f242e50b907c81f1c7c6
      else
        if x < 11 then
          0xe3881a0e3438c20648180e2c38a205c3890e208160e1c3860e148150e103830e0838120503800dfc813204837e0df437c0dec8110de837920403780ddc80f0dd837520383740dcc3720dc480d0dc036f0db836d203036c0dac80b0da83690da036720283660d948090d9036320203620d848070d8035f0d7835d201835c0d6c35a0d6480520103580d5c8030d5835520083540d4c8010d4835120003500d3c34e0d347ff0d3034b1ff834a0d247fd0d203471ff03460d147fb0d103431fe83420d047f90d0033f0cf833d0cf033b1fe033a0ce43380cdc7f70cd83351fd8334
        else
          0xf888460f843e021143df0f788440f743dc210c3db0f688420f643d821043d70f588400f543d40f4c3d220fc3d10f403cf0f3883e0f343cc20f43cb0f283c90f2083c0f1c3c620ec3c50f1083a0f0c3c220e43c10f0083820dc3bf0ef83bd0ef08360eec3ba20d48340ee43b820cc3b70ed88320ed43b420c43b30ec88300ec43b020bc82e20b482c0ebc3ae20ac3ad0eb082a20a43ab0ea83a920a03a80e9c82720983a60e943a40e8c8250e883a10e808240e7c39e208c39d0e70822208439b0e688200e643980e5c396207c39520783940e4c81d0e4881c0e44390206c38f
    else
      if x < 14 then
        if x < 13 then
          0x109042322108831088421108041f107841d2208881107041b220041a106487f106041721f887d21f04161054414104c87b104841121e8410103c40e1034879103040b102840921e0408101c877101840521d8404100c875100840121d087310003ff21c83fe0ff48710ff03fb21c03fa0fe486f0fe086e0fdc86d21b086b21a886921a0867219886521908632188861218085f217885d217085b216885921608572158855215085321488510fd83f5214084f21383f40fcc3f20fc43f0213484c0fbc3ee0fb43ec212c84a0fac3ea0fa43e821248480f9c3e60f943e4211c3e3
        else
          0x22d48b422cc8b222c447311c847111c046f11b88b011b446c11ac8af11a846911a046711988ae1194464118c46222b48ac22ac8aa1184460117c45e22a48a8229c8a6117445c116c45a229445922908a322888a1228089f116045722784561154454114c4522274451114044f113889c113444c112c44a226c4491120447111889a1114444110c4422264441110089810fc43e225c896225443d10f089410ec43a224c43910e0892224443710d889010d4434223c88e223443310c843110c088c222c88a222442f10b8888221c42d10b088610ac42a10a4428109c8851098425
      else
        if x < 15 then
          0x23484d613548d113504d323404d213444d0133c8cf13384cd13304cb13288ce13244c8131c4c613144c4130c4c223344c113004bf12f84bd12f08cc12ec4ba12e44b812dc4b612d44b4232c4b312c84b112c04af23288c912b84ad12b04ab12a84a912a08c8129c8c712984a523184a4128c4a212844a0127c8c5127849d127049b231049a12648c31260497230849612548c112504931248491124048f230048e12348bf123048b22f848a122448822f4487121848522f0484120c48222ec481120047f22e847e11f447c11ec8b911e847911e047722e047611d447422dc8b6
        else
          0x14cc8f514c853114c052f23d052e14b48f314b052b23c852a14a48f114a0527149852523c0524148c8ef148852123b8520147c8ed147851d147051b23b051a14648eb23a8518145c51614548e91450513144851123a0510143c8e7239850e14348e5143050b14285092390508141c8e314185052388504140c8e123808df1408501237850013fc8dd13f84fd23704fc13ec8db13e84f923684f813dc4f613d44f413cc8d913c84f113c04ef13b84ed23604ec13ac4ea13a44e8139c8d713984e513904e323584e213844e0137c8d513784dd13704db23504da13644d8135c8d3

private def selectorPage1 (x : Nat) : Nat :=
  if x < 17 then
    0x247058c162c58a1624588246c91a161c5861614584160c5822464581160091815fc57e245c57d15f091615ec57a245457915e091415dc576244c57515d091215cc572244457115c056f15b891015b456c15ac56a15a4568243c567159890e1594564243490c158c5621584560242c55f157890a157455c242455b15689081564558241c55715589061554554241455315489041544550240c54f1538902153454c2404900152c54a23fc54915208fe151c54623f454515108fc150c54215048fb23e854014fc53e14f453c14ec8f923e08f714e853914e053714d853523d8534
  else
    if x < 18 then
      0x17a85e917a05e724f85e6179493d17905e317885e124f05e0177c5de17745dc24ec5db17685d917605d7175893a17545d4174c93917485d11740938173c5ce24dc5cd17305cb24d85ca17245c8171c93517185c524d093317105c3170893217045c016fc5be24c45bd16f093016ec5ba16e45b824bc5b716d892e16d45b424b45b316c892c16c45b024ac5af16b892a16b45ac16ac92916a85a916a05a724a05a6169492716905a324985a21684925168059f249059e1674923167059b16685992488921166059724805961654594164c592247c91e1644590163c58e163491d
    else
      0x256c95a18a46282564627189895818949571890623255862218849551880954187c61e254c61d1870952186c61a1864618254461718586151850950184c612184494f184060f183894e253460d183094c182c60a252c6091820607181894a1814604252460318089481804600251c5ff17f894617f45fc17ec5fa17e494517e05f717d85f525105f417cc5f217c494325085f017bc94117b85ed25005ec17ac93f

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        0x539014a4051cc143404fd013b404e48137204d48133204c4812f204b4812760485811d40465011540445010d4042501054040c8101203fc80fb403dd00f3403c480ed4039d80e34037d00da5035900d15032d80c92031c80c3402f940bc202e100b4402bd40ad202a500a54028c809f40274809b20264809720254809320244808f2023480885020d407e501e18073501b940686019100604017100584015100513013500494011c8043400fd003b400dd0033400bd002d200a500254008c801e5006cc0192005500114003c800d2002c80074001480005
      else
        0xa35028940a150281409fc827d209ec8279209dc8275209c5026d409a5026540985025d4096502572095482532093d024b4091d0243408fd023b408dd0234308c1022e208b0822a208a0822620890822040871021840851021040831020a2082082062080901fe407e901f6407c901ee407b081e84079101e04077101d84075101d04073101c84071881c42070881c0206f881bc206e881b8206d881b2406b901aa406a081a62069081a220680819e20670819840651019220631818840611017e605e18172605b9016a40599016240579015a4055901524
    else
      if x < 3 then
        0x1085841b6105d04134103d040d2102c84092100603fb60fc683e980f8d83dd60f5603cf60f2583c360eee03b560ec503ad40ea8c3a460e81039c40e61039260e31838840e11037e60de1837440dc1036c40da1036260d71835840d51035040d29834460cf9833860cd1033040cb1032840c91032040c74c31940c58c31420c48831020c38830a40c19030420c08830020bf102f840bd882f420bc882ec60ba882e820b9102e220b8082dc40b6102d620b5082d220b3902ca40b1902c240af902ba40ad182b040ab102a840a9102a040a71029840a54c2914
      else
        0x16e085b6216d085b2216b905aa4169905a241679059a4165905933163d058b416158581415f50575815c5056d415a5056541585055d4156505554154c85512152d85474150d053f414ed0537414cd052f414ad05274149485232147d051b4145d05116143505076140d04ff413f484fb213e484f5413c504ed413a144e44137984da4135904d24133904c86131104c0412e984b4612c104ac4129984a241271849841242048a612118480411e98476411c9046c611a1046441181045c41161045261139044a411190440610f10438410d1042f510ad04274
  else
    if x < 6 then
      if x < 5 then
        0x1cdd073341cb5872761c8d071f41c6d071741c4d070d61c25070541c0506fd41be506f541bb9c6e861b9106de61b6906d641b4906ce41b2906c461b0106bc41ae4c6b541ac506ae31aa906a641a89069e41a69069641a4cc68f41a2d068741a0d067f419ed0679219dc8673419bd066b4199d06634197d065b4195d06516193506494191c86452190c863f418ed0637418cd0631218bc862b41895862141875061941855060f6182586054180c85fc717e105f4417c105ec417a105e44178105dc4176105d44174105cc4172105c44170105be216f085ba2
      else
        0x223c888d2222c88892221c88852220c8881221fc887d221ec8879221dc8875221cc8871221bc886d221ac88692219c88652218c886122175085942158c85242139084a421190842420f9083a420d90832420b9082a42099082242079081862049880e4202188044200107fc41fe107f441fc107ec41fa107e441f8107dc41f6107d441f4887d021f3887ca41f1907c241efcc7bb41edd07b341eb947aa41e9907a241e79079861e54c79141e38c78a41e19078241df9077a41dd9077241db5476941d95076141d75075941d55074f61d25874541cfd873b4
    else
      if x < 7 then
        0x27c989ef327ad09e38277589d94275509d14272609c54270509bd426e509b5426c509ac5269989a242680899e22670899a2266089962263dc98b426158980525f8897c225e88974625c88970225b889695259c89652258c89612257c895d22565095362539494952511493e624e90936424d08932224b9092a42499092422481091c42468891822449891022438890c2242109044240108fa623d548f3223ae08e74238d08df4236d08d92235c88d16233508c76230588bd422e508b5422c508af222ad08a74228d089f42270c8993225c88952224c88912
      else
        if x < 8 then
          0x2e9d8ba342e7d0b9b42e5d0b9342e358b8942e150b7f62de94b7642dc54b6d42dac8b6382d7d0b5b42d5d0b5342d3d0b4b42d1d0b4342cf94b3772ccd0b2f42cb48b2852c910b2042c710b1842c510b1042c310b0842c110b0042bf88afa42bd90af242bb90aea42b918adf52b6d0ad742b50cad042b298ac642b090abe42ae18ab442ac10aac42a9d4aa342a848a9c52a598a9242a390a8a42a118a80429f10a78429d88a74229c10a6c429a10a64429810a5972949ca4b729158a3f628e94a34628c88a2e428a90a24628798a1592839ca05927fd89f87
        else
          0x32050c7d431e50c76331c90c6e431accc674318d0c5e531654c55431450c4f2312d0c47431058c3d430e50c35430c50c2b630994c20630788c1a430590c12430318c084300d4bfd62fd9cbf242fb90bea42f990be062f710bd842f54cbcf62f2d0bc562f050bbd42ee50bb542ec50bad4

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x108bb8763cc3b7541dbad108be8845dc3b1e81d8cf0edae076ce44195a20ca70ec660825b4412ce1e63d0ed92076bcc40eea2076f0ec58076b4c40db6206d90ed77076b2c4088a2043f0ed29076b2440736203990ed2807633c3b3b41d9bf0fa3a87d1bc3b2b01d94d0f7b987bdc43b2601d92b0ec7a07b8ec3dc721ee330f7188764703dc5a1ee270ec87079a1c3dc201d8cf0f5ee87af5c3b1e81d8f50f5ed87af643b19c1e66d0f5da0798ec3cccc1d8cf0ec7107adf43d6ee1d8ab0ec6e0763343b1601eb0d0f58387ac143d5fe1d8bc
        else
          0xf0ab07810c3bd941dfd30f0130780a43bfa81dfdb0ef5207a2043ccb01df1d0ef52077b444ad0c1decb0ef5207a14c4ac7c250db1286c89434c4a1a21de601280a89403c4a01a250070ef2b093414499fe24cfd1267b8933c04998a24cbf1265e8932dc3b5161de601162288b0fc4587a22c370ee7808a26c4513222893114488774683b97e224f3112788893ac449d21d95e0ee3c888214440fe1d94c0ee13886b344358e1d9300edd58859ec42cf21dc0e0ee088859ec42cf21dbac0f3d488544c42a221e63410a558852a43b7f42117d
      else
        if x < 3 then
          0x17ea68bf51c3b1541e613179028bc7fc5e3fa2f1f70f2710bc7d45e3de1e38d0f3080bc7945e3be1e181178f50bc7b45e3ce2f1e5178ef8785f85e3162f1890f0bd8bc6385d69a2eb47175a28bacfc3ca9c1e5b9173e28b9efc5cf7a2e7b70eefb07a87c3ccb01ea070f32c0b18ec58c721e03b1631f0b190c58c822c63b1631c8780f03c7f21dfda159ca8ace3c3bfa21e3da0f1dd8ab95455c9e1dfa61514e8a8a5c5452a2a28f15144078b9c3be381e28514b068a581c3bdcc29275149378798f43c4e01e94f145c309eef44f76e1df5b
        else
          0xd700068c60596302c90ec5800125c3b15c001970ec580762c40032c1d8af0024b00062c3b1601d8b1000c50762bc009141d8b1181328c097c604ba30257000410762c46048a3023f1811e8c08dc000bc1d8af180c98c0644006ec0006b180c58c06243b1601d8b1180c68c061c000d40003b180ad8c05643b1600002f180a98c05443b1601d8b1180aa8c053c0005c1d8af180a58c052400644000170ec580762c40002c1d8af0018b0762ac5fee62ff710002a0762ac5fb462fda1000420762ac5fae62fd710002a0762ac0004800019
    else
      if x < 6 then
        if x < 5 then
          0x18f7b8c7bd463dde1d8c60007e8c7bb463dce1d8c60006c8c7b3463d8e1d8c60ec588c10546081e3040d1820380089800a06303e5181ef8c0f74607ae1d8ae0ec588c0f94607be303dd181eb8008083b162303d5181e78007d83b162303a5181cf8007183b1623039d181cb8006e80035e30393181c88762c03b16230395181c78006b8009463038d181c38762b83b1623038d181c38006883b1623030d181838007a800376302db1816c8762c03b15e302db1816c8012e83b15e001bb1816b0006bc605a6302d10ec580762c4605aa302cf
        else
          0xec678c97ac64bd2002780ec678c978c64bc20026c192ee8c975c004c21d8ce0ec678c976c64bb2002600ec678c974c64ba2002540ec678c972c64b92002480ec678007703b19e001d00ec678007103b19e001b80ec678006b03b19e001a00ec678006503b1a2004880ec678006203b19e3257b192bc8004403b19e32563192b08003b03b19e32553192a88003503b19e0005c0ec678001403b19e000440ec678000e03b19e0002c0ec678000803b19e00014000dd8c8f6c647b21d8cc0ec638c854c642a2000e4000668763180021231efd
      else
        if x < 7 then
          0xfb8763b83b1e2004f60ec778007d8003d61d8ee0ec788013a83b1de001ea0ec778cfa4c67d220008e001c18cfa2c67d121d8f00ec778cfa2c67d12000820004d8cf77467bae1d8ee0ec778cf74c67ba20008e0ec778cf72c67b92000820003b8763b83b1e2003760ec778001d83b1c63370319b80800a703b1be334f319a788cd3d83b1be334cb19a648cd3380025a32fcb197e48763700016a32cf3196788763700013a32cdb1966c8763703b1ba000840ec678c98ac64c52002780ec678c982c64c12002480ec678c980c64c020029c
        else
          0xec790009543b1e81d8f50012a0763cc00aa8002490ec7a0763d400490341cb1a0e48006243b1e8000ed1a0c98d06443b1e81d8f51a0ca8d063c001d8000e11a0c58d06243b1e81d8f51a0c68d061c001c0000f91a0ad8d05643b1e81d8f51a0a68d051c001c0000d50ec7a0763d4001a81d8f3001ea00086c6803a340170ec7700083c6802a3400f0ec770763bc68016340090010100065c67f2a33f8f0ec7700086c67eba33f570ec770763c467eba33f570028d0763bc67eb633f590010d0763c40043633f5a0ec778cfd2c67e9200202
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1bd838764880028a37af51bd778764883b24637af31bd78800510002ba3788d1bc43876488002723786d1bc338764883b23a3722d1b9138dc8c83b1ea343451a19f8d0cf46866e0029c0ec7a8d0c946863e002840013c8d0c6c686321d8f40ec7a8d0c746862e00278001368d0c4c686221d8f4001308d0c2c686121d8f40ec7a8d0c346860e002600ec7a8d0b94685be002840ec7a801614685c0002791a16d8d0b643b1e81d8f51a16e8d0b5c004f00026d1a1698d0b443b1e81d8f51a16a8d0b3c004d81d8f51a1668d0b1c004c000555
        else
          0xec978004fc704680013f1c1098e08443b2601d92f0009f8e08500084e1d92e000938764c03b262001260ec978010983b262381f51c0f7800378001be381d31c0e88764c00018e1d9300ec988003183b25e003c6001bf8e06d47035e1d92e0ec988e06d47035e0007e000338764c03b262000660ec97800d983b256381431c0a08e04ec702720029c0012a8764a83b256002541bfea8dff3c0032a1d92a0006a8764a83b256000d41bf2a8df93c0002a1d92a1bf268df91c000121d92a000fb8764a0000ee1d9280ec93800da8002ba37b0d
      else
        if x < 11 then
          0x1c1e58e0f240054e1d9300ec978e0f2c70792005a61c1d68e0e9c00abe383a51c1cf8764b83b262383ad1c1d38e0e947073e0025e1c1c68e0e1c00a8e1d92e1c1c58e0e240048e1d9300ec988e0e347070e002461c1968e0c9c009fe383251c18f8764b83b2623832d1c1938e0c947063e001fe1c1568e0a9c0093e382a51c14f8764b83b262382ad1c1538e0a947053e0019e0ec988e0a347050e001861c1258e09240030e1d9300ec978e092c70492004860021f8e08d47045e1d92e0009f8e08cc704621d9300ec988e08d47045e0013e
        else
          0x1d96e8ecb5c765aa3b2cf000410765647656a3b2af1d9568eca9c000d41d9591d94a8eca3c000a40009b1d9058ec8243b2b01d959001858ec5283b29a3a46d1d2338e9194748be0025e000cf8e8dcc746e21d94c0007e8e54b472a4e1d93e0ec9f8e504c7282200054000ae8e4dd4726de3936d1c9b38764f800212392bd1c95b8e4ad47255e1d93e0002a8e46547231e1d93e000248e46347230e1d93e1c20d8e106400566384131c2088764c03b2623841d1c20b8e10547081e002b21c2058e10240054e1d9300ec988e10347080e002a6
    else
      if x < 14 then
        if x < 13 then
          0xecaf00049c3b2bc000670ecaf07657c0000c1d9591db068ed81c76c0a3b5ff1dafe8ed7dc0044c1d9591dafa8ed7bc76bda3b5e70010d07656476b7a3b5b71dada8ed6bc76b5a3b5a71dad28ed67c004041d9591dabe8ed5dc76aea3b56f1dab68ed59c003d41d9591daa68ed51c76a8a3b53f000e907656476a7a3b5371da9a8ed4bc0038c1d9591da828ed3fc769fa3b4f71da7a8ed3bc003441d9591da6a8ed33c7699a3b4c7000c50765647679a3b3c71d9e28ecefc003a41d9591d9968ecc9c7664a3b31f00059076564765ca3b2df
        else
          0x210459082240030e1d9d00ece7907d2c83e92003c60ecdf9042cc82162410ab208548007a8003a641095208478766f8009a641093208488767003b37e41093208488007483b37e4106b2083490418c820c2001a20ece09040348200e0051a000e9903e5481f1e1d9be2071690389c000761d9be0ecdf90314c818a20030b206230010548172a40b8f0ecdd0766f48172a40b8f0008a0766f4816da40b67205b2902d7c001c81d9bd2052690291c8148a40a3f0002a00042481216409090ecde0766ec8121640909002040ef1347788e00187
      else
        if x < 15 then
          0xed61945a2ca2d120009c0ed2e92bbb495dce4aee52576f800af83b4ba4ae0d257038007983b4a64a91b2548c92a44c95222002840ed2992a42c95212002780ed2992a38c951c24a8db2546c92a34c951a2002600ed2992a2cc951624a8ab254548009203b4a64a87b2543c92a1cc950e2002840ed299298cc94c62001100ed2992982c94c124a603253008003803b4a64a5eb252f4800320002224a5d5252e78769483b4a24a10d25083928414941fe000820ed0b9182cc8c162000b4000549178b48bc4e1da160eced90a12c85092000c8
        else
          0x7a076b4c000801dad30001a076b4c000205284b2942480079c3b5a01dacf2942594a124009cc5270b2938480049c3b5a01dacb002ce94910ca488252436001489490d4a485e1daca0ed6594902ca481252403292008009803b596523d3291e8800a403b596523cb291e4800a10004925238d291c3876b28a455a522a7000dc876b283b5965218b290c494860ca430200110290b694859c001f21daca000f59477aca3bd21dac80ed649474b4a3a4e51d2528e8f8002c83b58651a0b28d0494680ca340200144000969467b4a33ce1dac2

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x2a861954304aa176550b9001011540d4aa05e001af0ed79076bccaa06655031000d71540b4aa04e001a30ed79076bccaa05655029000d1153bd4a9dde001af0ed79153bb4a9dce001a30ed79076bcca9cd654e690004100023ca9b6a54daf0ed7900014ca9afa54d770ed790000bc3b5e41daf300017076bcca9a9654d4900005152d74a96ae001b50ed77000644a969a54b470ed7714ad94a56be52b5d295ab800a043b5a41dad32953594a9a40036852a252950f94a874a542e001610ed69076b4ca5366529b100080076b4ca5356529a9
        else
          0x2cc67800808003165984b2cc24876ce000406597d32cbe8876ce03b66e001d32cbc70012bcb2eca5975f0ed9b076ce4b2eca5975f000d7076ce4b2eba597572cbaa965d3c0032c595f32caf880008c3b6701db372caf99657c4006441db392ca3696519cb28ca5945f2ca2e96515c0002c001152c9ca964e3c3b6641db332c9a5964d2400198001152c88a96443c3b664000f12c87296437c3b66455f5b2afac8009143b60855f4b2afa48009143b60855d532aea88004043b60855d4b2aea48003d43b608000d10ed82076c14001a01daf3
      else
        if x < 19 then
          0xedb29719d4b8cde5c66a0edb2971994b8cbe5c65a0edb2971954b8c9e5c64a2e1f6970f9c0042a1db5e0edaf970facb87d2002142e1f2970f7c003e21db5e2e1ee970f5c003ca1db5e2e19e970cdc002aa1db5e2e19a970cbc002c21db5e2e196970c9c002aa1db5e2e192970c7c002621db5e2e18a970c3c002621db5e00050876d783b6be000a00004a876d783b6be0009400038876d783b6c2003700edaf8001c03b6ba5c2052e0ff800a70b816a5c0af0013a876d58004a25c08d2e043876d5800a06598d52cc67876cd83b672598d5
        else
          0xedd61847b4c23ce002030edd3076e9cc23d6611e9001010002ccc1dfa60ef70edd300023c3b74c1dba700047180f2cc0792002a50edce180c0cc0602002213017d980be43b738602f3301788008543b738602db3016c8008543b738001f130165980b243b7381db9d3001298007c000c8000c12f081978404bc1f65e0f90edc00002a4bc1d65e0e92f0719783843b700000792f0659783243b7001db810003617254cb92a25c94b2e4a497250cb92821db640edb2971ad4b8d5e5c6aa0edb2971a54b8d1e5c68a0edb2971a14b8cfe5c67a
    else
      if x < 22 then
        if x < 21 then
          0xee0418a814c53fe002b10eddf18a7f4c53ee002a50eddf189ef4c4f6e001550eddf189ed4c4f5e001610eddf189eb4c4f4e001550eddf0004c43b77c1dbbf00098076efcc4dd6626e9000321857ccc2be20026d0edd61857acc2bd2002610edd6076eb4c2bda615e7001301855ccc2ae20026d0edd6076eb4c2aea6156f00136076eb4c2ada6156700130076eacc2ad661569002b0076eb4c2aaa6154f30aa698551c0049000111309dd984ee43b75800111309bd984de43b758000ed0edd6076eb4001d81dbab001f61849acc24d200021
        else
          0x352108004f8d46ea6a36f0006f8770983b84e6a33335198800378d3a6a69d2f0016a877078d3a3a69d170016a8770780056269d1534e87877078d360a69aff34d7e9a6bdc002aa1dc1e002b69a0c14d05fe1dc0e0ee089a0c14d05fe0026c0ee07800a44d059c680d3340688003843b8201dc0f340699a0344007c01dc0d0011999f4c83b81667d0333e80800838002ea6793333c988770200025a678eb33c748770203b812677d533be7800210002ea676b333b588770203b812676b533b578005d03b80e0017533b57000544ced0667681
      else
        if x < 23 then
          0x3837b800b543b90c706853833f800a04e0cfa706770ee431c19d4e0cde002750ee43077224e0cea7066f002ba1c1974e0cae002750ee43000704e0b0a7057f0ee4307721ce0ac670561000c21c0ab4e054e00041381529c0a7c3b90c6f2b3379588007fc3b8f000187379359bc9a43b8f06efb3377d880007c3b8f01dc79377ba9bbdbc0003c0003d36f869b7c1c3b8cc0006136e529b727c3b8cc6b1e5358ef9ac774d63ae6b1d5358e78770c83b84e6a62b353149a988cd4c420025e3523a9a91bc0033e1dc260ee139a90acd48526a423
        else
          0x3e18f8774f83ba827c3253e18f8010803ba7e7c2f33e1788003903b9ea7786d3bc339de1c8eed86776c13bb5d9ddae43b9e8001013ab5d9d5ae43b9b0746753a33780097c3b97c1dcbf3a3399d19c4004bc000eb3a1d29d0e7c3b97c742b53a15780007c3b97c73a5339d2880074c3b9681dcb539d069ce81ce740a739ff000d10772d4e71ca738df39c6e9ce35c003bc1dcb539c6a9ce33c003a41dcb539bf69cdf9ce6fca737df000410000ece6f16737890ee5a00008ce6ee6737710ee5a0772d4e6d1a736870001d1c1c14e0dfe706fd
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x328776290186680c31000ff8776003bb0280b35405978004f8005027f0c33f8608775903bac6002813f85f077594fe17a7f0b7001401fc22cfe112002450eeb2077594fe11a7f08700122077594fdf8a7efbf002609fbee83baca7efb53f7d78006d0fb96a7dcaf000cf877548fb6ea7db6f0006f8775483baaa7db753edb7800f783ba8a7cb453e59f9f2cf4f966e0023e0eea280137cf9540002333e5199f28c43ba881dd450026f9f2680003767c98b3e4c4877510f8da67c6d1000298775103ba827c58d3e2c3800ff0002427c325
        else
          0x3f8778d83bc628deed46f73a37b951bdbe002600ef18a37a951bd3e8de9d46f4b800a70001f28dc2b46e148778c03bc628dbf546df7a36fb51b7ce000c80004da35cb51ae4e1de2a00029a35b551ad9e1de2a44c0ea2605c005aa1ddf600110a25c1512dfe1ddf644b66a25b1c003ca1ddf60eefba25b2d12d92001e40eefba251cd128e200094000f3a20fad107d21ddec0eef5a20fad107d2004e600060a1b50d0da821dddc40cfea067dc0042a1dd8a40c9aa064bc002c21dd8a40c86a0641c0024a1dd8a000508776283bb1600070
      else
        if x < 27 then
          0x1bd00018c3bd481dea3001b100012c3bd481dea3001a50000cc3bd481dea30019900006c3bd481de9f4b511a5a8840054896a0d4b503800a943bd3c1de9f002d2a5a8183bd3e96a0b4b504800a912d2ba969570010a877a783bd3e9695b4b4ac800850004f295fcd4afe3877a583bd2e95fcb4afe48009e12bb2a95d8f00088877a583bd2e95d934aec88004412af66957b100059877a503bd1e9562b4ab148005700028a956154ab07877a38002c28f73b47b9c8779203bc928f70d47b838004900024e8e42d472138778d91c6ea8e36f
        else
          0x4b61aa5b0bc3bd4c000d94b60ea5b05c3bd4c000614b5c2a5adfc3bd4c000494b5b6a5ad9c3bd4c1dea700018077a952d68a96b3f0017525acad2d652002d30ef5225ac4d2d622002a30ef5225abed2d5f20028b0ef52077a8c004e696aec0ef5180096d2d5b80016b0ef5200054c3bd481dea3002290004ec3bd481dea30021d00048c3bd481dea30021100042c3bd481dea3002050003cc3bd481dea3001f900036c3bd481dea3001ed00030c3bd481dea3001e10002ac3bd481dea3001d500024c3bd481dea3001c90001ec3bd481dea3
    else
      if x < 30 then
        if x < 29 then
          0x5877b983bdce0000a0ef72a6999534cbe000f000084a68fed347f21dee40ef71a68fed347f2004080ef68a636d531b5e98dad4c6d3a636e9317e698bf14c5f5a62fa43bda0001970ef5e077ae52f88a97c3f4be1ea5f0dd2f86a97c2f0017525ed8d2f6c20025b0ef5c077add2f6c697b61002ad25ed6d2f6b20025b0ef5c25eb2d2f592001b30ef5c00066c3bd701deb70024d0004852dd0a96e7f4b73ea5b9dc3bd4c1dea74b719a5b8c4001e0001214b642a5b1fd2d8fa96c770ef530004252d8ba96c574b62aa5b13c3bd4c000f1
        else
          0xefad077d7400790a0a4d505238000243beb41df4d500a2a804fd4027aa01375009928030d40182a00bb5005c877d3140066a003150015a800a43be98a001350008a8002d400121df4c0efa3a7ed0d3f6829fb3b4fd9c800ba83be929fa3d4fd1b8014a93f45a9fa2700109877d18003f61df460efa48013e83be569e3f34f1f8800540001829e1054f07f877ca8001529e0ed4f073877ca83be56000904ea4da75264004e61df140ef73a6a74d353a2001f6000c5877b983bdce0018a0ef73a6a18d350c29a85b4d42c8002080002e1dee6
      else
        if x < 31 then
          0x546f7aa37b551bce1dfde0efeaaa25155127ea893d5449b800b29511b6a88d900159877f50002661dfd40efe98010c8001a61dfd40efe9800f48000e61dfd40efe9800dc950286a81415409daa04e550266a81310efe6077f355002aa800f54004077f254f48aa7a3f53d1ea9e8dd4f464a788353c40a9e1ed4f0f21dfc800124877e98001aa1dfa60efd38003203bf4aa554552a9fa954f54aa6e0023e000f5877e90000ee1dfa400035877e91452e6a2971514b5a8a5a43bf001df81514a50009543beb4002490efad077d7400a90000c9
        else
          0x57a552bd1355e88eaf44557a1fabd0f55e86e1e03a0f01eabd1355e88eaf43d57a1babd1003c04e000eb571020003ad5c3c6ae1e10f01407807d5b886adc4156e1dab70e55b866adc310011f07804558c2aac60f56306ab181c005a41e011562b2ab157c004e4ac4835624080072c3c020ac47b5623c80072c3c0201dff355621aab10555876aac3955619aab0c4005941dfe954d92aa6c7c000c00010954cddaa66e43bfd01dfdf54909aa48455240c1dfdf548e1aa47055236c1dfdf548d9aa46c55234c1dfdf54839aa41c5520cca8df5

private def payloadPage2 (x : Nat) : Nat :=
  if x < 36 then
    if x < 34 then
      if x < 33 then
        0x62022b100fd8807ac40370f0bd07855d84286c21416109db084e4005381e15560e22b070fd8387ac1c370011f303cb581e4ec0f256078f8785283c226bd0435e820af40ed7a072002ca000548784083c206bba2b5dd148002716ef4ab779f000d98782d83c0f6b3b4359da0aceced676720023e0f027ac310d61882b0c3b5861cac31195f14aaf89f57c4eabe25d5f12aaf88f57c46abe21c3c074af7cd57be3abdf155ef7eaf7bd57bdb8780e95ea4aaf51f57a8eabd45d5ea2aaf50f57a86abd41c3c0741e03d57a52abd27d5e93aaf497
      else
        0x68568b42b2da15921e228670d5b386a59c346ce1a1001588787f03c3face135670978009419c0d6ce069000e08787f03c3f6ce06b6703480130000272cc7ad663d3b31e9598f3e1e1e60006cb31c7598e2e1e1e600030b31a1598cfe1e1e600024b319b598cce1e1e60000c8787983c3a60000465ab1b2d584004261e1d00f0dcb251159287e0029c0012ab24e6d927321e1b80f0d9b23d0d91e820023e0f0d8b229159147e0018062565b12b2589586c4ac16255db12ae43c300c43cd621e3b10f158877ec43bd621db8785e98809ac4047
    else
      if x < 35 then
        0x140878a89b1d5ad8ea700140878a89b1d4ad8e9f0013ab63a75b1d2e1e2a20f1528009d5b1d3ad8e976c751000915b1d1ad8e870f151078a8db1d16d8e8900122078a8c00a8ad8e860f151b6356db1ab2001900f151b6354db1aa2d8d4b6c6a48006103c546d8c336c6188003403c50ad665d6b32b80065800346d65636b2b0878a103c50ad64c56b25fb592f5ac96e0008e6b201b590040005e1e28400090b58695ac33e1e27e0006cb58575ac2ae1e27e6978ab4bc3da5e1ad2f070f127347155a389e001010f11d00008c3c458d0ad3
      else
        0x73f84878e31cfa66e7d3173e95b9f4a5cfa46e7d210f1c6396ed5cb75e001610f1b5078d65c8efae4777000880003843c6b0e2d257168fb8b475c5a2e1e3420f190b82fd5c17de002b0705edb82f64005621e32070575b82ba4004421e3200f190b82b35c158e001e4000a8b7afcdbd7e21e3040009cb7a76dbd3b21e30400060b7a40dbd2021e3040f182b7a355bd19e000846e2f5b717a40042a1e2dc6e299b714c4002c21e2dc00050878b71b5576daab900145878b01b5526daa9100121878b01b5516daa8900121878b01b1d8ad8ebf
  else
    if x < 38 then
      if x < 37 then
        0x7a11ebd08dc00594f41437a0a08009ac3c8681e4337a0a1bd050400ad41e40378985bc4c25e25f6f12f97897f3c458de22c2f115b788ac8790103c806f115b788acbc4579e22a6f1151788a5bc45243c8081e403788a5bc4525e229c1e3e700008078f95de48aef23f7791ebbc8ddde46aef22f00165078f6ddcc86ee641001753b9855dcc1e002a30f1ed3b9835dcc0e002a30f1ed000a95da016ed0090f1e6078f35d9bbaecdd700098000985d6c0aeb5ff0f1dd000955d6b3aeb5970f1dd3acd15d667e000ed0f1dd39fc4dcfe22e7f0b
      else
        0x82b5dc15ae4004e61e53c8204ec1025c004a21e5260f2938015460812d04095820478009160811b040870f29307949e07f5703fa9000e007949e07ed703f6981fb1c0fd84003201e52781f41c0fa040020102b43815a08003ac3ca301e50780da1c06d040047c001af80cc2c065fc3ca0c1e50580992c04c7c002281e4e37f9a5bfcd25fe69c1e4917cfa2be7cfdf3e7af9f370011f0791a5ee30af717f000d93d51b5ea8ce002810f22107910dea706f5381000da0006d5ea6faf53770f22107910dea6b6f5359000c80790d5e848af423f
    else
      if x < 39 then
        0x878f9c3c7c61e3d70f1e9878ef43c5761e2af0f155878a78796e83cb730eb1587587c3ac361d60e002b0001108796e00042b0e9fb874fc8796e03cb730e9dd874eb8007c03cb730e785873bf8002803cb730e77d873bbc39dd61cede000940f2d5c3610e1b082002ca85791c2bc8615e370af190f2c607960e154c70aa6185529c2a946154ad0aa4b85524c2a90e154830aa3b8551c8796103cb030a22d85113c288c83caef0982384c10c2605a0ec6b0762f000b08795583ca9f06e4383720c1b8d83ca9b06b458359fc1acf60d66e002ca
      else
        if x < 40 then
          0x8c59dc62ce400ba518b038c580800a2c3cc601e62f00145c62bf230c3b18617001588798a80052317c458be1f8798883cc4a0026d8be110009b62f78b17bbf0f3110008ce2ee87177410f3104597962cbbf165dd8b2eb87984a2c4cb1625f8b12ec5895c3cc241e6118af3ec579de2bd041e5ff8a429c52146290ac001610f2fb0797de2707713839000aa0797de2703713819000980797de270271381189c05c4e024002481e5e989422c4a0fc005941e5df89021c4810400538000ed88e62c472fc3cbbc1e5dd88da2c46cfc0047c1e5bb
        else
          0x118b3b8c59c800b4c3cc601e62f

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

def leftover : Clauses := (List.range 818).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1578 then (item (selector i)).2
  else remaining ((selector i - 1578) % 818)

def suffix : Clauses := (List.range 2396).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 818 ∧ suffix.length = 2396 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1578) % 818,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 818)),rfl⟩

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
    [[(62847,false)],
     [(62850,false),(60501,true)],
     [(62851,false)],
     [(62854,false),(60503,true)],
     [(60510,false),(62847,true),(62850,true),(62851,true),(62854,true)],
     [(60504,false),(60518,true)],
     [(62907,false)],
     [(62910,false),(60519,true)],
     [(60526,false),(60501,true),(62907,true),(62910,true)],
     [(60529,false),(60519,true)],
     [(62259,false),(62237,true)],
     [(62938,true),(62252,false),(62238,false)],
     [(62938,false),(62262,true)],
     [(62955,false)],
     [(62956,false),(60503,true)],
     [(62957,false)],
     [(62958,false),(60504,true)],
     [(60519,false),(62956,true),(62957,true),(60538,true)],
     [(60538,false),(62955,true),(62958,true),(60519,true)],
     [(63240,true),(62258,false),(62238,false)],
     [(63240,false),(62275,true)],
     [(63251,false),(60527,true)],
     [(63254,false)],
     [(60551,false),(63251,true),(63254,true)],
     [(63256,false),(60527,true)],
     [(63257,false)],
     [(63260,false),(60537,true)],
     [(63261,false)],
     [(60558,false),(63256,true),(63257,true),(63260,true),(63261,true)],
     [(60538,false),(60565,true)],
     [(63416,false)],
     [(63417,false),(60501,true)],
     [(60568,false),(63416,true),(63417,true),(60582,true)],
     [(64055,false),(60510,true)],
     [(64058,false)],
     [(60588,false),(64055,true),(64058,true),(60639,true)],
     [(60653,false),(60519,true)],
     [(65996,false)],
     [(65997,false),(62278,true)],
     [(60712,false),(65996,true),(65997,true),(60772,true)],
     [(66079,false),(60558,true)],
     [(66082,false)],
     [(60713,false),(66079,true),(66082,true),(60773,true)],
     [(66412,false),(60501,true)],
     [(66413,false)],
     [(60791,false),(66412,true),(66413,true),(60777,true)],
     [(66487,false),(60777,true)],
     [(66490,false)],
     [(60504,false),(66487,true),(66490,true),(60793,true)],
     [(66739,false)],
     [(66742,false)],
     [(60818,false),(62238,true),(66739,true),(66742,true)],
     [(67155,false),(60791,true)],
     [(67158,false)],
     [(60518,false),(67155,true),(67158,true),(60828,true)],
     [(60846,false),(60519,true)],
     [(67771,false),(60850,true)],
     [(67774,false)],
     [(60538,false),(67771,true),(67774,true),(60886,true)],
     [(60885,false),(60537,true),(67771,true),(67774,true)],
     [(68180,false),(60818,true)],
     [(68181,false)],
     [(60925,false),(68180,true),(68181,true)],
     [(68232,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1745

-- cert38 section SumBatch1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1745 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
open Maths.Counterexample
open MinorDictionary1745 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1745 (db)
open ProductTrace1745 (selector remaining)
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
  4997 ≤ q.core ∧ q.core ≤ 7392 ∧ q.index < 818 ∧
    selector (q.core - 4997) = 1578 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4997 ≤ n ∧ n ≤ 7392 ∧ selector (n - 4997) = 1578 + k ∧
    ProductTrace1745.row (n - 4997) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1745.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 818))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1745.truth base B r) ProductTrace1745.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1745.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1745.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumOrder1745
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1745

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 2 ++ (List.range' 2 2 ++ List.range' 4 1)) ++ (List.range' 5 1 ++ (List.range' 6 2 ++ List.range' 8 1))) ++ ((List.range' 9 3 ++ (List.range' 12 1 ++ List.range' 13 1)) ++ (List.range' 14 1 ++ (List.range' 15 1 ++ List.range' 16 1)))) ++ (((List.range' 17 1 ++ (List.range' 18 1 ++ List.range' 19 1)) ++ (List.range' 20 1 ++ (List.range' 21 1 ++ List.range' 22 2))) ++ ((List.range' 24 1 ++ (List.range' 25 1 ++ List.range' 26 2)) ++ (List.range' 28 1 ++ (List.range' 29 1 ++ List.range' 30 1)))))

def packet1 : List Nat :=
  ((((List.range' 31 1 ++ (List.range' 32 1 ++ List.range' 33 2)) ++ (List.range' 35 1 ++ (List.range' 36 1 ++ List.range' 37 1))) ++ ((List.range' 38 2 ++ (List.range' 40 1 ++ List.range' 41 1)) ++ (List.range' 42 1 ++ (List.range' 43 2 ++ List.range' 45 1)))) ++ (((List.range' 46 1 ++ (List.range' 47 1 ++ List.range' 48 1)) ++ (List.range' 49 1 ++ (List.range' 50 1 ++ List.range' 51 1))) ++ ((List.range' 52 1 ++ (List.range' 53 1 ++ List.range' 54 1)) ++ (List.range' 55 2 ++ (List.range' 57 1 ++ List.range' 58 1)))))

def packet2 : List Nat :=
  ((((List.range' 59 1 ++ (List.range' 60 1 ++ List.range' 61 1)) ++ (List.range' 62 4 ++ (List.range' 66 5 ++ List.range' 71 36))) ++ ((List.range' 107 5 ++ (List.range' 112 1 ++ List.range' 113 28)) ++ (List.range' 141 4 ++ (List.range' 145 2 ++ List.range' 147 1)))) ++ (((List.range' 148 24 ++ (List.range' 172 30 ++ List.range' 202 1)) ++ (List.range' 203 5 ++ (List.range' 208 3 ++ List.range' 211 8))) ++ ((List.range' 219 38 ++ (List.range' 257 6 ++ List.range' 263 2)) ++ (List.range' 265 15 ++ (List.range' 280 4 ++ List.range' 284 6)))))

def packet3 : List Nat :=
  ((((List.range' 290 9 ++ (List.range' 299 2 ++ List.range' 301 1)) ++ (List.range' 302 2 ++ (List.range' 304 1 ++ List.range' 305 9))) ++ ((List.range' 314 2 ++ (List.range' 316 3 ++ List.range' 319 2)) ++ (List.range' 321 9 ++ (List.range' 330 3 ++ List.range' 333 8)))) ++ (((List.range' 341 2 ++ (List.range' 343 13 ++ List.range' 356 6)) ++ (List.range' 362 4 ++ (List.range' 366 11 ++ List.range' 377 2))) ++ ((List.range' 379 1 ++ (List.range' 380 16 ++ List.range' 396 7)) ++ (List.range' 403 4 ++ (List.range' 407 6 ++ List.range' 413 5)))))

def packet4 : List Nat :=
  ((((List.range' 418 14 ++ (List.range' 432 8 ++ List.range' 440 7)) ++ (List.range' 447 2 ++ (List.range' 449 5 ++ List.range' 454 4))) ++ ((List.range' 458 5 ++ (List.range' 463 1 ++ List.range' 464 2)) ++ (List.range' 466 4 ++ (List.range' 470 8 ++ List.range' 478 8)))) ++ (((List.range' 486 4 ++ (List.range' 490 1 ++ List.range' 491 2)) ++ (List.range' 493 4 ++ (List.range' 497 6 ++ List.range' 503 3))) ++ ((List.range' 506 7 ++ (List.range' 513 2 ++ List.range' 515 6)) ++ (List.range' 521 1 ++ (List.range' 522 2 ++ List.range' 524 5)))))

def packet5 : List Nat :=
  ((((List.range' 529 2 ++ (List.range' 531 4 ++ List.range' 535 2)) ++ (List.range' 537 2 ++ (List.range' 539 2 ++ List.range' 541 1))) ++ ((List.range' 542 4 ++ (List.range' 546 6 ++ List.range' 552 34)) ++ (List.range' 586 9 ++ (List.range' 595 7 ++ List.range' 602 1)))) ++ (((List.range' 603 2 ++ (List.range' 605 3 ++ List.range' 608 7)) ++ (List.range' 615 1 ++ (List.range' 616 4 ++ List.range' 620 5))) ++ ((List.range' 625 4 ++ (List.range' 629 6 ++ List.range' 635 2)) ++ (List.range' 637 4 ++ (List.range' 641 3 ++ List.range' 644 2)))))

def packet6 : List Nat :=
  ((((List.range' 646 2 ++ (List.range' 648 8 ++ List.range' 656 5)) ++ (List.range' 661 2 ++ (List.range' 663 1 ++ List.range' 664 4))) ++ ((List.range' 668 1 ++ (List.range' 669 2 ++ List.range' 671 6)) ++ (List.range' 677 1 ++ (List.range' 678 1 ++ List.range' 679 1)))) ++ (((List.range' 680 2 ++ (List.range' 682 1 ++ List.range' 683 1)) ++ (List.range' 684 1 ++ (List.range' 685 1 ++ List.range' 686 2))) ++ ((List.range' 688 1 ++ (List.range' 689 1 ++ List.range' 690 1)) ++ (List.range' 691 2 ++ (List.range' 693 1 ++ List.range' 694 1)))))

def packet7 : List Nat :=
  ((((List.range' 695 5 ++ (List.range' 700 4 ++ List.range' 704 1)) ++ (List.range' 705 1 ++ (List.range' 706 1 ++ List.range' 707 1))) ++ ((List.range' 708 2 ++ (List.range' 710 4 ++ List.range' 714 10)) ++ (List.range' 724 3 ++ (List.range' 727 3 ++ List.range' 730 4)))) ++ (((List.range' 734 4 ++ (List.range' 738 1 ++ List.range' 739 2)) ++ (List.range' 741 1 ++ (List.range' 742 2 ++ List.range' 744 3))) ++ ((List.range' 747 2 ++ (List.range' 749 3 ++ List.range' 752 1)) ++ (List.range' 753 1 ++ (List.range' 754 5 ++ List.range' 759 3)))))

def packet8 : List Nat :=
  ((((List.range' 762 4 ++ (List.range' 766 1 ++ List.range' 767 1)) ++ (List.range' 768 1 ++ (List.range' 769 1 ++ List.range' 770 2))) ++ ((List.range' 772 1 ++ (List.range' 773 6 ++ List.range' 779 1)) ++ (List.range' 780 1 ++ (List.range' 781 1 ++ List.range' 782 1)))) ++ (((List.range' 783 1 ++ (List.range' 784 1 ++ List.range' 785 2)) ++ (List.range' 787 1 ++ (List.range' 788 1 ++ List.range' 789 6))) ++ ((List.range' 795 2 ++ (List.range' 797 1 ++ List.range' 798 2)) ++ (List.range' 800 1 ++ (List.range' 801 4 ++ List.range' 805 1)))))

def packet9 : List Nat :=
  ((List.range' 806 1 ++ (List.range' 807 2 ++ List.range' 809 1)) ++ (List.range' 810 3 ++ (List.range' 813 1 ++ List.range' 814 4)))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ (packet3 ++ packet4))) ++ ((packet5 ++ packet6) ++ (packet7 ++ (packet8 ++ packet9))))

theorem partition : ordered = List.range 818 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumColumns1745
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1745

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62276,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62277,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨62237,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,5,4]⟩,⟨62234,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62349,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62239,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62350,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨62252,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62236,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62351,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62495,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨62278,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumPilot1745
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1745

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 2,[⟨0,5001,6,true,true,60510⟩]⟩,
   ⟨.column 5,[⟨1,5002,5,false,false,60504⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 2) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 3,[⟨2,5005,6,true,true,60526⟩]⟩,
   ⟨.column 5,[⟨3,5006,6,false,false,60529⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 2 2) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 3,[⟨4,5007,6,false,false,62259⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 4 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62252,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60538,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60537,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 2,[⟨5,5009,4,false,true,62938⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 5 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def groups61 : List Group :=
  [⟨.face 17,[⟨172,5429,3,false,true,490⟩,⟨173,5430,3,true,true,106⟩,⟨174,5431,6,false,false,60538⟩]⟩,
   ⟨.face 18,[⟨175,5434,3,true,true,112⟩]⟩,
   ⟨.face 20,[⟨176,5437,6,false,false,60538⟩]⟩,
   ⟨.face 26,[⟨177,5442,3,true,true,112⟩,⟨178,5443,6,false,false,60538⟩]⟩,
   ⟨.face 27,[⟨179,5448,3,true,true,118⟩,⟨180,5449,6,false,false,60538⟩]⟩,
   ⟨.face 32,[⟨181,5452,6,false,false,60538⟩]⟩,
   ⟨.face 48,[⟨182,5453,3,true,true,292⟩,⟨183,5454,6,false,false,60538⟩]⟩,
   ⟨.face 49,[⟨184,5455,3,false,true,682⟩,⟨185,5456,3,true,true,298⟩,⟨186,5457,6,false,false,60538⟩,⟨187,5458,6,true,true,60537⟩]⟩,
   ⟨.face 50,[⟨188,5461,3,true,true,304⟩]⟩,
   ⟨.face 51,[⟨189,5466,3,true,true,310⟩,⟨190,5467,6,false,false,60538⟩]⟩,
   ⟨.face 52,[⟨191,5472,3,true,true,316⟩,⟨192,5473,6,false,false,60538⟩]⟩,
   ⟨.face 53,[⟨193,5477,2,true,false,106864⟩,⟨194,5478,3,true,true,322⟩]⟩,
   ⟨.face 58,[⟨195,5483,3,true,true,304⟩,⟨196,5484,6,false,false,60538⟩]⟩,
   ⟨.face 59,[⟨197,5487,6,false,false,60538⟩]⟩,
   ⟨.face 60,[⟨198,5492,3,true,true,316⟩,⟨199,5493,6,false,false,60538⟩]⟩,
   ⟨.face 61,[⟨200,5496,3,true,true,322⟩]⟩,
   ⟨.face 63,[⟨201,5501,3,true,true,334⟩]⟩]

theorem match61 : passed cols frame3 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 172 30) :=
  (batch columns_checked frame3_checked match61).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62234,![0,1,2,3,4,5]⟩,⟨62235,![0,1,2,3,4,5]⟩,⟨62236,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 1,[⟨66,5185,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨67,5186,5,false,false,18⟩]⟩,
   ⟨.face 6,[⟨68,5189,5,false,false,42⟩]⟩,
   ⟨.face 10,[⟨69,5192,5,false,false,66⟩]⟩,
   ⟨.face 38,[⟨70,5195,5,false,false,42⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 66 5) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover2, ``cover3, ``cover61, ``cover52] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumStress1745
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1745

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame64 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62277,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,4,5]⟩,⟨60568,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62276,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 8,[⟨219,5542,2,false,true,435⟩,⟨220,5543,2,true,true,51⟩,⟨221,5544,6,false,false,60568⟩]⟩,
   ⟨.face 14,[⟨222,5547,2,true,true,63⟩,⟨223,5548,6,true,true,60567⟩]⟩,
   ⟨.face 16,[⟨224,5549,2,false,true,483⟩,⟨225,5550,2,true,true,99⟩,⟨226,5551,6,false,false,60568⟩]⟩,
   ⟨.face 18,[⟨227,5554,6,false,false,60568⟩]⟩,
   ⟨.face 22,[⟨228,5557,2,true,true,111⟩]⟩,
   ⟨.face 24,[⟨229,5558,2,false,true,531⟩,⟨230,5559,2,true,true,147⟩,⟨231,5560,6,false,false,60568⟩,⟨232,5561,6,true,true,60567⟩]⟩,
   ⟨.face 26,[⟨233,5566,1,false,true,114954⟩,⟨234,5567,6,false,false,60568⟩]⟩,
   ⟨.face 30,[⟨235,5573,1,false,true,114970⟩,⟨236,5574,2,true,true,159⟩,⟨237,5575,6,false,false,60568⟩,⟨238,5576,6,true,true,60567⟩]⟩,
   ⟨.face 32,[⟨239,5579,2,false,true,579⟩,⟨240,5580,6,false,false,60568⟩]⟩,
   ⟨.face 36,[⟨241,5583,2,true,true,195⟩]⟩,
   ⟨.face 38,[⟨242,5588,2,true,true,207⟩,⟨243,5589,6,true,true,60567⟩]⟩,
   ⟨.face 46,[⟨244,5594,2,true,true,255⟩,⟨245,5595,6,true,true,60567⟩]⟩,
   ⟨.face 52,[⟨246,5600,2,true,true,291⟩,⟨247,5601,6,false,false,60568⟩,⟨248,5602,6,true,true,60567⟩]⟩,
   ⟨.face 54,[⟨249,5607,2,true,true,303⟩,⟨250,5608,6,true,true,60567⟩]⟩,
   ⟨.face 56,[⟨251,5612,2,false,true,723⟩,⟨252,5613,6,false,false,60568⟩]⟩,
   ⟨.face 60,[⟨253,5618,2,true,true,339⟩,⟨254,5619,6,false,false,60568⟩]⟩,
   ⟨.face 61,[⟨255,5628,2,true,true,345⟩,⟨256,5629,6,false,false,60568⟩]⟩]

theorem match66 : passed cols frame64 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 219 38) :=
  (batch columns_checked frame64_checked match66).transport (by decide +kernel)

def frame213 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62625,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62103,![1,2,3,4,5,0]⟩,⟨62177,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62698,![1,2,3,4,5,0]⟩,⟨62104,![1,2,3,4,5,0]⟩,⟨62178,![1,2,3,4,5,0]⟩,⟨62741,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame213_checked : validFrame frame213 = true := by decide +kernel

def groups221 : List Group :=
  [⟨.face 54,[⟨814,7385,3,false,true,574846⟩]⟩,
   ⟨.face 55,[⟨815,7388,6,false,false,62232⟩]⟩,
   ⟨.face 60,[⟨816,7391,0,false,true,745⟩,⟨817,7392,6,false,false,62232⟩]⟩]

theorem match221 : passed cols frame213 groups221 = true := by decide +kernel

theorem cover221 : Covers (List.range' 814 4) :=
  (batch columns_checked frame213_checked match221).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover66, ``cover221] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumPacked1745_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1745

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60520,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨60533,![0,1,2,3,5,4]⟩,⟨60535,![0,1,2,3,5,4]⟩,⟨60537,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60519,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨60534,![0,1,2,3,5,4]⟩,⟨60536,![0,1,2,3,5,4]⟩,⟨60538,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 4,[⟨6,5014,4,false,false,60519⟩,⟨7,5015,6,true,true,60538⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 6 2) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62258,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 2,[⟨8,5017,4,true,false,63240⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 8 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def groups65 : List Group :=
  [⟨.face 0,[⟨211,5526,6,true,true,60565⟩]⟩,
   ⟨.face 1,[⟨212,5529,6,true,true,60565⟩]⟩,
   ⟨.face 17,[⟨213,5530,3,false,false,106⟩,⟨214,5531,6,true,true,60565⟩]⟩,
   ⟨.face 33,[⟨215,5534,6,true,true,60565⟩]⟩,
   ⟨.face 49,[⟨216,5535,3,false,false,298⟩,⟨217,5536,6,true,true,60565⟩]⟩,
   ⟨.face 63,[⟨218,5541,3,false,false,334⟩]⟩]

theorem match65 : passed cols frame5 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 211 8) :=
  (batch columns_checked frame5_checked match65).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,2,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,4,5,3]⟩,⟨60528,![0,1,2,4,5,3]⟩,⟨60538,![0,1,2,4,5,3]⟩,⟨60546,![0,1,2,4,5,3]⟩,⟨60552,![0,1,2,4,5,3]⟩,⟨60558,![0,1,2,4,5,3]⟩,⟨60562,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60565,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,4,5,3]⟩,⟨60527,![0,1,2,4,5,3]⟩,⟨60537,![0,1,2,4,5,3]⟩,⟨60545,![0,1,2,4,5,3]⟩,⟨60551,![0,1,2,4,5,3]⟩,⟨60557,![0,1,2,4,5,3]⟩,⟨60561,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60566,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 1,[⟨9,5020,6,true,true,60551⟩]⟩,
   ⟨.column 2,[⟨10,5025,6,false,false,60558⟩]⟩,
   ⟨.column 5,[⟨11,5026,5,true,true,60538⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 9 3) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,2,3,5,4]⟩,⟨60571,![0,1,2,3,5,4]⟩,⟨60573,![0,1,2,3,5,4]⟩,⟨60575,![0,1,2,3,5,4]⟩,⟨60577,![0,1,2,3,5,4]⟩,⟨60579,![0,1,2,3,5,4]⟩,⟨60581,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,2,3,5,4]⟩,⟨60572,![0,1,2,3,5,4]⟩,⟨60574,![0,1,2,3,5,4]⟩,⟨60576,![0,1,2,3,5,4]⟩,⟨60578,![0,1,2,3,5,4]⟩,⟨60580,![0,1,2,3,5,4]⟩,⟨60582,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 5,[⟨12,5029,5,false,false,60568⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 12 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,3,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60509,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨60588,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨60620,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60635,![0,1,2,3,5,4]⟩,⟨60637,![0,1,2,3,5,4]⟩,⟨60639,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨60587,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨60619,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60636,![0,1,2,3,5,4]⟩,⟨60638,![0,1,2,3,5,4]⟩,⟨60640,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 5,[⟨13,5032,5,true,true,60588⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 13 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,3,4,5,2]⟩,⟨60567,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60649,![0,1,2,3,5,4]⟩,⟨60651,![0,1,2,3,5,4]⟩,⟨60653,![0,1,2,3,5,4]⟩,⟨60655,![0,1,2,3,5,4]⟩,⟨60657,![0,1,2,3,5,4]⟩,⟨60659,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,3,4,5,2]⟩,⟨60568,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60650,![0,1,2,3,5,4]⟩,⟨60652,![0,1,2,3,5,4]⟩,⟨60654,![0,1,2,3,5,4]⟩,⟨60656,![0,1,2,3,5,4]⟩,⟨60658,![0,1,2,3,5,4]⟩,⟨60660,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 2,[⟨14,5033,6,false,false,60653⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 14 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,8,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60555,![0,1,3,4,5,2]⟩,⟨60635,![0,1,3,4,5,2]⟩,⟨60683,![0,1,3,4,5,2]⟩,⟨60711,![0,1,3,4,5,2]⟩,⟨60739,![0,1,3,4,5,2]⟩,⟨60755,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60769,![0,1,2,3,5,4]⟩,⟨60771,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60556,![0,1,3,4,5,2]⟩,⟨60636,![0,1,3,4,5,2]⟩,⟨60684,![0,1,3,4,5,2]⟩,⟨60712,![0,1,3,4,5,2]⟩,⟨60740,![0,1,3,4,5,2]⟩,⟨60756,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,5,4]⟩,⟨60772,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 5,[⟨15,5036,5,false,false,60712⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 15 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60557,![0,1,3,4,5,2]⟩,⟨60637,![0,1,3,4,5,2]⟩,⟨60685,![0,1,3,4,5,2]⟩,⟨60713,![0,1,3,4,5,2]⟩,⟨60743,![0,1,3,4,5,2]⟩,⟨60757,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60770,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60773,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60558,![0,1,3,4,5,2]⟩,⟨60638,![0,1,3,4,5,2]⟩,⟨60686,![0,1,3,4,5,2]⟩,⟨60714,![0,1,3,4,5,2]⟩,⟨60744,![0,1,3,4,5,2]⟩,⟨60758,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60769,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60774,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 5,[⟨16,5039,5,true,true,60713⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 16 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,3,5,4]⟩,⟨60779,![0,1,2,3,5,4]⟩,⟨60781,![0,1,2,3,5,4]⟩,⟨60783,![0,1,2,3,5,4]⟩,⟨60787,![0,1,2,3,5,4]⟩,⟨60789,![0,1,2,3,5,4]⟩,⟨60791,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60778,![0,1,2,3,5,4]⟩,⟨60780,![0,1,2,3,5,4]⟩,⟨60782,![0,1,2,3,5,4]⟩,⟨60784,![0,1,2,3,5,4]⟩,⟨60788,![0,1,2,3,5,4]⟩,⟨60790,![0,1,2,3,5,4]⟩,⟨60792,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 5,[⟨17,5042,6,false,false,60791⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 17 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60778,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60793,![0,1,2,3,5,4]⟩,⟨60795,![0,1,2,3,5,4]⟩,⟨60799,![0,1,2,3,5,4]⟩,⟨60801,![0,1,2,3,5,4]⟩,⟨60803,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60794,![0,1,2,3,5,4]⟩,⟨60796,![0,1,2,3,5,4]⟩,⟨60800,![0,1,2,3,5,4]⟩,⟨60802,![0,1,2,3,5,4]⟩,⟨60804,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 1,[⟨18,5045,1,true,true,60504⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 18 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60817,![0,1,2,3,5,4]⟩,⟨62383,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60828,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62247,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60827,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 2,[⟨19,5048,6,true,true,60818⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 19 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def groups88 : List Group :=
  [⟨.face 1,[⟨366,6016,4,true,true,11⟩]⟩,
   ⟨.face 18,[⟨367,6019,4,false,true,401⟩,⟨368,6020,6,false,false,60828⟩]⟩,
   ⟨.face 33,[⟨369,6025,4,true,true,203⟩]⟩,
   ⟨.face 35,[⟨370,6028,4,true,true,215⟩,⟨371,6029,6,true,true,60827⟩]⟩,
   ⟨.face 38,[⟨372,6031,2,false,false,183239⟩]⟩,
   ⟨.face 42,[⟨373,6034,6,false,false,60828⟩]⟩,
   ⟨.face 48,[⟨374,6037,6,false,false,60828⟩]⟩,
   ⟨.face 58,[⟨375,6040,4,true,true,257⟩,⟨376,6041,6,true,true,60827⟩]⟩]

theorem match88 : passed cols frame14 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 366 11) :=
  (batch columns_checked frame14_checked match88).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60518,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60792,![0,1,2,4,5,3]⟩,⟨60804,![0,1,2,4,5,3]⟩,⟨60816,![0,1,2,4,5,3]⟩,⟨60828,![0,1,2,4,5,3]⟩,⟨60836,![0,1,2,4,5,3]⟩,⟨60842,![0,1,2,4,5,3]⟩,⟨60844,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60791,![0,1,2,4,5,3]⟩,⟨60803,![0,1,2,4,5,3]⟩,⟨60815,![0,1,2,4,5,3]⟩,⟨60827,![0,1,2,4,5,3]⟩,⟨60835,![0,1,2,4,5,3]⟩,⟨60841,![0,1,2,4,5,3]⟩,⟨60843,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 1,[⟨20,5051,1,true,true,60518⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 20 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60520,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60777,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60845,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60847,![0,1,2,3,5,4]⟩,⟨60849,![0,1,2,3,5,4]⟩,⟨60851,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60519,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60778,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60846,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60848,![0,1,2,3,5,4]⟩,⟨60850,![0,1,2,3,5,4]⟩,⟨60852,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 1,[⟨21,5052,6,true,true,60846⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 21 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,2,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60538,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60801,![0,1,3,4,5,2]⟩,⟨60849,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60886,![0,1,2,4,5,3]⟩,⟨60892,![0,1,2,4,5,3]⟩,⟨60896,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60899,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60537,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60802,![0,1,3,4,5,2]⟩,⟨60850,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60885,![0,1,2,4,5,3]⟩,⟨60891,![0,1,2,4,5,3]⟩,⟨60895,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60900,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 1,[⟨22,5055,1,true,true,60538⟩,⟨23,5056,6,true,true,60885⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 22 2) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,2,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60817,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60921,![0,1,2,3,5,4]⟩,⟨60925,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60922,![0,1,2,3,5,4]⟩,⟨60926,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 4,[⟨24,5059,6,false,false,60925⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 24 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60821,![0,1,3,4,5,2]⟩,⟨62397,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60932,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62270,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60822,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62420,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 2,[⟨25,5062,5,false,true,62234⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def groups98 : List Group :=
  [⟨.face 27,[⟨440,6221,6,false,false,60932⟩]⟩,
   ⟨.face 30,[⟨441,6227,2,false,false,211799⟩,⟨442,6228,5,true,true,186⟩,⟨443,6229,6,false,false,60932⟩]⟩,
   ⟨.face 42,[⟨444,6232,5,true,true,66⟩]⟩,
   ⟨.face 56,[⟨445,6235,6,false,false,60932⟩]⟩,
   ⟨.face 62,[⟨446,6238,6,false,false,60932⟩]⟩]

theorem match98 : passed cols frame19 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 440 7) :=
  (batch columns_checked frame19_checked match98).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,2,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60552,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60825,![0,1,3,4,5,2]⟩,⟨60865,![0,1,3,4,5,2]⟩,⟨60885,![0,1,3,4,5,2]⟩,⟨60905,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60928,![0,1,2,4,5,3]⟩,⟨60932,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60935,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60551,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60826,![0,1,3,4,5,2]⟩,⟨60866,![0,1,3,4,5,2]⟩,⟨60886,![0,1,3,4,5,2]⟩,⟨60906,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60927,![0,1,2,4,5,3]⟩,⟨60931,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60936,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 5,[⟨26,5065,5,false,false,60886⟩,⟨27,5066,6,false,false,60935⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60568,![0,2,3,4,5,1]⟩,⟨60778,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60945,![0,1,2,3,5,4]⟩,⟨60947,![0,1,2,3,5,4]⟩,⟨60949,![0,1,2,3,5,4]⟩,⟨60951,![0,1,2,3,5,4]⟩,⟨60953,![0,1,2,3,5,4]⟩,⟨60955,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60567,![0,2,3,4,5,1]⟩,⟨60777,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60946,![0,1,2,3,5,4]⟩,⟨60948,![0,1,2,3,5,4]⟩,⟨60950,![0,1,2,3,5,4]⟩,⟨60952,![0,1,2,3,5,4]⟩,⟨60954,![0,1,2,3,5,4]⟩,⟨60956,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 1,[⟨28,5069,1,true,true,60568⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 28 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,3,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60582,![0,2,3,4,5,1]⟩,⟨60792,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60956,![0,1,2,4,5,3]⟩,⟨60974,![0,1,2,4,5,3]⟩,⟨60988,![0,1,2,4,5,3]⟩,⟨60996,![0,1,2,4,5,3]⟩,⟨61002,![0,1,2,4,5,3]⟩,⟨61004,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60581,![0,2,3,4,5,1]⟩,⟨60791,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60955,![0,1,2,4,5,3]⟩,⟨60973,![0,1,2,4,5,3]⟩,⟨60987,![0,1,2,4,5,3]⟩,⟨60995,![0,1,2,4,5,3]⟩,⟨61001,![0,1,2,4,5,3]⟩,⟨61003,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 1,[⟨29,5072,1,true,true,60582⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 29 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,3,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60592,![0,2,3,4,5,1]⟩,⟨60802,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60953,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61014,![0,1,2,4,5,3]⟩,⟨61024,![0,1,2,4,5,3]⟩,⟨61036,![0,1,2,4,5,3]⟩,⟨61042,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61045,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60591,![0,2,3,4,5,1]⟩,⟨60801,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60954,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61013,![0,1,2,4,5,3]⟩,⟨61023,![0,1,2,4,5,3]⟩,⟨61035,![0,1,2,4,5,3]⟩,⟨61041,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61046,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 1,[⟨30,5077,1,false,false,60591⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 30 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60604,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61048,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61065,![0,1,2,3,5,4]⟩,⟨61069,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60603,![0,2,3,4,5,1]⟩,⟨62378,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62439,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61047,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61066,![0,1,2,3,5,4]⟩,⟨61070,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 4,[⟨31,5082,6,false,false,61069⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 31 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60818,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61047,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62459,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61090,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨60817,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,1,3,4,5,2]⟩,⟨61048,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61089,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨32,5087,6,true,true,61048⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 32 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def groups112 : List Group :=
  [⟨.face 6,[⟨497,6406,6,false,false,61090⟩]⟩,
   ⟨.face 36,[⟨498,6409,6,false,false,61090⟩]⟩,
   ⟨.face 39,[⟨499,6411,0,true,false,255184⟩]⟩,
   ⟨.face 46,[⟨500,6414,6,false,false,61090⟩]⟩,
   ⟨.face 55,[⟨501,6416,0,true,false,255312⟩]⟩,
   ⟨.face 63,[⟨502,6421,4,true,true,287⟩]⟩]

theorem match112 : passed cols frame25 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 497 6) :=
  (batch columns_checked frame25_checked match112).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![0,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60742,![0,2,3,4,5,1]⟩,⟨62418,![0,2,3,4,5,1]⟩,⟨61070,![0,2,3,4,5,1]⟩,⟨62478,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61231,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61252,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60741,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61069,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62489,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61232,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61245,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61251,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 1,[⟨33,5092,6,true,true,61232⟩]⟩,
   ⟨.column 4,[⟨34,5098,1,true,false,75384⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 33 2) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60922,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61228,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61258,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62347,![0,2,3,4,5,1]⟩,⟨60921,![0,2,3,4,5,1]⟩,⟨62459,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62491,![0,2,3,4,5,1]⟩,⟨61227,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61257,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨35,5103,6,true,true,61227⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 35 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def groups125 : List Group :=
  [⟨.face 14,[⟨541,6534,6,false,false,61258⟩]⟩]

theorem match125 : passed cols frame27 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 541 1) :=
  (batch columns_checked frame27_checked match125).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62348,![0,2,3,4,5,1]⟩,⟨60926,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,2,3,4,5,1]⟩,⟨61232,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61260,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60925,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62479,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61231,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61259,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨36,5108,6,false,false,61232⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 36 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def groups126 : List Group :=
  [⟨.face 22,[⟨542,6539,3,false,false,136⟩,⟨543,6540,6,true,true,61259⟩]⟩,
   ⟨.face 52,[⟨544,6545,3,false,false,316⟩,⟨545,6546,6,true,true,61259⟩]⟩]

theorem match126 : passed cols frame28 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 542 4) :=
  (batch columns_checked frame28_checked match126).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61280,![0,1,2,3,4,5]⟩]
        else ![⟨62237,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![0,1,2,3,4,5]⟩,⟨61279,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 5,[⟨37,5110,0,false,false,76575⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 37 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,2,3,5,12],
   fun i b => (if b then ![⟨60503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61266,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61277,![0,1,2,3,5,4]⟩,⟨61279,![0,1,2,3,5,4]⟩,⟨61281,![0,1,2,3,5,4]⟩,⟨61283,![0,1,2,3,5,4]⟩,⟨61285,![0,1,2,3,5,4]⟩,⟨61287,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61265,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61278,![0,1,2,3,5,4]⟩,⟨61280,![0,1,2,3,5,4]⟩,⟨61282,![0,1,2,3,5,4]⟩,⟨61284,![0,1,2,3,5,4]⟩,⟨61286,![0,1,2,3,5,4]⟩,⟨61288,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 4,[⟨38,5111,4,true,true,61266⟩]⟩,
   ⟨.column 5,[⟨39,5113,0,false,false,76611⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 38 2) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,2,4,5,12],
   fun i b => (if b then ![⟨60519,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61265,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61323,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61325,![0,1,2,3,5,4]⟩,⟨61327,![0,1,2,3,5,4]⟩,⟨61329,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60520,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61266,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61324,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61326,![0,1,2,3,5,4]⟩,⟨61328,![0,1,2,3,5,4]⟩,⟨61330,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 3,[⟨40,5114,3,false,false,61266⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 40 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61338,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62528,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61337,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 4,[⟨41,5115,3,false,true,62252⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 41 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,3,4,5,12],
   fun i b => (if b then ![⟨60567,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61266,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61417,![0,1,2,3,5,4]⟩,⟨61419,![0,1,2,3,5,4]⟩,⟨61421,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61423,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60568,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61265,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61418,![0,1,2,3,5,4]⟩,⟨61420,![0,1,2,3,5,4]⟩,⟨61422,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61424,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 2,[⟨42,5116,2,true,true,61266⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 42 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![1,3,5,6,12],
   fun i b => (if b then ![⟨60583,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61278,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61417,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61453,![0,1,2,3,5,4]⟩,⟨61455,![0,1,2,3,5,4]⟩,⟨61457,![0,1,2,3,5,4]⟩,⟨61459,![0,1,2,3,5,4]⟩,⟨61461,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60584,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61277,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61418,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61454,![0,1,2,3,5,4]⟩,⟨61456,![0,1,2,3,5,4]⟩,⟨61458,![0,1,2,3,5,4]⟩,⟨61460,![0,1,2,3,5,4]⟩,⟨61462,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 4,[⟨43,5117,4,false,false,61418⟩,⟨44,5118,6,false,false,61459⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 43 2) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![1,3,5,10,12],
   fun i b => (if b then ![⟨60591,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61286,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61460,![0,1,2,4,5,3]⟩,⟨61468,![0,1,2,4,5,3]⟩,⟨61474,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61479,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60592,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61285,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61459,![0,1,2,4,5,3]⟩,⟨61467,![0,1,2,4,5,3]⟩,⟨61473,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61480,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 2,[⟨45,5119,2,false,false,61285⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 45 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,5,6,10,12],
   fun i b => (if b then ![⟨60701,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61358,![0,2,3,4,5,1]⟩,⟨61460,![0,2,3,4,5,1]⟩,⟨61542,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61606,![0,1,2,4,5,3]⟩,⟨61612,![0,1,2,4,5,3]⟩,⟨61616,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61619,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60702,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61357,![0,2,3,4,5,1]⟩,⟨61459,![0,2,3,4,5,1]⟩,⟨61541,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,1,2,4,5,3]⟩,⟨61611,![0,1,2,4,5,3]⟩,⟨61615,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61620,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 2,[⟨46,5122,6,true,true,61611⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 46 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![2,3,4,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61680,![0,1,2,3,4,5]⟩]
        else ![⟨62350,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62627,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62631,![0,1,2,3,4,5]⟩,⟨61679,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 5,[⟨47,5124,0,false,false,83395⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 47 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61751,![0,1,2,3,5,4]⟩,⟨62660,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61762,![0,1,2,3,4,5]⟩]
        else ![⟨62375,![1,2,3,4,5,0]⟩,⟨62512,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62647,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61752,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61761,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 2,[⟨48,5127,6,true,true,61752⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 48 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def groups175 : List Group :=
  [⟨.face 19,[⟨710,7024,6,false,false,61762⟩]⟩,
   ⟨.face 27,[⟨711,7029,4,true,true,71⟩]⟩,
   ⟨.face 34,[⟨712,7032,6,false,false,61762⟩]⟩,
   ⟨.face 49,[⟨713,7035,4,true,true,203⟩]⟩]

theorem match175 : passed cols frame38 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 710 4) :=
  (batch columns_checked frame38_checked match175).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover65, ``cover6, ``cover7, ``cover8, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover88, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover98, ``cover20, ``cover21, ``cover22, ``cover23, ``cover24, ``cover25, ``cover112, ``cover26, ``cover27, ``cover125, ``cover28, ``cover126, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37, ``cover38, ``cover175] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame39 : Frame :=
  ⟨![2,3,6,11,12],
   fun i b => (if b then ![⟨60815,![1,2,3,4,5,0]⟩,⟨61299,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61693,![0,1,3,4,5,2]⟩,⟨61727,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61762,![0,1,2,4,5,3]⟩,⟨61770,![0,1,2,4,5,3]⟩,⟨61776,![0,1,2,4,5,3]⟩,⟨61778,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60816,![1,2,3,4,5,0]⟩,⟨61300,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61694,![0,1,3,4,5,2]⟩,⟨61728,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61761,![0,1,2,4,5,3]⟩,⟨61769,![0,1,2,4,5,3]⟩,⟨61775,![0,1,2,4,5,3]⟩,⟨61777,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 1,[⟨49,5130,1,true,true,61299⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 49 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![2,4,5,9,12],
   fun i b => (if b then ![⟨60847,![1,2,3,4,5,0]⟩,⟨61325,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61678,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61806,![0,1,2,4,5,3]⟩,⟨61812,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61817,![0,1,2,3,5,4]⟩,⟨61819,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60848,![1,2,3,4,5,0]⟩,⟨61326,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61677,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61805,![0,1,2,4,5,3]⟩,⟨61811,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61818,![0,1,2,3,5,4]⟩,⟨61820,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 1,[⟨50,5131,1,false,false,61326⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 50 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![2,4,10,11,12],
   fun i b => (if b then ![⟨60879,![1,2,3,4,5,0]⟩,⟨61349,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61716,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61821,![0,1,3,4,5,2]⟩,⟨61841,![0,1,3,4,5,2]⟩,⟨61853,![0,1,3,4,5,2]⟩,⟨61859,![0,1,3,4,5,2]⟩,⟨61861,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60880,![1,2,3,4,5,0]⟩,⟨61350,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61715,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61822,![0,1,3,4,5,2]⟩,⟨61842,![0,1,3,4,5,2]⟩,⟨61854,![0,1,3,4,5,2]⟩,⟨61860,![0,1,3,4,5,2]⟩,⟨61862,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 4,[⟨51,5137,1,true,false,86340⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 51 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![2,6,10,11,12],
   fun i b => (if b then ![⟨60919,![1,2,3,4,5,0]⟩,⟨61395,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61778,![0,2,3,4,5,1]⟩,⟨61842,![0,2,3,4,5,1]⟩,⟨61882,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61917,![0,1,3,4,5,2]⟩,⟨61923,![0,1,3,4,5,2]⟩,⟨61925,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60920,![1,2,3,4,5,0]⟩,⟨61396,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61777,![0,2,3,4,5,1]⟩,⟨61841,![0,2,3,4,5,1]⟩,⟨61881,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61918,![0,1,3,4,5,2]⟩,⟨61924,![0,1,3,4,5,2]⟩,⟨61926,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 1,[⟨52,5140,1,true,true,61395⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 52 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,9,10,11,12],
   fun i b => (if b then ![⟨60943,![1,2,3,4,5,0]⟩,⟨61415,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61802,![0,2,3,4,5,1]⟩,⟨61862,![0,2,3,4,5,1]⟩,⟨61902,![0,2,3,4,5,1]⟩,⟨61926,![0,2,3,4,5,1]⟩,⟨61934,![0,2,3,4,5,1]⟩,⟨61936,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60944,![1,2,3,4,5,0]⟩,⟨61416,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61801,![0,2,3,4,5,1]⟩,⟨61861,![0,2,3,4,5,1]⟩,⟨61901,![0,2,3,4,5,1]⟩,⟨61925,![0,2,3,4,5,1]⟩,⟨61933,![0,2,3,4,5,1]⟩,⟨61935,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 1,[⟨53,5143,6,true,true,61933⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 53 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![3,4,5,8,12],
   fun i b => (if b then ![⟨60949,![1,2,3,4,5,0]⟩,⟨61421,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61940,![0,1,2,4,5,3]⟩,⟨61948,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61955,![0,1,2,3,5,4]⟩,⟨61957,![0,1,2,3,5,4]⟩,⟨61959,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60950,![1,2,3,4,5,0]⟩,⟨61422,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61939,![0,1,2,4,5,3]⟩,⟨61947,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61956,![0,1,2,3,5,4]⟩,⟨61958,![0,1,2,3,5,4]⟩,⟨61960,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 1,[⟨54,5144,1,true,true,61421⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 54 1) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![3,5,7,11,12],
   fun i b => (if b then ![⟨61025,![1,2,3,4,5,0]⟩,⟨61469,![1,2,3,4,5,0]⟩,⟨61735,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61954,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62031,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62058,![0,1,2,4,5,3]⟩,⟨62064,![0,1,2,4,5,3]⟩,⟨62066,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61026,![1,2,3,4,5,0]⟩,⟨61470,![1,2,3,4,5,0]⟩,⟨61736,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61953,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62032,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62057,![0,1,2,4,5,3]⟩,⟨62063,![0,1,2,4,5,3]⟩,⟨62065,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 1,[⟨55,5150,1,false,false,61470⟩,⟨56,5151,4,false,false,90911⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 55 2) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![4,5,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62723,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62116,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 4,[⟨57,5152,3,true,false,62252⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 57 1) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62735,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62161,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.column 4,[⟨58,5153,3,false,true,62252⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 58 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![4,8,9,11,12],
   fun i b => (if b then ![⟨61179,![1,2,3,4,5,0]⟩,⟨61595,![1,2,3,4,5,0]⟩,⟨61857,![1,2,3,4,5,0]⟩,⟨62017,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62150,![0,2,3,4,5,1]⟩,⟨62172,![0,2,3,4,5,1]⟩,⟨62182,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61180,![1,2,3,4,5,0]⟩,⟨61596,![1,2,3,4,5,0]⟩,⟨61858,![1,2,3,4,5,0]⟩,⟨62018,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62149,![0,2,3,4,5,1]⟩,⟨62171,![0,2,3,4,5,1]⟩,⟨62181,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.column 0,[⟨59,5158,0,true,true,61179⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 59 1) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![5,6,7,10,12],
   fun i b => (if b then ![⟨61189,![1,2,3,4,5,0]⟩,⟨61605,![1,2,3,4,5,0]⟩,⟨61867,![1,2,3,4,5,0]⟩,⟨62029,![1,2,3,4,5,0]⟩,⟨62119,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,4,5,3]⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62199,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨61190,![1,2,3,4,5,0]⟩,⟨61606,![1,2,3,4,5,0]⟩,⟨61868,![1,2,3,4,5,0]⟩,⟨62030,![1,2,3,4,5,0]⟩,⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62191,![0,1,2,4,5,3]⟩,⟨62195,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62200,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.column 4,[⟨60,5163,4,true,true,62119⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 60 1) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![5,7,9,11,12],
   fun i b => (if b then ![⟨61213,![1,2,3,4,5,0]⟩,⟨61629,![1,2,3,4,5,0]⟩,⟨61891,![1,2,3,4,5,0]⟩,⟨62063,![1,2,3,4,5,0]⟩,⟨62143,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62198,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62213,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62218,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61214,![1,2,3,4,5,0]⟩,⟨61630,![1,2,3,4,5,0]⟩,⟨61892,![1,2,3,4,5,0]⟩,⟨62064,![1,2,3,4,5,0]⟩,⟨62144,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62214,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62217,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.column 1,[⟨61,5167,4,false,false,96455⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 61 1) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![5,7,10,11,12],
   fun i b => (if b then ![⟨61215,![1,2,3,4,5,0]⟩,⟨61631,![1,2,3,4,5,0]⟩,⟨61893,![1,2,3,4,5,0]⟩,⟨62065,![1,2,3,4,5,0]⟩,⟨62145,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62200,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62215,![0,1,3,4,5,2]⟩,⟨62217,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61216,![1,2,3,4,5,0]⟩,⟨61632,![1,2,3,4,5,0]⟩,⟨61894,![1,2,3,4,5,0]⟩,⟨62066,![1,2,3,4,5,0]⟩,⟨62146,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62199,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨62218,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.column 1,[⟨62,5173,1,true,true,61631⟩,⟨63,5174,4,true,true,96501⟩]⟩,
   ⟨.column 2,[⟨64,5177,6,true,true,62216⟩]⟩,
   ⟨.column 3,[⟨65,5182,3,true,true,62065⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 62 4) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62239,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 1,[⟨71,5196,4,false,true,395⟩,⟨72,5197,4,true,true,11⟩,⟨73,5198,6,false,false,60504⟩]⟩,
   ⟨.face 2,[⟨74,5201,4,false,true,401⟩]⟩,
   ⟨.face 3,[⟨75,5206,4,true,true,23⟩,⟨76,5207,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨77,5211,6,false,false,60504⟩]⟩,
   ⟨.face 8,[⟨78,5216,4,true,true,53⟩,⟨79,5217,6,false,false,60504⟩]⟩,
   ⟨.face 9,[⟨80,5220,4,false,true,443⟩]⟩,
   ⟨.face 23,[⟨81,5225,4,true,true,47⟩]⟩,
   ⟨.face 26,[⟨82,5230,4,true,true,65⟩]⟩,
   ⟨.face 32,[⟨83,5231,4,false,true,581⟩,⟨84,5232,4,true,true,197⟩,⟨85,5233,6,false,false,60504⟩]⟩,
   ⟨.face 33,[⟨86,5234,4,false,true,587⟩,⟨87,5235,4,true,true,203⟩,⟨88,5236,6,false,false,60504⟩,⟨89,5237,6,true,true,60503⟩]⟩,
   ⟨.face 34,[⟨90,5240,6,false,false,60504⟩]⟩,
   ⟨.face 35,[⟨91,5246,4,true,true,215⟩,⟨92,5247,6,false,false,60504⟩]⟩,
   ⟨.face 36,[⟨93,5252,2,false,false,98667⟩,⟨94,5253,4,false,true,605⟩,⟨95,5254,6,false,false,60504⟩]⟩,
   ⟨.face 40,[⟨96,5257,4,true,true,245⟩]⟩,
   ⟨.face 50,[⟨97,5260,4,true,true,209⟩,⟨98,5261,6,true,true,60503⟩]⟩,
   ⟨.face 51,[⟨99,5266,4,true,true,215⟩,⟨100,5267,6,false,false,60504⟩]⟩,
   ⟨.face 52,[⟨101,5270,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨102,5273,4,true,true,227⟩]⟩,
   ⟨.face 57,[⟨103,5276,4,true,true,251⟩]⟩,
   ⟨.face 58,[⟨104,5281,4,true,true,257⟩,⟨105,5282,6,true,true,60503⟩]⟩,
   ⟨.face 61,[⟨106,5287,4,true,true,275⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 71 36) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62249,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62246,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 17,[⟨107,5290,6,true,true,60515⟩]⟩,
   ⟨.face 20,[⟨108,5293,6,true,true,60515⟩]⟩,
   ⟨.face 21,[⟨109,5298,6,true,true,60515⟩]⟩,
   ⟨.face 48,[⟨110,5299,6,true,true,60515⟩]⟩,
   ⟨.face 50,[⟨111,5302,5,false,false,114⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 107 5) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62251,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 36,[⟨112,5305,6,false,false,60518⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 112 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 1,[⟨113,5306,3,false,false,10⟩]⟩,
   ⟨.face 2,[⟨114,5307,3,false,false,16⟩]⟩,
   ⟨.face 3,[⟨115,5308,3,false,false,22⟩]⟩,
   ⟨.face 4,[⟨116,5309,3,false,false,28⟩]⟩,
   ⟨.face 5,[⟨117,5310,3,false,false,34⟩]⟩,
   ⟨.face 6,[⟨118,5311,3,false,false,40⟩]⟩,
   ⟨.face 7,[⟨119,5312,3,false,false,46⟩]⟩,
   ⟨.face 17,[⟨120,5315,3,false,false,106⟩]⟩,
   ⟨.face 19,[⟨121,5318,3,false,false,118⟩]⟩,
   ⟨.face 22,[⟨122,5321,3,false,false,136⟩]⟩,
   ⟨.face 32,[⟨123,5322,3,false,false,196⟩,⟨124,5323,3,true,false,580⟩]⟩,
   ⟨.face 33,[⟨125,5324,3,false,false,202⟩]⟩,
   ⟨.face 34,[⟨126,5325,3,false,false,208⟩]⟩,
   ⟨.face 35,[⟨127,5326,3,false,false,214⟩]⟩,
   ⟨.face 36,[⟨128,5327,3,false,false,220⟩]⟩,
   ⟨.face 37,[⟨129,5328,3,false,false,226⟩]⟩,
   ⟨.face 38,[⟨130,5329,3,false,false,232⟩]⟩,
   ⟨.face 39,[⟨131,5330,3,false,false,238⟩]⟩,
   ⟨.face 48,[⟨132,5333,3,false,false,292⟩]⟩,
   ⟨.face 49,[⟨133,5336,3,false,false,298⟩]⟩,
   ⟨.face 50,[⟨134,5341,3,false,false,304⟩,⟨135,5342,6,true,true,60519⟩]⟩,
   ⟨.face 51,[⟨136,5345,3,false,false,310⟩]⟩,
   ⟨.face 52,[⟨137,5348,3,false,false,316⟩]⟩,
   ⟨.face 55,[⟨138,5351,3,false,false,334⟩]⟩,
   ⟨.face 56,[⟨139,5354,3,false,false,292⟩]⟩,
   ⟨.face 60,[⟨140,5357,3,false,false,316⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 113 28) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62255,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62257,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 10,[⟨141,5358,5,true,true,66⟩]⟩,
   ⟨.face 12,[⟨142,5361,6,false,false,60526⟩]⟩,
   ⟨.face 14,[⟨143,5364,6,false,false,60526⟩]⟩,
   ⟨.face 56,[⟨144,5367,6,false,false,60526⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 141 4) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,4,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62256,![0,1,2,3,5,4]⟩,⟨62257,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,3,4,5]⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 48,[⟨145,5371,5,false,false,105063⟩]⟩,
   ⟨.face 50,[⟨146,5375,5,false,false,105083⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 145 2) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 55,[⟨147,5378,3,false,false,334⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 147 1) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62239,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 9,[⟨148,5379,4,false,false,59⟩,⟨149,5380,4,true,false,443⟩,⟨150,5381,6,true,true,60535⟩]⟩,
   ⟨.face 10,[⟨151,5384,4,false,false,65⟩]⟩,
   ⟨.face 11,[⟨152,5387,4,false,false,71⟩]⟩,
   ⟨.face 12,[⟨153,5390,6,true,true,60535⟩]⟩,
   ⟨.face 26,[⟨154,5393,4,false,false,65⟩,⟨155,5394,6,false,false,60536⟩]⟩,
   ⟨.face 27,[⟨156,5397,4,false,false,71⟩]⟩,
   ⟨.face 40,[⟨157,5398,4,false,false,245⟩,⟨158,5399,4,true,false,629⟩,⟨159,5400,6,true,true,60535⟩]⟩,
   ⟨.face 41,[⟨160,5401,4,false,false,251⟩,⟨161,5402,4,true,false,635⟩,⟨162,5403,6,true,true,60535⟩]⟩,
   ⟨.face 42,[⟨163,5406,4,false,false,257⟩]⟩,
   ⟨.face 44,[⟨164,5413,2,true,true,106413⟩,⟨165,5414,4,false,false,269⟩,⟨166,5415,4,true,false,653⟩,⟨167,5416,6,true,true,60535⟩]⟩,
   ⟨.face 49,[⟨168,5419,6,true,true,60535⟩]⟩,
   ⟨.face 58,[⟨169,5422,4,false,false,257⟩]⟩,
   ⟨.face 59,[⟨170,5425,6,true,true,60535⟩]⟩,
   ⟨.face 60,[⟨171,5428,6,true,true,60535⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 148 24) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,2,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,2,3,4,5]⟩,⟨60558,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,4,5,3]⟩,⟨62256,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62266,![0,1,2,4,5,3]⟩,⟨62269,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62273,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60557,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 52,[⟨202,5505,5,true,true,112921⟩]⟩]

theorem match62 : passed cols frame61 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 202 1) :=
  (batch columns_checked frame61_checked match62).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62267,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62273,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60562,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,2,4,5,3]⟩,⟨62257,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62270,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60561,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 25,[⟨203,5508,6,true,true,60561⟩]⟩,
   ⟨.face 28,[⟨204,5511,6,true,true,60561⟩]⟩,
   ⟨.face 58,[⟨205,5516,5,false,false,162⟩,⟨206,5517,6,true,true,60561⟩]⟩,
   ⟨.face 60,[⟨207,5520,6,true,true,60561⟩]⟩]

theorem match63 : passed cols frame62 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 203 5) :=
  (batch columns_checked frame62_checked match63).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60564,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 8,[⟨208,5521,4,false,true,437⟩]⟩,
   ⟨.face 9,[⟨209,5522,6,false,false,60564⟩]⟩,
   ⟨.face 41,[⟨210,5523,6,false,false,60564⟩]⟩]

theorem match64 : passed cols frame63 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 208 3) :=
  (batch columns_checked frame63_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62280,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,4,5]⟩,⟨62288,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62283,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 5,[⟨257,5632,6,true,true,60575⟩]⟩,
   ⟨.face 6,[⟨258,5635,6,true,true,60575⟩]⟩,
   ⟨.face 21,[⟨259,5640,6,true,true,60575⟩]⟩,
   ⟨.face 28,[⟨260,5645,6,true,true,60575⟩]⟩,
   ⟨.face 38,[⟨261,5648,5,false,false,42⟩]⟩,
   ⟨.face 52,[⟨262,5651,6,true,true,60575⟩]⟩]

theorem match67 : passed cols frame65 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 257 6) :=
  (batch columns_checked frame65_checked match67).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover39, ``cover40, ``cover41, ``cover42, ``cover43, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover62, ``cover63, ``cover64, ``cover67] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame66 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60569,![0,1,2,3,5,4]⟩,⟨62286,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62289,![0,1,2,3,5,4]⟩,⟨62290,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,5,4]⟩,⟨60570,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 38,[⟨263,5654,6,false,false,60582⟩]⟩,
   ⟨.face 54,[⟨264,5659,2,true,true,303⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 263 2) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62299,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62300,![0,1,2,3,4,5]⟩,⟨60588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 0,[⟨265,5661,2,true,true,120997⟩]⟩,
   ⟨.face 12,[⟨266,5664,6,false,false,60588⟩]⟩,
   ⟨.face 22,[⟨267,5667,4,true,true,41⟩]⟩,
   ⟨.face 24,[⟨268,5672,4,true,true,53⟩]⟩,
   ⟨.face 26,[⟨269,5679,4,true,true,65⟩]⟩,
   ⟨.face 30,[⟨270,5684,4,true,true,89⟩]⟩,
   ⟨.face 38,[⟨271,5689,4,true,true,233⟩]⟩,
   ⟨.face 48,[⟨272,5694,4,true,true,197⟩]⟩,
   ⟨.face 50,[⟨273,5701,4,true,true,209⟩]⟩,
   ⟨.face 53,[⟨274,5706,4,true,true,227⟩]⟩,
   ⟨.face 54,[⟨275,5711,4,true,true,233⟩]⟩,
   ⟨.face 56,[⟨276,5718,4,true,true,245⟩]⟩,
   ⟨.face 58,[⟨277,5727,4,true,true,257⟩]⟩,
   ⟨.face 60,[⟨278,5732,4,true,true,269⟩]⟩,
   ⟨.face 61,[⟨279,5739,4,true,true,275⟩]⟩]

theorem match69 : passed cols frame67 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 265 15) :=
  (batch columns_checked frame67_checked match69).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62297,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,3,4,5]⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 0,[⟨280,5740,2,false,false,3⟩]⟩,
   ⟨.face 8,[⟨281,5741,6,true,true,60591⟩]⟩,
   ⟨.face 24,[⟨282,5742,6,true,true,60591⟩]⟩,
   ⟨.face 32,[⟨283,5745,6,true,true,60591⟩]⟩]

theorem match70 : passed cols frame68 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 280 4) :=
  (batch columns_checked frame68_checked match70).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62288,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62307,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60633,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60638,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60634,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60637,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 21,[⟨284,5748,5,false,true,516⟩,⟨285,5749,6,false,false,60638⟩]⟩,
   ⟨.face 38,[⟨286,5754,5,true,true,42⟩]⟩,
   ⟨.face 50,[⟨287,5759,5,true,true,114⟩]⟩,
   ⟨.face 54,[⟨288,5762,5,true,true,138⟩,⟨289,5763,6,true,true,60637⟩]⟩]

theorem match71 : passed cols frame69 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 284 6) :=
  (batch columns_checked frame69_checked match71).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,2,4,5,3]⟩,⟨60604,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60640,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60603,![0,1,2,4,5,3]⟩,⟨62308,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62309,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60639,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 0,[⟨290,5767,2,false,false,132643⟩]⟩,
   ⟨.face 20,[⟨291,5770,6,true,true,60639⟩]⟩,
   ⟨.face 38,[⟨292,5773,6,true,true,60639⟩]⟩,
   ⟨.face 44,[⟨293,5776,4,true,false,653⟩]⟩,
   ⟨.face 50,[⟨294,5781,4,false,false,209⟩]⟩,
   ⟨.face 54,[⟨295,5786,4,false,false,233⟩,⟨296,5787,6,false,false,60640⟩,⟨297,5788,6,true,true,60639⟩]⟩,
   ⟨.face 56,[⟨298,5793,4,false,false,245⟩]⟩]

theorem match72 : passed cols frame70 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 290 9) :=
  (batch columns_checked frame70_checked match72).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60614,![0,1,2,4,5,3]⟩,⟨60628,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60642,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60648,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,4,5,3]⟩,⟨62302,![0,1,2,4,5,3]⟩,⟨60613,![0,1,2,4,5,3]⟩,⟨60627,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60641,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 20,[⟨299,5796,2,false,true,483⟩]⟩,
   ⟨.face 36,[⟨300,5799,6,false,false,60648⟩]⟩]

theorem match73 : passed cols frame71 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 299 2) :=
  (batch columns_checked frame71_checked match73).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62314,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 16,[⟨301,5802,3,false,false,100⟩]⟩]

theorem match74 : passed cols frame72 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 301 1) :=
  (batch columns_checked frame72_checked match74).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62327,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60684,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨62287,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62322,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60683,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 13,[⟨302,5805,6,true,true,60683⟩]⟩,
   ⟨.face 46,[⟨303,5808,5,false,false,90⟩]⟩]

theorem match75 : passed cols frame73 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 302 2) :=
  (batch columns_checked frame73_checked match75).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62335,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62340,![0,1,2,3,4,5]⟩,⟨60712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 26,[⟨304,5813,4,true,true,65⟩]⟩]

theorem match76 : passed cols frame74 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 304 1) :=
  (batch columns_checked frame74_checked match76).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62314,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62341,![0,1,2,3,4,5]⟩,⟨60713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 22,[⟨305,5816,6,true,true,60713⟩]⟩,
   ⟨.face 24,[⟨306,5819,3,false,false,100⟩]⟩,
   ⟨.face 26,[⟨307,5824,3,false,false,112⟩]⟩,
   ⟨.face 30,[⟨308,5827,3,false,false,136⟩]⟩,
   ⟨.face 53,[⟨309,5832,3,false,false,322⟩]⟩,
   ⟨.face 56,[⟨310,5837,3,false,false,292⟩]⟩,
   ⟨.face 58,[⟨311,5844,3,false,false,304⟩]⟩,
   ⟨.face 60,[⟨312,5847,3,false,false,316⟩]⟩,
   ⟨.face 61,[⟨313,5852,3,false,false,322⟩]⟩]

theorem match77 : passed cols frame75 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 305 9) :=
  (batch columns_checked frame75_checked match77).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62342,![0,1,2,3,4,5]⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62334,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 44,[⟨314,5855,2,true,true,243⟩]⟩,
   ⟨.face 58,[⟨315,5860,2,true,true,351⟩]⟩]

theorem match78 : passed cols frame76 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 314 2) :=
  (batch columns_checked frame76_checked match78).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨60634,![0,1,3,4,5,2]⟩,⟨62327,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62346,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 12,[⟨316,5863,5,false,false,78⟩]⟩,
   ⟨.face 56,[⟨317,5866,6,true,true,60769⟩]⟩,
   ⟨.face 58,[⟨318,5871,5,false,false,162⟩]⟩]

theorem match79 : passed cols frame77 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 316 3) :=
  (batch columns_checked frame77_checked match79).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60737,![0,1,3,4,5,2]⟩,⟨62347,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62340,![0,1,3,4,5,2]⟩,⟨60738,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 30,[⟨319,5876,4,true,true,89⟩]⟩,
   ⟨.face 40,[⟨320,5879,6,false,false,60772⟩]⟩]

theorem match80 : passed cols frame78 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 319 2) :=
  (batch columns_checked frame78_checked match80).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,3,4,5,2]⟩,⟨60741,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60774,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62328,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60742,![0,1,3,4,5,2]⟩,⟨62348,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60773,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 20,[⟨321,5882,6,true,true,60773⟩]⟩,
   ⟨.face 22,[⟨322,5887,3,false,false,136⟩]⟩,
   ⟨.face 36,[⟨323,5890,6,true,true,60773⟩]⟩,
   ⟨.face 48,[⟨324,5893,6,true,true,60773⟩]⟩,
   ⟨.face 53,[⟨325,5896,3,false,false,322⟩]⟩,
   ⟨.face 54,[⟨326,5899,3,false,false,328⟩]⟩,
   ⟨.face 58,[⟨327,5904,3,false,false,304⟩]⟩,
   ⟨.face 62,[⟨328,5907,6,true,true,60773⟩]⟩,
   ⟨.face 63,[⟨329,5911,0,false,false,168475⟩]⟩]

theorem match81 : passed cols frame79 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 321 9) :=
  (batch columns_checked frame79_checked match81).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60641,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60747,![0,1,3,4,5,2]⟩,⟨60761,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60776,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60642,![0,1,3,4,5,2]⟩,⟨62329,![0,1,3,4,5,2]⟩,⟨62342,![0,1,3,4,5,2]⟩,⟨60748,![0,1,3,4,5,2]⟩,⟨60762,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60775,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 28,[⟨330,5914,6,false,false,60776⟩]⟩,
   ⟨.face 44,[⟨331,5917,2,false,true,627⟩,⟨332,5918,6,false,false,60776⟩]⟩]

theorem match82 : passed cols frame80 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 330 3) :=
  (batch columns_checked frame80_checked match82).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,3,4,5]⟩,⟨62350,![0,1,2,3,4,5]⟩,⟨62351,![0,1,2,3,4,5]⟩,⟨60778,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 1,[⟨333,5919,1,false,false,8⟩]⟩,
   ⟨.face 4,[⟨334,5920,1,false,false,26⟩]⟩,
   ⟨.face 5,[⟨335,5921,1,false,false,32⟩]⟩,
   ⟨.face 20,[⟨336,5924,1,false,false,122⟩]⟩,
   ⟨.face 21,[⟨337,5927,1,false,false,128⟩]⟩,
   ⟨.face 29,[⟨338,5932,6,true,true,60777⟩]⟩,
   ⟨.face 36,[⟨339,5935,1,false,false,218⟩]⟩,
   ⟨.face 53,[⟨340,5940,6,true,true,60777⟩]⟩]

theorem match83 : passed cols frame81 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 333 8) :=
  (batch columns_checked frame81_checked match83).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62355,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62361,![0,1,2,3,5,4]⟩,⟨62362,![0,1,2,3,5,4]⟩,⟨62363,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 33,[⟨341,5943,6,true,true,60791⟩]⟩,
   ⟨.face 36,[⟨342,5946,6,true,true,60791⟩]⟩]

theorem match84 : passed cols frame82 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 341 2) :=
  (batch columns_checked frame82_checked match84).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62237,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60794,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62366,![0,1,2,3,4,5]⟩,⟨60793,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 0,[⟨343,5949,4,false,false,5⟩]⟩,
   ⟨.face 3,[⟨344,5950,4,false,false,23⟩,⟨345,5951,6,true,true,60793⟩]⟩,
   ⟨.face 6,[⟨346,5954,6,true,true,60793⟩]⟩,
   ⟨.face 11,[⟨347,5957,6,true,true,60793⟩]⟩,
   ⟨.face 26,[⟨348,5960,4,false,false,65⟩]⟩,
   ⟨.face 34,[⟨349,5963,6,true,true,60793⟩]⟩,
   ⟨.face 35,[⟨350,5966,6,true,true,60793⟩]⟩,
   ⟨.face 50,[⟨351,5971,4,false,false,209⟩,⟨352,5972,6,true,true,60793⟩]⟩,
   ⟨.face 51,[⟨353,5977,4,false,false,215⟩,⟨354,5978,6,true,true,60793⟩]⟩,
   ⟨.face 58,[⟨355,5983,4,false,false,257⟩]⟩]

theorem match85 : passed cols frame83 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 343 13) :=
  (batch columns_checked frame83_checked match85).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60797,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62368,![0,1,2,3,5,4]⟩,⟨60798,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62371,![0,1,2,3,4,5]⟩,⟨60801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 17,[⟨356,5984,1,true,true,104⟩,⟨357,5985,6,false,false,60802⟩]⟩,
   ⟨.face 20,[⟨358,5988,6,false,false,60802⟩]⟩,
   ⟨.face 21,[⟨359,5991,6,false,false,60802⟩]⟩,
   ⟨.face 48,[⟨360,5994,6,false,false,60802⟩]⟩,
   ⟨.face 50,[⟨361,5997,6,false,false,60802⟩]⟩]

theorem match86 : passed cols frame84 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 356 6) :=
  (batch columns_checked frame84_checked match86).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62246,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62382,![0,1,2,3,5,4]⟩,⟨60821,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62358,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60822,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 19,[⟨362,6000,6,true,true,60825⟩]⟩,
   ⟨.face 22,[⟨363,6003,6,true,true,60825⟩]⟩,
   ⟨.face 48,[⟨364,6006,5,false,false,102⟩]⟩,
   ⟨.face 54,[⟨365,6009,6,true,true,60825⟩]⟩]

theorem match87 : passed cols frame85 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 362 4) :=
  (batch columns_checked frame85_checked match87).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62380,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62385,![0,1,2,4,5,3]⟩,⟨60838,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60844,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,4,5,3]⟩,⟨62371,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60837,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 49,[⟨377,6044,6,true,true,60843⟩]⟩,
   ⟨.face 54,[⟨378,6047,6,true,true,60843⟩]⟩]

theorem match89 : passed cols frame86 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 377 2) :=
  (batch columns_checked frame86_checked match89).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60846,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60845,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 55,[⟨379,6050,3,true,true,334⟩]⟩]

theorem match90 : passed cols frame87 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 379 1) :=
  (batch columns_checked frame87_checked match90).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,3,4,5]⟩,⟨62388,![0,1,2,3,4,5]⟩,⟨60848,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62349,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60847,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 9,[⟨380,6051,1,false,false,56⟩,⟨381,6052,1,true,false,440⟩,⟨382,6053,6,true,true,60847⟩]⟩,
   ⟨.face 12,[⟨383,6054,1,false,false,74⟩,⟨384,6055,6,true,true,60847⟩]⟩,
   ⟨.face 13,[⟨385,6056,1,false,false,80⟩,⟨386,6057,6,true,true,60847⟩]⟩,
   ⟨.face 25,[⟨387,6060,6,true,true,60847⟩]⟩,
   ⟨.face 27,[⟨388,6063,6,true,true,60847⟩]⟩,
   ⟨.face 28,[⟨389,6066,6,true,true,60847⟩]⟩,
   ⟨.face 29,[⟨390,6069,6,true,true,60847⟩]⟩,
   ⟨.face 30,[⟨391,6072,6,true,true,60847⟩]⟩,
   ⟨.face 42,[⟨392,6075,6,true,true,60847⟩]⟩,
   ⟨.face 43,[⟨393,6078,6,true,true,60847⟩]⟩,
   ⟨.face 44,[⟨394,6083,1,false,false,266⟩,⟨395,6084,6,true,true,60847⟩]⟩]

theorem match91 : passed cols frame88 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 380 16) :=
  (batch columns_checked frame88_checked match91).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,4,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62252,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62389,![0,1,2,3,4,5]⟩,⟨60849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 16,[⟨396,6088,1,true,true,189221⟩]⟩,
   ⟨.face 17,[⟨397,6092,1,true,true,189229⟩]⟩,
   ⟨.face 18,[⟨398,6096,1,true,true,189237⟩]⟩,
   ⟨.face 19,[⟨399,6100,1,true,true,189245⟩]⟩,
   ⟨.face 20,[⟨400,6104,1,true,true,189253⟩]⟩,
   ⟨.face 22,[⟨401,6108,1,true,true,189269⟩]⟩,
   ⟨.face 53,[⟨402,6115,6,false,false,60850⟩]⟩]

theorem match92 : passed cols frame89 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 396 7) :=
  (batch columns_checked frame89_checked match92).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62357,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60864,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62395,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62397,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60863,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 8,[⟨403,6116,5,true,true,54⟩]⟩,
   ⟨.face 9,[⟨404,6119,6,false,false,60864⟩]⟩,
   ⟨.face 13,[⟨405,6124,6,false,false,60864⟩]⟩,
   ⟨.face 15,[⟨406,6129,6,false,false,60864⟩]⟩]

theorem match93 : passed cols frame90 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 403 4) :=
  (batch columns_checked frame90_checked match93).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumPacked1745_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1745

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame91 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62362,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62388,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60878,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62400,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62402,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60877,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 10,[⟨407,6132,1,true,true,50⟩]⟩,
   ⟨.face 41,[⟨408,6135,6,false,false,60878⟩]⟩,
   ⟨.face 44,[⟨409,6138,6,false,false,60878⟩]⟩,
   ⟨.face 46,[⟨410,6141,6,false,false,60878⟩]⟩,
   ⟨.face 47,[⟨411,6146,6,false,false,60878⟩]⟩,
   ⟨.face 56,[⟨412,6149,6,false,false,60878⟩]⟩]

theorem match94 : passed cols frame91 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 407 6) :=
  (batch columns_checked frame91_checked match94).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62259,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62365,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60884,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62405,![0,1,2,3,4,5]⟩,⟨60883,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 11,[⟨413,6150,4,false,false,71⟩,⟨414,6151,6,true,true,60883⟩]⟩,
   ⟨.face 14,[⟨415,6154,6,true,true,60883⟩]⟩,
   ⟨.face 58,[⟨416,6159,4,false,false,257⟩,⟨417,6160,6,true,true,60883⟩]⟩]

theorem match95 : passed cols frame92 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 413 5) :=
  (batch columns_checked frame92_checked match95).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62406,![0,1,2,3,4,5]⟩,⟨60886,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62260,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62404,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 2,[⟨418,6163,6,false,false,60886⟩]⟩,
   ⟨.face 19,[⟨419,6164,3,false,true,502⟩,⟨420,6165,3,true,true,118⟩,⟨421,6166,6,false,false,60886⟩]⟩,
   ⟨.face 22,[⟨422,6169,6,false,false,60886⟩]⟩,
   ⟨.face 30,[⟨423,6172,6,false,false,60886⟩]⟩,
   ⟨.face 48,[⟨424,6177,3,true,true,292⟩]⟩,
   ⟨.face 50,[⟨425,6182,3,false,true,688⟩,⟨426,6183,3,true,true,304⟩]⟩,
   ⟨.face 51,[⟨427,6188,3,true,true,310⟩,⟨428,6189,6,false,false,60886⟩]⟩,
   ⟨.face 58,[⟨429,6194,3,true,true,304⟩,⟨430,6195,6,false,false,60886⟩]⟩,
   ⟨.face 59,[⟨431,6198,6,false,false,60886⟩]⟩]

theorem match96 : passed cols frame93 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 418 14) :=
  (batch columns_checked frame93_checked match96).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60797,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,1,2,3,4,5]⟩,⟨60896,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60798,![0,1,3,4,5,2]⟩,⟨62387,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60895,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 8,[⟨432,6201,1,false,false,50⟩]⟩,
   ⟨.face 25,[⟨433,6202,1,false,false,152⟩,⟨434,6203,6,true,true,60895⟩]⟩,
   ⟨.face 28,[⟨435,6206,6,true,true,60895⟩]⟩,
   ⟨.face 29,[⟨436,6209,6,true,true,60895⟩]⟩,
   ⟨.face 30,[⟨437,6212,6,true,true,60895⟩]⟩,
   ⟨.face 58,[⟨438,6215,6,true,true,60895⟩]⟩,
   ⟨.face 59,[⟨439,6218,6,true,true,60895⟩]⟩]

theorem match97 : passed cols frame94 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 432 8) :=
  (batch columns_checked frame94_checked match97).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62271,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62383,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62405,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60922,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60934,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62414,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60921,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 43,[⟨447,6241,4,false,false,263⟩]⟩,
   ⟨.face 46,[⟨448,6243,2,true,true,212633⟩]⟩]

theorem match99 : passed cols frame95 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 447 2) :=
  (batch columns_checked frame95_checked match99).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62398,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62415,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60926,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60936,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62272,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60925,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60935,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 26,[⟨449,6246,3,false,true,496⟩,⟨450,6247,6,false,false,60936⟩]⟩,
   ⟨.face 54,[⟨451,6249,2,false,false,213351⟩]⟩,
   ⟨.face 59,[⟨452,6252,3,true,true,310⟩,⟨453,6253,6,true,true,60935⟩]⟩]

theorem match100 : passed cols frame96 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 449 5) :=
  (batch columns_checked frame96_checked match100).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60837,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62421,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60838,![0,1,3,4,5,2]⟩,⟨62402,![0,1,3,4,5,2]⟩,⟨62410,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 28,[⟨454,6258,6,true,true,60943⟩]⟩,
   ⟨.face 59,[⟨455,6261,6,true,true,60943⟩]⟩,
   ⟨.face 60,[⟨456,6264,6,true,true,60943⟩]⟩,
   ⟨.face 62,[⟨457,6267,6,true,true,60943⟩]⟩]

theorem match101 : passed cols frame97 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 454 4) :=
  (batch columns_checked frame97_checked match101).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62277,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60948,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨62427,![0,1,2,3,4,5]⟩,⟨62428,![0,1,2,3,4,5]⟩,⟨60947,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 18,[⟨458,6270,2,false,false,111⟩]⟩,
   ⟨.face 22,[⟨459,6273,6,true,true,60947⟩]⟩,
   ⟨.face 30,[⟨460,6278,2,false,false,159⟩]⟩,
   ⟨.face 34,[⟨461,6281,6,true,true,60947⟩]⟩,
   ⟨.face 54,[⟨462,6286,2,false,false,303⟩]⟩]

theorem match102 : passed cols frame98 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 458 5) :=
  (batch columns_checked frame98_checked match102).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,4,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62350,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,2,3,5,4]⟩,⟨62430,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62433,![0,1,2,3,4,5]⟩,⟨60954,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60953,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 38,[⟨463,6293,6,true,true,60953⟩]⟩]

theorem match103 : passed cols frame99 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 463 1) :=
  (batch columns_checked frame99_checked match103).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62283,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62434,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60976,![0,1,2,3,4,5]⟩,⟨60978,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60980,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60975,![0,1,2,3,4,5]⟩,⟨60977,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60979,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 7,[⟨464,6296,6,true,true,60979⟩]⟩,
   ⟨.face 36,[⟨465,6299,6,true,true,60979⟩]⟩]

theorem match104 : passed cols frame100 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 464 2) :=
  (batch columns_checked frame100_checked match104).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60958,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62440,![0,1,2,3,5,4]⟩,⟨62441,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60988,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62286,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,4,5,3]⟩,⟨60957,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60987,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 2,[⟨466,6302,2,true,true,15⟩]⟩,
   ⟨.face 6,[⟨467,6305,6,false,false,60988⟩]⟩,
   ⟨.face 36,[⟨468,6308,6,false,false,60988⟩]⟩,
   ⟨.face 42,[⟨469,6311,6,false,false,60988⟩]⟩]

theorem match105 : passed cols frame101 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 466 4) :=
  (batch columns_checked frame101_checked match105).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,3,5,4]⟩,⟨62443,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62361,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 5,[⟨470,6316,6,true,true,60995⟩]⟩,
   ⟨.face 34,[⟨471,6319,1,false,false,194⟩]⟩,
   ⟨.face 39,[⟨472,6322,6,true,true,60995⟩]⟩,
   ⟨.face 52,[⟨473,6325,6,true,true,60995⟩]⟩,
   ⟨.face 54,[⟨474,6328,1,true,false,698⟩,⟨475,6329,6,true,true,60995⟩]⟩,
   ⟨.face 55,[⟨476,6334,6,true,true,60995⟩]⟩,
   ⟨.face 60,[⟨477,6339,6,true,true,60995⟩]⟩]

theorem match106 : passed cols frame102 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 470 8) :=
  (batch columns_checked frame102_checked match106).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62364,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62453,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62454,![0,1,2,3,4,5]⟩,⟨61018,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62295,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61017,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 4,[⟨478,6342,4,true,true,29⟩]⟩,
   ⟨.face 18,[⟨479,6345,6,false,false,61018⟩]⟩,
   ⟨.face 20,[⟨480,6348,6,false,false,61018⟩]⟩,
   ⟨.face 26,[⟨481,6353,4,true,true,65⟩]⟩,
   ⟨.face 38,[⟨482,6356,4,true,true,233⟩]⟩,
   ⟨.face 39,[⟨483,6361,4,true,true,239⟩]⟩,
   ⟨.face 50,[⟨484,6366,4,true,true,209⟩]⟩,
   ⟨.face 54,[⟨485,6369,6,false,false,61018⟩]⟩]

theorem match107 : passed cols frame103 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 478 8) :=
  (batch columns_checked frame103_checked match107).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62297,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62446,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61019,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61024,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61020,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62456,![0,1,2,3,4,5]⟩,⟨61023,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 6,[⟨486,6372,6,true,true,61023⟩]⟩,
   ⟨.face 19,[⟨487,6375,6,true,true,61023⟩]⟩,
   ⟨.face 54,[⟨488,6380,2,false,false,303⟩,⟨489,6381,6,true,true,61023⟩]⟩]

theorem match108 : passed cols frame104 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 486 4) :=
  (batch columns_checked frame104_checked match108).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62368,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62430,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61027,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61034,![0,1,2,3,4,5]⟩,⟨61036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61028,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61033,![0,1,2,3,4,5]⟩,⟨61035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 21,[⟨490,6384,6,false,false,61036⟩]⟩]

theorem match109 : passed cols frame105 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 490 1) :=
  (batch columns_checked frame105_checked match109).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,3,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62303,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61048,![0,1,2,3,4,5]⟩,⟨61050,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62434,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62457,![0,1,2,3,4,5]⟩,⟨62458,![0,1,2,3,4,5]⟩,⟨61047,![0,1,2,3,4,5]⟩,⟨61049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 23,[⟨491,6389,6,false,false,61050⟩]⟩,
   ⟨.face 38,[⟨492,6393,5,true,true,244793⟩]⟩]

theorem match110 : passed cols frame106 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 491 2) :=
  (batch columns_checked frame106_checked match110).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60977,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62458,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61088,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62382,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60978,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61084,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61087,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 18,[⟨493,6396,5,false,false,114⟩]⟩,
   ⟨.face 23,[⟨494,6399,5,true,false,528⟩,⟨495,6400,6,true,true,61087⟩]⟩,
   ⟨.face 52,[⟨496,6403,5,true,false,510⟩]⟩]

theorem match111 : passed cols frame107 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 493 4) :=
  (batch columns_checked frame107_checked match111).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60628,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,3,4,5,2]⟩,⟨62456,![0,1,3,4,5,2]⟩,⟨61057,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61092,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60627,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61058,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61091,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 22,[⟨503,6424,2,true,false,495⟩,⟨504,6425,6,true,true,61097⟩]⟩,
   ⟨.face 38,[⟨505,6428,6,true,true,61097⟩]⟩]

theorem match113 : passed cols frame108 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 503 3) :=
  (batch columns_checked frame108_checked match113).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62385,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62443,![0,1,3,4,5,2]⟩,⟨61033,![0,1,3,4,5,2]⟩,⟨61069,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61100,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61034,![0,1,3,4,5,2]⟩,⟨61070,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 38,[⟨506,6431,1,true,true,218⟩]⟩,
   ⟨.face 39,[⟨507,6435,0,true,true,260061⟩]⟩,
   ⟨.face 48,[⟨508,6440,1,true,true,290⟩,⟨509,6441,6,false,false,61106⟩]⟩,
   ⟨.face 53,[⟨510,6444,1,true,true,320⟩]⟩,
   ⟨.face 55,[⟨511,6448,0,false,false,260191⟩,⟨512,6449,6,false,false,61106⟩]⟩]

theorem match114 : passed cols frame109 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 506 7) :=
  (batch columns_checked frame109_checked match114).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62466,![0,1,2,3,4,5]⟩,⟨62467,![0,1,2,3,4,5]⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62312,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62426,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62460,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 30,[⟨513,6452,2,true,true,159⟩]⟩,
   ⟨.face 42,[⟨514,6455,6,false,false,61120⟩]⟩]

theorem match115 : passed cols frame110 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 513 2) :=
  (batch columns_checked frame110_checked match115).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,4,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,2,3,4,5]⟩,⟨62470,![0,1,2,3,4,5]⟩,⟨61126,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62429,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61125,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 8,[⟨515,6456,6,true,true,61125⟩]⟩,
   ⟨.face 9,[⟨516,6457,1,false,false,56⟩]⟩,
   ⟨.face 13,[⟨517,6458,6,true,true,61125⟩]⟩,
   ⟨.face 24,[⟨518,6461,6,true,true,61125⟩]⟩,
   ⟨.face 29,[⟨519,6464,6,true,true,61125⟩]⟩,
   ⟨.face 46,[⟨520,6467,6,true,true,61125⟩]⟩]

theorem match116 : passed cols frame111 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 515 6) :=
  (batch columns_checked frame111_checked match116).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62395,![0,2,3,4,5,1]⟩,⟨60976,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61166,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62322,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60975,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62473,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61165,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 15,[⟨521,6470,6,false,false,61166⟩]⟩]

theorem match117 : passed cols frame112 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 521 1) :=
  (batch columns_checked frame112_checked match117).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61139,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62480,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61174,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62440,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62467,![0,1,3,4,5,2]⟩,⟨61140,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61173,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 44,[⟨522,6473,2,false,true,627⟩,⟨523,6474,6,false,false,61174⟩]⟩]

theorem match118 : passed cols frame113 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 522 2) :=
  (batch columns_checked frame113_checked match118).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62481,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61180,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62400,![0,2,3,4,5,1]⟩,⟨62442,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62470,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61179,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 14,[⟨524,6477,1,false,false,74⟩]⟩,
   ⟨.face 40,[⟨525,6482,1,false,false,242⟩,⟨526,6483,6,true,true,61179⟩]⟩,
   ⟨.face 47,[⟨527,6486,6,true,true,61179⟩]⟩,
   ⟨.face 60,[⟨528,6489,6,true,true,61179⟩]⟩]

theorem match119 : passed cols frame114 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 524 5) :=
  (batch columns_checked frame114_checked match119).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62335,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62453,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62482,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61206,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62403,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62491,![0,1,2,3,4,5]⟩,⟨61205,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 22,[⟨529,6492,6,true,true,61205⟩]⟩,
   ⟨.face 28,[⟨530,6495,6,true,true,61205⟩]⟩]

theorem match120 : passed cols frame115 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 529 2) :=
  (batch columns_checked frame115_checked match120).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62404,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62465,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62492,![0,1,2,3,4,5]⟩,⟨61208,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62336,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61207,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 24,[⟨531,6500,3,true,true,100⟩]⟩,
   ⟨.face 28,[⟨532,6503,6,false,false,61208⟩]⟩,
   ⟨.face 55,[⟨533,6508,3,true,true,334⟩]⟩,
   ⟨.face 58,[⟨534,6513,3,true,true,304⟩]⟩]

theorem match121 : passed cols frame116 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 531 4) :=
  (batch columns_checked frame116_checked match121).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62337,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61020,![0,2,3,4,5,1]⟩,⟨62466,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62484,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61212,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61019,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62493,![0,1,2,3,4,5]⟩,⟨61211,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 14,[⟨535,6516,6,true,true,61211⟩]⟩,
   ⟨.face 28,[⟨536,6519,6,true,true,61211⟩]⟩]

theorem match122 : passed cols frame117 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 535 2) :=
  (batch columns_checked frame117_checked match122).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62407,![0,2,3,4,5,1]⟩,⟨61028,![0,2,3,4,5,1]⟩,⟨62469,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61218,![0,1,2,3,4,5]⟩,⟨61220,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61027,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62487,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61217,![0,1,2,3,4,5]⟩,⟨61219,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 24,[⟨537,6522,1,true,true,146⟩]⟩,
   ⟨.face 29,[⟨538,6525,6,false,false,61220⟩]⟩]

theorem match123 : passed cols frame118 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 537 2) :=
  (batch columns_checked frame118_checked match123).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover94, ``cover95, ``cover96, ``cover97, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover118, ``cover119, ``cover120, ``cover121, ``cover122, ``cover123] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame119 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62346,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61084,![0,2,3,4,5,1]⟩,⟨61164,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62494,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61256,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62420,![0,2,3,4,5,1]⟩,⟨61083,![0,2,3,4,5,1]⟩,⟨61163,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61255,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 58,[⟨539,6528,6,true,true,61255⟩]⟩,
   ⟨.face 60,[⟨540,6531,5,false,false,174⟩]⟩]

theorem match124 : passed cols frame119 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 539 2) :=
  (batch columns_checked frame119_checked match124).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61100,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61218,![0,2,3,4,5,1]⟩,⟨61246,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61264,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62421,![0,2,3,4,5,1]⟩,⟨61099,![0,2,3,4,5,1]⟩,⟨62481,![0,2,3,4,5,1]⟩,⟨61217,![0,2,3,4,5,1]⟩,⟨61245,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61263,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 44,[⟨546,6551,1,false,false,266⟩,⟨547,6552,6,true,true,61263⟩]⟩,
   ⟨.face 56,[⟨548,6558,1,false,false,338⟩,⟨549,6559,2,false,false,308483⟩,⟨550,6560,6,true,true,61263⟩]⟩,
   ⟨.face 58,[⟨551,6563,1,false,false,338⟩]⟩]

theorem match127 : passed cols frame120 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 546 6) :=
  (batch columns_checked frame120_checked match127).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,3,4,5]⟩,⟨61266,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61265,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 2,[⟨552,6564,6,false,false,61266⟩]⟩,
   ⟨.face 4,[⟨553,6565,0,false,true,409⟩,⟨554,6566,6,false,false,61266⟩]⟩,
   ⟨.face 6,[⟨555,6567,0,false,true,421⟩,⟨556,6568,6,false,false,61266⟩]⟩,
   ⟨.face 8,[⟨557,6569,0,false,true,433⟩,⟨558,6570,6,false,false,61266⟩]⟩,
   ⟨.face 10,[⟨559,6571,0,false,true,445⟩,⟨560,6572,6,false,false,61266⟩]⟩,
   ⟨.face 12,[⟨561,6573,0,false,true,457⟩,⟨562,6574,6,false,false,61266⟩]⟩,
   ⟨.face 14,[⟨563,6575,0,false,true,469⟩,⟨564,6576,6,false,false,61266⟩]⟩,
   ⟨.face 16,[⟨565,6577,0,false,true,481⟩,⟨566,6578,6,false,false,61266⟩]⟩,
   ⟨.face 18,[⟨567,6579,0,false,true,493⟩,⟨568,6580,6,false,false,61266⟩]⟩,
   ⟨.face 20,[⟨569,6581,0,false,true,505⟩,⟨570,6582,6,false,false,61266⟩]⟩,
   ⟨.face 22,[⟨571,6583,0,false,true,517⟩,⟨572,6584,6,false,false,61266⟩]⟩,
   ⟨.face 24,[⟨573,6585,0,false,true,529⟩,⟨574,6586,6,false,false,61266⟩]⟩,
   ⟨.face 26,[⟨575,6587,0,false,true,541⟩,⟨576,6588,6,false,false,61266⟩]⟩,
   ⟨.face 28,[⟨577,6589,0,false,true,553⟩,⟨578,6590,6,false,false,61266⟩]⟩,
   ⟨.face 30,[⟨579,6591,6,false,false,61266⟩]⟩,
   ⟨.face 50,[⟨580,6593,5,false,true,308590⟩]⟩,
   ⟨.face 52,[⟨581,6595,5,false,true,308598⟩]⟩,
   ⟨.face 54,[⟨582,6598,6,false,false,61266⟩]⟩,
   ⟨.face 57,[⟨583,6601,6,false,false,61266⟩]⟩,
   ⟨.face 60,[⟨584,6604,6,false,false,61266⟩]⟩,
   ⟨.face 63,[⟨585,6607,0,true,true,373⟩]⟩]

theorem match128 : passed cols frame121 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 552 34) :=
  (batch columns_checked frame121_checked match128).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62496,![0,1,2,3,4,5]⟩,⟨62497,![0,1,2,3,4,5]⟩,⟨62498,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61268,![0,1,2,3,4,5]⟩]
        else ![⟨62233,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61267,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 3,[⟨586,6608,5,false,false,24⟩]⟩,
   ⟨.face 5,[⟨587,6611,6,true,true,61267⟩]⟩,
   ⟨.face 7,[⟨588,6614,6,true,true,61267⟩]⟩,
   ⟨.face 17,[⟨589,6617,6,true,true,61267⟩]⟩,
   ⟨.face 19,[⟨590,6620,6,true,true,61267⟩]⟩,
   ⟨.face 21,[⟨591,6625,6,true,true,61267⟩]⟩,
   ⟨.face 23,[⟨592,6630,6,true,true,61267⟩]⟩,
   ⟨.face 51,[⟨593,6633,5,false,false,120⟩]⟩,
   ⟨.face 55,[⟨594,6638,6,true,true,61267⟩]⟩]

theorem match129 : passed cols frame122 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 586 9) :=
  (batch columns_checked frame122_checked match129).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62499,![0,1,2,3,5,4]⟩,⟨62500,![0,1,2,3,5,4]⟩,⟨62501,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61276,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61275,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 34,[⟨595,6639,0,false,true,589⟩,⟨596,6640,6,false,false,61276⟩]⟩,
   ⟨.face 36,[⟨597,6643,6,false,false,61276⟩]⟩,
   ⟨.face 50,[⟨598,6646,6,false,false,61276⟩]⟩,
   ⟨.face 51,[⟨599,6649,0,false,true,685⟩,⟨600,6650,6,false,false,61276⟩]⟩,
   ⟨.face 63,[⟨601,6657,0,true,true,373⟩]⟩]

theorem match130 : passed cols frame123 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 595 7) :=
  (batch columns_checked frame123_checked match130).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62504,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨61278,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62503,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61277,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 33,[⟨602,6658,6,false,false,61278⟩]⟩]

theorem match131 : passed cols frame124 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 602 1) :=
  (batch columns_checked frame124_checked match131).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62507,![0,1,2,3,5,4]⟩,⟨62508,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61288,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61287,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 35,[⟨603,6663,6,false,false,61288⟩]⟩,
   ⟨.face 58,[⟨604,6669,4,true,true,313053⟩]⟩]

theorem match132 : passed cols frame125 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 603 2) :=
  (batch columns_checked frame125_checked match132).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62243,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62511,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61293,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61298,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62514,![0,1,2,3,5,4]⟩,⟨61294,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61297,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 21,[⟨605,6672,5,false,true,516⟩,⟨606,6673,6,false,false,61298⟩]⟩,
   ⟨.face 51,[⟨607,6676,5,true,true,120⟩]⟩]

theorem match133 : passed cols frame126 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 605 3) :=
  (batch columns_checked frame126_checked match133).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61300,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62512,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62516,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61299,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 0,[⟨608,6677,4,false,false,5⟩,⟨609,6678,6,true,true,61299⟩]⟩,
   ⟨.face 1,[⟨610,6679,6,true,true,61299⟩]⟩,
   ⟨.face 26,[⟨611,6684,4,false,false,65⟩]⟩,
   ⟨.face 32,[⟨612,6685,4,false,false,197⟩,⟨613,6686,6,true,true,61299⟩]⟩,
   ⟨.face 57,[⟨614,6689,4,false,false,251⟩]⟩]

theorem match134 : passed cols frame127 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 608 7) :=
  (batch columns_checked frame127_checked match134).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62521,![0,1,2,4,5,3]⟩,⟨61316,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61322,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62501,![0,1,2,4,5,3]⟩,⟨62508,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62519,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61315,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61321,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 52,[⟨615,6692,6,false,false,61322⟩]⟩]

theorem match135 : passed cols frame128 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 615 1) :=
  (batch columns_checked frame128_checked match135).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62525,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62527,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61334,![0,1,2,3,4,5]⟩]
        else ![⟨62253,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61333,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 11,[⟨616,6693,5,false,false,72⟩]⟩,
   ⟨.face 13,[⟨617,6696,6,true,true,61333⟩]⟩,
   ⟨.face 15,[⟨618,6699,6,true,true,61333⟩]⟩,
   ⟨.face 59,[⟨619,6702,5,false,false,168⟩]⟩]

theorem match136 : passed cols frame129 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 616 4) :=
  (batch columns_checked frame129_checked match136).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62523,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61348,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62529,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62531,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61347,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 42,[⟨620,6703,0,true,false,637⟩,⟨621,6704,6,true,true,61347⟩]⟩,
   ⟨.face 44,[⟨622,6707,6,true,true,61347⟩]⟩,
   ⟨.face 46,[⟨623,6710,0,true,false,661⟩]⟩,
   ⟨.face 63,[⟨624,6715,0,false,false,373⟩]⟩]

theorem match137 : passed cols frame130 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 620 5) :=
  (batch columns_checked frame130_checked match137).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,2,4,10,11],
   fun i b => (if b then ![⟨62258,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62528,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62530,![0,1,2,4,5,3]⟩,⟨62531,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61350,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62524,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61349,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 48,[⟨625,6720,6,false,false,61350⟩]⟩,
   ⟨.face 50,[⟨626,6725,6,false,false,61350⟩]⟩,
   ⟨.face 57,[⟨627,6730,6,false,false,61350⟩]⟩,
   ⟨.face 63,[⟨628,6736,0,true,true,327833⟩]⟩]

theorem match138 : passed cols frame131 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 625 4) :=
  (batch columns_checked frame131_checked match138).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62535,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61358,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62522,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61357,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 0,[⟨629,6739,6,true,true,61357⟩]⟩,
   ⟨.face 16,[⟨630,6740,3,true,false,484⟩,⟨631,6741,6,true,true,61357⟩]⟩,
   ⟨.face 48,[⟨632,6742,3,true,false,676⟩,⟨633,6743,6,true,true,61357⟩]⟩,
   ⟨.face 49,[⟨634,6744,6,true,true,61357⟩]⟩]

theorem match139 : passed cols frame132 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 629 6) :=
  (batch columns_checked frame132_checked match139).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,2,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62508,![0,1,3,4,5,2]⟩,⟨62524,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62537,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62540,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61376,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61375,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 48,[⟨635,6746,3,true,true,332965⟩]⟩,
   ⟨.face 51,[⟨636,6751,6,false,false,61376⟩]⟩]

theorem match140 : passed cols frame133 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 635 2) :=
  (batch columns_checked frame133_checked match140).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61394,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62516,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62547,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61393,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 8,[⟨637,6752,6,false,false,61394⟩]⟩,
   ⟨.face 9,[⟨638,6753,6,false,false,61394⟩]⟩,
   ⟨.face 40,[⟨639,6754,6,false,false,61394⟩]⟩,
   ⟨.face 63,[⟨640,6759,4,true,true,287⟩]⟩]

theorem match141 : passed cols frame134 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 637 4) :=
  (batch columns_checked frame134_checked match141).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62548,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61396,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62528,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62545,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61395,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 16,[⟨641,6760,3,false,false,100⟩]⟩,
   ⟨.face 17,[⟨642,6761,6,true,true,61395⟩]⟩,
   ⟨.face 48,[⟨643,6762,6,true,true,61395⟩]⟩]

theorem match142 : passed cols frame135 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 641 3) :=
  (batch columns_checked frame135_checked match142).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,2,8,9,11],
   fun i b => (if b then ![⟨62274,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62529,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62547,![0,1,3,4,5,2]⟩,⟨62549,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62552,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61412,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62520,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62538,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61411,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 44,[⟨644,6767,6,false,false,61412⟩]⟩,
   ⟨.face 63,[⟨645,6773,0,true,true,343321⟩]⟩]

theorem match143 : passed cols frame136 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 644 2) :=
  (batch columns_checked frame136_checked match143).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,2,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61414,![0,1,2,3,4,5]⟩]
        else ![⟨62275,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62521,![0,1,3,4,5,2]⟩,⟨62530,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62548,![0,1,3,4,5,2]⟩,⟨62550,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62552,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61413,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 48,[⟨646,6777,0,true,false,344068⟩]⟩,
   ⟨.face 63,[⟨647,6784,6,false,false,61414⟩]⟩]

theorem match144 : passed cols frame137 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 646 2) :=
  (batch columns_checked frame137_checked match144).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨62276,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,3,4,5]⟩,⟨61418,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61417,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 9,[⟨648,6785,2,false,true,441⟩,⟨649,6786,6,false,false,61418⟩]⟩,
   ⟨.face 17,[⟨650,6787,2,false,true,489⟩,⟨651,6788,6,false,false,61418⟩]⟩,
   ⟨.face 25,[⟨652,6789,2,false,true,537⟩,⟨653,6790,6,false,false,61418⟩]⟩,
   ⟨.face 57,[⟨654,6794,6,false,false,61418⟩]⟩,
   ⟨.face 63,[⟨655,6799,2,true,true,357⟩]⟩]

theorem match145 : passed cols frame138 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 648 8) :=
  (batch columns_checked frame138_checked match145).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,3,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62495,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,1,2,3,5,4]⟩,⟨62556,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61424,![0,1,2,3,4,5]⟩]
        else ![⟨62278,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61423,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 8,[⟨656,6804,6,true,true,61423⟩]⟩,
   ⟨.face 40,[⟨657,6808,0,false,false,346163⟩]⟩,
   ⟨.face 56,[⟨658,6812,0,false,false,346323⟩]⟩,
   ⟨.face 57,[⟨659,6816,0,false,false,346331⟩]⟩,
   ⟨.face 61,[⟨660,6820,0,false,false,346371⟩]⟩]

theorem match146 : passed cols frame139 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 656 5) :=
  (batch columns_checked frame139_checked match146).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨62280,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62496,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62557,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61428,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62561,![0,1,2,3,4,5]⟩,⟨62562,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61427,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 21,[⟨661,6823,6,false,false,61428⟩]⟩,
   ⟨.face 39,[⟨662,6826,5,true,true,48⟩]⟩]

theorem match147 : passed cols frame140 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 661 2) :=
  (batch columns_checked frame140_checked match147).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨60569,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61434,![0,1,2,3,4,5]⟩]
        else ![⟨60570,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62560,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62563,![0,1,2,3,5,4]⟩,⟨62564,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61433,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 63,[⟨663,6833,2,false,false,357⟩]⟩]

theorem match148 : passed cols frame141 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 663 1) :=
  (batch columns_checked frame141_checked match148).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62568,![0,1,2,3,5,4]⟩,⟨62569,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61448,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62499,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62556,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62565,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61447,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 38,[⟨664,6836,6,false,false,61448⟩]⟩,
   ⟨.face 39,[⟨665,6839,6,false,false,61448⟩]⟩,
   ⟨.face 53,[⟨666,6842,0,true,true,313⟩]⟩,
   ⟨.face 61,[⟨667,6847,0,true,true,361⟩]⟩]

theorem match149 : passed cols frame142 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 664 4) :=
  (batch columns_checked frame142_checked match149).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61456,![0,1,2,3,4,5]⟩]
        else ![⟨62292,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62570,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62574,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62575,![0,1,2,3,4,5]⟩,⟨61455,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 63,[⟨668,6854,4,false,false,287⟩]⟩]

theorem match150 : passed cols frame143 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 668 1) :=
  (batch columns_checked frame143_checked match150).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨62294,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62572,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62577,![0,1,2,3,4,5]⟩,⟨61460,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61459,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 19,[⟨669,6857,6,false,false,61460⟩]⟩,
   ⟨.face 23,[⟨670,6859,1,false,true,356610⟩]⟩]

theorem match151 : passed cols frame144 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 669 2) :=
  (batch columns_checked frame144_checked match151).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover124, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame145 : Frame :=
  ⟨![1,3,5,7,11],
   fun i b => (if b then ![⟨62298,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62573,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62579,![0,1,2,3,5,4]⟩,⟨62580,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61470,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62505,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62578,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61469,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 18,[⟨671,6867,2,true,false,358944⟩,⟨672,6868,6,true,true,61469⟩]⟩,
   ⟨.face 22,[⟨673,6874,4,true,true,358997⟩]⟩,
   ⟨.face 26,[⟨674,6883,6,true,true,61469⟩]⟩,
   ⟨.face 50,[⟨675,6890,6,true,true,61469⟩]⟩,
   ⟨.face 58,[⟨676,6899,6,true,true,61469⟩]⟩]

theorem match152 : passed cols frame145 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 671 6) :=
  (batch columns_checked frame145_checked match152).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,3,5,10,11],
   fun i b => (if b then ![⟨62302,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62577,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61480,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62580,![0,1,2,4,5,3]⟩,⟨62582,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61479,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 38,[⟨677,6905,2,false,false,362019⟩]⟩]

theorem match153 : passed cols frame146 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 677 1) :=
  (batch columns_checked frame146_checked match153).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨60603,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62575,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61502,![0,1,2,3,4,5]⟩]
        else ![⟨60604,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62585,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62586,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 63,[⟨678,6910,4,false,false,287⟩]⟩]

theorem match154 : passed cols frame147 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 678 1) :=
  (batch columns_checked frame147_checked match154).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62521,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62569,![0,1,3,4,5,2]⟩,⟨62582,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62588,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61526,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61532,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61525,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 37,[⟨679,6913,6,true,true,61531⟩]⟩]

theorem match155 : passed cols frame148 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 679 1) :=
  (batch columns_checked frame148_checked match155).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62603,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61570,![0,1,2,3,4,5]⟩]
        else ![⟨62319,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62525,![0,2,3,4,5,1]⟩,⟨62561,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62598,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 12,[⟨680,6916,5,false,false,78⟩]⟩,
   ⟨.face 45,[⟨681,6917,6,true,true,61569⟩]⟩]

theorem match156 : passed cols frame149 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 680 2) :=
  (batch columns_checked frame149_checked match156).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨60665,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62563,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62592,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61578,![0,1,2,3,4,5]⟩]
        else ![⟨60666,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62601,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62605,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 63,[⟨682,6922,2,false,false,357⟩]⟩]

theorem match157 : passed cols frame150 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 682 1) :=
  (batch columns_checked frame150_checked match157).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![1,5,6,7,10],
   fun i b => (if b then ![⟨62331,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62533,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62611,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62614,![0,1,2,3,4,5]⟩,⟨61606,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62572,![0,2,3,4,5,1]⟩,⟨62590,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62612,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61605,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 17,[⟨683,6927,6,true,true,61605⟩]⟩]

theorem match158 : passed cols frame151 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 683 1) :=
  (batch columns_checked frame151_checked match158).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨62332,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62534,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62610,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62615,![0,1,2,3,4,5]⟩,⟨61610,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62574,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 63,[⟨684,6932,4,true,true,287⟩]⟩]

theorem match159 : passed cols frame152 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 684 1) :=
  (batch columns_checked frame152_checked match159).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61612,![0,1,2,3,4,5]⟩]
        else ![⟨62333,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62535,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62591,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62611,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62616,![0,1,2,3,4,5]⟩,⟨61611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 63,[⟨685,6937,3,false,false,334⟩]⟩]

theorem match160 : passed cols frame153 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 685 1) :=
  (batch columns_checked frame153_checked match160).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![1,5,7,9,11],
   fun i b => (if b then ![⟨62338,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62594,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62613,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62620,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61630,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62536,![0,2,3,4,5,1]⟩,⟨62579,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62618,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61629,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 26,[⟨686,6944,6,true,true,61629⟩]⟩,
   ⟨.face 58,[⟨687,6951,6,true,true,61629⟩]⟩]

theorem match161 : passed cols frame154 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 686 2) :=
  (batch columns_checked frame154_checked match161).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![1,5,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62537,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62619,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61632,![0,1,2,3,4,5]⟩]
        else ![⟨62339,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62580,![0,2,3,4,5,1]⟩,⟨62595,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62614,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62620,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 58,[⟨688,6958,6,false,false,61632⟩]⟩]

theorem match162 : passed cols frame155 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 688 1) :=
  (batch columns_checked frame155_checked match162).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62345,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62546,![0,2,3,4,5,1]⟩,⟨61496,![0,2,3,4,5,1]⟩,⟨62603,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62622,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61495,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 63,[⟨689,6961,5,true,true,192⟩]⟩]

theorem match163 : passed cols frame156 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 689 1) :=
  (batch columns_checked frame156_checked match163).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨60737,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62586,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62615,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61658,![0,1,2,3,4,5]⟩]
        else ![⟨60738,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62547,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62623,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61657,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 63,[⟨690,6964,4,false,false,287⟩]⟩]

theorem match164 : passed cols frame157 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 690 1) :=
  (batch columns_checked frame157_checked match164).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨60741,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62548,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62604,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62624,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61660,![0,1,2,3,4,5]⟩]
        else ![⟨60742,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62616,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61659,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 49,[⟨691,6967,6,false,false,61660⟩]⟩,
   ⟨.face 63,[⟨692,6970,3,true,true,334⟩]⟩]

theorem match165 : passed cols frame158 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 691 2) :=
  (batch columns_checked frame158_checked match165).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![1,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61526,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61672,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62552,![0,2,3,4,5,1]⟩,⟨61525,![0,2,3,4,5,1]⟩,⟨62609,![0,2,3,4,5,1]⟩,⟨62621,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62625,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 45,[⟨693,6973,6,false,false,61672⟩]⟩]

theorem match166 : passed cols frame159 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 693 1) :=
  (batch columns_checked frame159_checked match166).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![2,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62626,![0,1,2,3,4,5]⟩,⟨62627,![0,1,2,3,4,5]⟩,⟨62628,![0,1,2,3,4,5]⟩,⟨61674,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61673,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 0,[⟨694,6974,1,false,false,2⟩]⟩]

theorem match167 : passed cols frame160 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 694 1) :=
  (batch columns_checked frame160_checked match167).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62632,![0,1,2,3,4,5]⟩,⟨62633,![0,1,2,3,4,5]⟩,⟨62634,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61684,![0,1,2,3,4,5]⟩]
        else ![⟨62352,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61683,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 1,[⟨695,6975,6,true,true,61683⟩]⟩,
   ⟨.face 5,[⟨696,6978,6,true,true,61683⟩]⟩,
   ⟨.face 7,[⟨697,6981,6,true,true,61683⟩]⟩,
   ⟨.face 17,[⟨698,6984,6,true,true,61683⟩]⟩,
   ⟨.face 25,[⟨699,6989,6,true,true,61683⟩]⟩]

theorem match168 : passed cols frame161 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 695 5) :=
  (batch columns_checked frame161_checked match168).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨62355,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62628,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61694,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62637,![0,1,2,3,5,4]⟩,⟨62638,![0,1,2,3,5,4]⟩,⟨62639,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61693,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 37,[⟨700,6992,1,false,true,608⟩,⟨701,6993,6,false,false,61694⟩]⟩,
   ⟨.face 51,[⟨702,6996,1,true,true,296⟩]⟩,
   ⟨.face 57,[⟨703,7001,6,false,false,61694⟩]⟩]

theorem match169 : passed cols frame162 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 700 4) :=
  (batch columns_checked frame162_checked match169).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![2,3,4,10,11],
   fun i b => (if b then ![⟨62363,![1,2,3,4,5,0]⟩,⟨62501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62639,![0,1,2,4,5,3]⟩,⟨62642,![0,1,2,4,5,3]⟩,⟨62644,![0,1,2,4,5,3]⟩,⟨61710,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61716,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62631,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61709,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61715,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 48,[⟨704,7006,6,false,false,61716⟩]⟩]

theorem match170 : passed cols frame163 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 704 1) :=
  (batch columns_checked frame163_checked match170).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62646,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62647,![0,1,2,3,4,5]⟩,⟨61718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62645,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 2,[⟨705,7007,6,false,false,61718⟩]⟩]

theorem match171 : passed cols frame164 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 705 1) :=
  (batch columns_checked frame164_checked match171).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62649,![0,1,2,3,5,4]⟩,⟨61721,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62652,![0,1,2,3,4,5]⟩,⟨61726,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62627,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61722,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61725,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 21,[⟨706,7010,6,true,true,61725⟩]⟩]

theorem match172 : passed cols frame165 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 706 1) :=
  (batch columns_checked frame165_checked match172).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![2,3,5,7,11],
   fun i b => (if b then ![⟨62366,![1,2,3,4,5,0]⟩,⟨62505,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62647,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62653,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62629,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62654,![0,1,2,3,5,4]⟩,⟨62655,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 35,[⟨707,7015,6,true,true,61735⟩]⟩]

theorem match173 : passed cols frame166 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 707 1) :=
  (batch columns_checked frame166_checked match173).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62511,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62659,![0,1,2,3,5,4]⟩,⟨61755,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61760,![0,1,2,3,4,5]⟩]
        else ![⟨62374,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62634,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61756,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61759,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 49,[⟨708,7018,6,true,true,61759⟩]⟩,
   ⟨.face 55,[⟨709,7021,6,true,true,61759⟩]⟩]

theorem match174 : passed cols frame167 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 708 2) :=
  (batch columns_checked frame167_checked match174).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62662,![0,1,2,4,5,3]⟩,⟨61772,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61778,![0,1,2,3,4,5]⟩]
        else ![⟨62380,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62639,![0,1,3,4,5,2]⟩,⟨62652,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61771,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61777,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 19,[⟨714,7038,1,false,false,104⟩]⟩,
   ⟨.face 32,[⟨715,7043,1,false,false,194⟩]⟩,
   ⟨.face 33,[⟨716,7046,1,false,false,200⟩]⟩,
   ⟨.face 48,[⟨717,7053,0,false,false,444227⟩,⟨718,7054,1,false,false,290⟩,⟨719,7055,6,true,true,61777⟩]⟩,
   ⟨.face 52,[⟨720,7062,2,true,true,444241⟩,⟨721,7063,6,true,true,61777⟩]⟩,
   ⟨.face 53,[⟨722,7067,6,true,true,61777⟩]⟩,
   ⟨.face 55,[⟨723,7070,6,true,true,61777⟩]⟩]

theorem match176 : passed cols frame168 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 714 10) :=
  (batch columns_checked frame168_checked match176).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62519,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62664,![0,1,2,4,5,3]⟩,⟨61786,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62642,![0,1,3,4,5,2]⟩,⟨62655,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61785,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 48,[⟨724,7073,6,false,false,61792⟩]⟩,
   ⟨.face 49,[⟨725,7076,6,false,false,61792⟩]⟩,
   ⟨.face 54,[⟨726,7079,6,false,false,61792⟩]⟩]

theorem match177 : passed cols frame169 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 724 3) :=
  (batch columns_checked frame169_checked match177).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![2,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62626,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61806,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62666,![0,1,2,3,4,5]⟩,⟨62667,![0,1,2,3,4,5]⟩,⟨61805,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 13,[⟨727,7080,6,false,false,61806⟩]⟩,
   ⟨.face 29,[⟨728,7083,6,false,false,61806⟩]⟩,
   ⟨.face 44,[⟨729,7086,6,false,false,61806⟩]⟩]

theorem match178 : passed cols frame170 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 727 3) :=
  (batch columns_checked frame170_checked match178).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨62390,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62633,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62672,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62674,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 10,[⟨730,7089,5,true,true,66⟩]⟩,
   ⟨.face 15,[⟨731,7092,6,false,false,61826⟩]⟩,
   ⟨.face 25,[⟨732,7095,6,false,false,61826⟩]⟩,
   ⟨.face 59,[⟨733,7098,6,false,false,61826⟩]⟩]

theorem match179 : passed cols frame171 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 730 4) :=
  (batch columns_checked frame171_checked match179).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨62393,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62638,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62667,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61840,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62677,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62679,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61839,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 40,[⟨734,7101,1,true,true,242⟩]⟩,
   ⟨.face 45,[⟨735,7104,6,false,false,61840⟩]⟩,
   ⟨.face 57,[⟨736,7107,6,false,false,61840⟩]⟩,
   ⟨.face 59,[⟨737,7110,1,true,true,344⟩]⟩]

theorem match180 : passed cols frame172 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 734 4) :=
  (batch columns_checked frame172_checked match180).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![2,4,8,9,11],
   fun i b => (if b then ![⟨62400,![1,2,3,4,5,0]⟩,⟨62529,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62643,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62677,![0,1,3,4,5,2]⟩,⟨62680,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61858,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62683,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61857,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 9,[⟨738,7115,6,true,true,61857⟩]⟩]

theorem match181 : passed cols frame173 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 738 1) :=
  (batch columns_checked frame173_checked match181).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62665,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62687,![0,1,2,3,4,5]⟩,⟨61868,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62533,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62685,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61867,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 18,[⟨739,7116,6,false,false,61868⟩]⟩,
   ⟨.face 22,[⟨740,7119,3,true,true,136⟩]⟩]

theorem match182 : passed cols frame174 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 739 2) :=
  (batch columns_checked frame174_checked match182).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61722,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62688,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62691,![0,1,2,3,4,5]⟩,⟨61878,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61721,![0,2,3,4,5,1]⟩,⟨62666,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61877,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 29,[⟨741,7122,6,true,true,61877⟩]⟩]

theorem match183 : passed cols frame175 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 741 1) :=
  (batch columns_checked frame175_checked match183).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![2,5,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62655,![0,2,3,4,5,1]⟩,⟨62670,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62694,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61894,![0,1,2,3,4,5]⟩]
        else ![⟨62406,![1,2,3,4,5,0]⟩,⟨62537,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62687,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62693,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61893,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 35,[⟨742,7129,6,false,false,61894⟩]⟩,
   ⟨.face 51,[⟨743,7134,6,false,false,61894⟩]⟩]

theorem match184 : passed cols frame176 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 742 2) :=
  (batch columns_checked frame176_checked match184).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨62415,![1,2,3,4,5,0]⟩,⟨62545,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62687,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61908,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61918,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62675,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61907,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61917,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 19,[⟨744,7137,6,true,true,61917⟩]⟩,
   ⟨.face 49,[⟨745,7140,6,true,true,61917⟩]⟩,
   ⟨.face 58,[⟨746,7143,6,true,true,61917⟩]⟩]

theorem match185 : passed cols frame177 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 744 3) :=
  (batch columns_checked frame177_checked match185).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨62419,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61772,![0,2,3,4,5,1]⟩,⟨62679,![0,2,3,4,5,1]⟩,⟨62691,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61771,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62697,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 25,[⟨747,7146,1,true,true,152⟩]⟩,
   ⟨.face 56,[⟨748,7149,6,false,false,61926⟩]⟩]

theorem match186 : passed cols frame178 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 747 2) :=
  (batch columns_checked frame178_checked match186).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![2,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61786,![0,2,3,4,5,1]⟩,⟨62682,![0,2,3,4,5,1]⟩,⟨62694,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61934,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62551,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61785,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62698,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 56,[⟨749,7152,6,true,true,61933⟩]⟩,
   ⟨.face 57,[⟨750,7155,6,true,true,61933⟩]⟩,
   ⟨.face 63,[⟨751,7158,0,false,false,373⟩]⟩]

theorem match187 : passed cols frame179 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 749 3) :=
  (batch columns_checked frame179_checked match187).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![3,4,5,6,7],
   fun i b => (if b then ![⟨62422,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62699,![0,1,2,3,4,5]⟩,⟨62700,![0,1,2,3,4,5]⟩,⟨62701,![0,1,2,3,4,5]⟩,⟨61938,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62553,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61937,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 63,[⟨752,7165,2,true,true,357⟩]⟩]

theorem match188 : passed cols frame180 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 752 1) :=
  (batch columns_checked frame180_checked match188).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame181 : Frame :=
  ⟨![3,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62702,![0,1,2,3,4,5]⟩,⟨62703,![0,1,2,3,4,5]⟩,⟨62704,![0,1,2,3,4,5]⟩,⟨61940,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61939,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 1,[⟨753,7166,1,false,false,8⟩]⟩]

theorem match189 : passed cols frame181 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 753 1) :=
  (batch columns_checked frame181_checked match189).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![3,4,5,7,11],
   fun i b => (if b then ![⟨62428,![1,2,3,4,5,0]⟩,⟨62555,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62701,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61954,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62629,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62707,![0,1,2,3,5,4]⟩,⟨62708,![0,1,2,3,5,4]⟩,⟨62709,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61953,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 38,[⟨754,7172,2,false,false,493735⟩,⟨755,7173,6,false,false,61954⟩]⟩,
   ⟨.face 39,[⟨756,7179,2,false,false,493743⟩,⟨757,7180,6,false,false,61954⟩]⟩,
   ⟨.face 54,[⟨758,7186,2,false,false,493951⟩]⟩]

theorem match190 : passed cols frame182 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 754 5) :=
  (batch columns_checked frame182_checked match190).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨60957,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62712,![0,1,2,3,5,4]⟩,⟨62713,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61978,![0,1,2,3,4,5]⟩]
        else ![⟨60958,![1,2,3,4,5,0]⟩,⟨62560,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62701,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61977,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups191 : List Group :=
  [⟨.face 51,[⟨759,7189,2,false,true,693⟩,⟨760,7190,6,false,false,61978⟩]⟩,
   ⟨.face 63,[⟨761,7195,2,true,true,357⟩]⟩]

theorem match191 : passed cols frame183 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 759 3) :=
  (batch columns_checked frame183_checked match191).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62714,![0,1,2,3,5,4]⟩,⟨62715,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61986,![0,1,2,3,4,5]⟩]
        else ![⟨62439,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62637,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62704,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61985,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 33,[⟨762,7198,1,false,false,200⟩]⟩,
   ⟨.face 36,[⟨763,7201,6,true,true,61985⟩]⟩,
   ⟨.face 38,[⟨764,7204,1,false,false,218⟩]⟩,
   ⟨.face 53,[⟨765,7207,6,true,true,61985⟩]⟩]

theorem match192 : passed cols frame184 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 762 4) :=
  (batch columns_checked frame184_checked match192).transport (by decide +kernel)

def frame185 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62565,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61995,![0,1,2,3,5,4]⟩,⟨61999,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62004,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62640,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62707,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61996,![0,1,2,3,5,4]⟩,⟨62000,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62003,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame185_checked : validFrame frame185 = true := by decide +kernel

def groups193 : List Group :=
  [⟨.face 37,[⟨766,7210,0,true,true,217⟩]⟩]

theorem match193 : passed cols frame185 groups193 = true := by decide +kernel

theorem cover193 : Covers (List.range' 766 1) :=
  (batch columns_checked frame185_checked match193).transport (by decide +kernel)

def frame186 : Frame :=
  ⟨![3,5,6,7,8],
   fun i b => (if b then ![⟨62444,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62645,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62716,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62717,![0,1,2,3,4,5]⟩,⟨62024,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62570,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62023,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame186_checked : validFrame frame186 = true := by decide +kernel

def groups194 : List Group :=
  [⟨.face 63,[⟨767,7215,4,true,true,287⟩]⟩]

theorem match194 : passed cols frame186 groups194 = true := by decide +kernel

theorem cover194 : Covers (List.range' 767 1) :=
  (batch columns_checked frame186_checked match194).transport (by decide +kernel)

def frame187 : Frame :=
  ⟨![3,5,7,10,11],
   fun i b => (if b then ![⟨62456,![1,2,3,4,5,0]⟩,⟨62580,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62709,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62719,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62655,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62721,![0,1,2,4,5,3]⟩,⟨62059,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62065,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame187_checked : validFrame frame187 = true := by decide +kernel

def groups195 : List Group :=
  [⟨.face 54,[⟨768,7219,2,false,false,522663⟩]⟩]

theorem match195 : passed cols frame187 groups195 = true := by decide +kernel

theorem cover195 : Covers (List.range' 768 1) :=
  (batch columns_checked frame187_checked match195).transport (by decide +kernel)

def frame188 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨62458,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62659,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61968,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62077,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62082,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62584,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61967,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame188_checked : validFrame frame188 = true := by decide +kernel

def groups196 : List Group :=
  [⟨.face 22,[⟨769,7222,5,true,true,138⟩]⟩]

theorem match196 : passed cols frame188 groups196 = true := by decide +kernel

theorem cover196 : Covers (List.range' 769 1) :=
  (batch columns_checked frame188_checked match196).transport (by decide +kernel)

def frame189 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨61047,![1,2,3,4,5,0]⟩,⟨62585,![1,2,3,4,5,0]⟩,⟨61751,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62717,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62084,![0,1,2,3,4,5]⟩]
        else ![⟨61048,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61752,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62722,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame189_checked : validFrame frame189 = true := by decide +kernel

def groups197 : List Group :=
  [⟨.face 35,[⟨770,7225,6,true,true,62083⟩]⟩,
   ⟨.face 63,[⟨771,7228,4,false,false,287⟩]⟩]

theorem match197 : passed cols frame189 groups197 = true := by decide +kernel

theorem cover197 : Covers (List.range' 770 2) :=
  (batch columns_checked frame189_checked match197).transport (by decide +kernel)

def frame190 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨61057,![1,2,3,4,5,0]⟩,⟨61489,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62086,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,3,4,5]⟩]
        else ![⟨61058,![1,2,3,4,5,0]⟩,⟨61490,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62713,![0,2,3,4,5,1]⟩,⟨62719,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame190_checked : validFrame frame190 = true := by decide +kernel

def groups198 : List Group :=
  [⟨.face 19,[⟨772,7231,6,false,false,62092⟩]⟩]

theorem match198 : passed cols frame190 groups198 = true := by decide +kernel

theorem cover198 : Covers (List.range' 772 1) :=
  (batch columns_checked frame190_checked match198).transport (by decide +kernel)

def frame191 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨61069,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62040,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,2,3,4,5]⟩]
        else ![⟨61070,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62662,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62715,![0,2,3,4,5,1]⟩,⟨62039,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62093,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame191_checked : validFrame frame191 = true := by decide +kernel

def groups199 : List Group :=
  [⟨.face 23,[⟨773,7234,1,false,false,128⟩]⟩,
   ⟨.face 33,[⟨774,7239,1,false,false,200⟩]⟩,
   ⟨.face 37,[⟨775,7242,1,false,false,224⟩]⟩,
   ⟨.face 48,[⟨776,7247,6,true,true,62099⟩]⟩,
   ⟨.face 49,[⟨777,7251,2,false,false,532555⟩,⟨778,7252,6,true,true,62099⟩]⟩]

theorem match199 : passed cols frame191 groups199 = true := by decide +kernel

theorem cover199 : Covers (List.range' 773 6) :=
  (batch columns_checked frame191_checked match199).transport (by decide +kernel)

def frame192 : Frame :=
  ⟨![3,7,8,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62588,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62000,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62110,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62664,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61999,![0,2,3,4,5,1]⟩,⟨62721,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62103,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame192_checked : validFrame frame192 = true := by decide +kernel

def groups200 : List Group :=
  [⟨.face 52,[⟨779,7255,6,false,false,62110⟩]⟩]

theorem match200 : passed cols frame192 groups200 = true := by decide +kernel

theorem cover200 : Covers (List.range' 779 1) :=
  (batch columns_checked frame192_checked match200).transport (by decide +kernel)

def frame193 : Frame :=
  ⟨![4,5,6,7,9],
   fun i b => (if b then ![⟨62460,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62724,![0,1,2,3,4,5]⟩,⟨62725,![0,1,2,3,4,5]⟩,⟨62118,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62589,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62699,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame193_checked : validFrame frame193 = true := by decide +kernel

def groups201 : List Group :=
  [⟨.face 63,[⟨780,7260,2,true,true,357⟩]⟩]

theorem match201 : passed cols frame193 groups201 = true := by decide +kernel

theorem cover201 : Covers (List.range' 780 1) :=
  (batch columns_checked frame193_checked match201).transport (by decide +kernel)

def frame194 : Frame :=
  ⟨![4,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62590,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,4,5]⟩]
        else ![⟨62461,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62665,![1,2,3,4,5,0]⟩,⟨62700,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62723,![0,1,2,3,5,4]⟩,⟨62724,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62726,![0,1,2,3,4,5]⟩,⟨62119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame194_checked : validFrame frame194 = true := by decide +kernel

def groups202 : List Group :=
  [⟨.face 31,[⟨781,7264,2,false,false,538395⟩]⟩]

theorem match202 : passed cols frame194 groups202 = true := by decide +kernel

theorem cover202 : Covers (List.range' 781 1) :=
  (batch columns_checked frame194_checked match202).transport (by decide +kernel)

def frame195 : Frame :=
  ⟨![4,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62727,![0,1,2,3,4,5]⟩,⟨62728,![0,1,2,3,4,5]⟩,⟨62124,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62702,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame195_checked : validFrame frame195 = true := by decide +kernel

def groups203 : List Group :=
  [⟨.face 29,[⟨782,7267,6,true,true,62123⟩]⟩]

theorem match203 : passed cols frame195 groups203 = true := by decide +kernel

theorem cover203 : Covers (List.range' 782 1) :=
  (batch columns_checked frame195_checked match203).transport (by decide +kernel)

def frame196 : Frame :=
  ⟨![4,5,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62732,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62140,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62707,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62731,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame196_checked : validFrame frame196 = true := by decide +kernel

def groups204 : List Group :=
  [⟨.face 21,[⟨783,7271,3,false,false,543755⟩]⟩]

theorem match204 : passed cols frame196 groups204 = true := by decide +kernel

theorem cover204 : Covers (List.range' 783 1) :=
  (batch columns_checked frame196_checked match204).transport (by decide +kernel)

def frame197 : Frame :=
  ⟨![4,5,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62669,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62731,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62733,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62144,![0,1,2,3,4,5]⟩]
        else ![⟨62467,![1,2,3,4,5,0]⟩,⟨62594,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62708,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62725,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame197_checked : validFrame frame197 = true := by decide +kernel

def groups205 : List Group :=
  [⟨.face 46,[⟨784,7275,2,true,true,545049⟩]⟩]

theorem match205 : passed cols frame197 groups205 = true := by decide +kernel

theorem cover205 : Covers (List.range' 784 1) :=
  (batch columns_checked frame197_checked match205).transport (by decide +kernel)

def frame198 : Frame :=
  ⟨![4,5,7,10,11],
   fun i b => (if b then ![⟨62468,![1,2,3,4,5,0]⟩,⟨62595,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62726,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62670,![1,2,3,4,5,0]⟩,⟨62709,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62732,![0,1,2,4,5,3]⟩,⟨62733,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame198_checked : validFrame frame198 = true := by decide +kernel

def groups206 : List Group :=
  [⟨.face 54,[⟨785,7282,6,false,false,62146⟩]⟩,
   ⟨.face 55,[⟨786,7288,2,false,false,546091⟩]⟩]

theorem match206 : passed cols frame198 groups206 = true := by decide +kernel

theorem cover206 : Covers (List.range' 785 2) :=
  (batch columns_checked frame198_checked match206).transport (by decide +kernel)

def frame199 : Frame :=
  ⟨![4,5,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62734,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62150,![0,1,2,3,4,5]⟩]
        else ![⟨62470,![1,2,3,4,5,0]⟩,⟨62596,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62710,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62728,![0,1,3,4,5,2]⟩,⟨62731,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame199_checked : validFrame frame199 = true := by decide +kernel

def groups207 : List Group :=
  [⟨.face 9,[⟨787,7293,6,false,false,62150⟩]⟩]

theorem match207 : passed cols frame199 groups207 = true := by decide +kernel

theorem cover207 : Covers (List.range' 787 1) :=
  (batch columns_checked frame199_checked match207).transport (by decide +kernel)

def frame200 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨61139,![1,2,3,4,5,0]⟩,⟨62601,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62712,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62725,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62166,![0,1,2,3,4,5]⟩]
        else ![⟨61140,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62736,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62165,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame200_checked : validFrame frame200 = true := by decide +kernel

def groups208 : List Group :=
  [⟨.face 63,[⟨788,7296,2,false,false,357⟩]⟩]

theorem match208 : passed cols frame200 groups208 = true := by decide +kernel

theorem cover208 : Covers (List.range' 788 1) :=
  (batch columns_checked frame200_checked match208).transport (by decide +kernel)

def frame201 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨62477,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62677,![1,2,3,4,5,0]⟩,⟨62714,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62728,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62737,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62171,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame201_checked : validFrame frame201 = true := by decide +kernel

def groups209 : List Group :=
  [⟨.face 14,[⟨789,7301,1,true,true,74⟩]⟩,
   ⟨.face 15,[⟨790,7304,1,true,true,80⟩]⟩,
   ⟨.face 41,[⟨791,7307,1,true,true,248⟩]⟩,
   ⟨.face 44,[⟨792,7310,6,false,false,62172⟩]⟩,
   ⟨.face 47,[⟨793,7311,6,false,false,62172⟩]⟩,
   ⟨.face 59,[⟨794,7316,1,true,true,344⟩]⟩]

theorem match209 : passed cols frame201 groups209 = true := by decide +kernel

theorem cover209 : Covers (List.range' 789 6) :=
  (batch columns_checked frame201_checked match209).transport (by decide +kernel)

def frame202 : Frame :=
  ⟨![4,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62715,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62737,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,3,4,5]⟩]
        else ![⟨62478,![1,2,3,4,5,0]⟩,⟨62604,![1,2,3,4,5,0]⟩,⟨62678,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62729,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62735,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame202_checked : validFrame frame202 = true := by decide +kernel

def groups210 : List Group :=
  [⟨.face 53,[⟨795,7321,6,true,true,62173⟩]⟩,
   ⟨.face 59,[⟨796,7327,1,false,false,555247⟩]⟩]

theorem match210 : passed cols frame202 groups210 = true := by decide +kernel

theorem cover210 : Covers (List.range' 795 2) :=
  (batch columns_checked frame202_checked match210).transport (by decide +kernel)

def frame203 : Frame :=
  ⟨![5,6,7,8,9],
   fun i b => (if b then ![⟨62482,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62684,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62738,![0,1,2,3,4,5]⟩,⟨62190,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62610,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62716,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame203_checked : validFrame frame203 = true := by decide +kernel

def groups211 : List Group :=
  [⟨.face 63,[⟨797,7330,4,true,true,287⟩]⟩]

theorem match211 : passed cols frame203 groups211 = true := by decide +kernel

theorem cover211 : Covers (List.range' 797 1) :=
  (batch columns_checked frame203_checked match211).transport (by decide +kernel)

def frame204 : Frame :=
  ⟨![5,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62611,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,3,4,5]⟩]
        else ![⟨62483,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62685,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62723,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62739,![0,1,2,3,4,5]⟩,⟨62191,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame204_checked : validFrame frame204 = true := by decide +kernel

def groups212 : List Group :=
  [⟨.face 19,[⟨798,7333,6,true,true,62191⟩]⟩,
   ⟨.face 63,[⟨799,7336,3,false,false,334⟩]⟩]

theorem match212 : passed cols frame204 groups212 = true := by decide +kernel

theorem cover212 : Covers (List.range' 798 2) :=
  (batch columns_checked frame204_checked match212).transport (by decide +kernel)

def frame205 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨62484,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62025,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62740,![0,1,2,3,4,5]⟩,⟨62196,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62612,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62026,![1,2,3,4,5,0]⟩,⟨62724,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62195,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame205_checked : validFrame frame205 = true := by decide +kernel

def groups213 : List Group :=
  [⟨.face 63,[⟨800,7339,2,true,true,357⟩]⟩]

theorem match213 : passed cols frame205 groups213 = true := by decide +kernel

theorem cover213 : Covers (List.range' 800 1) :=
  (batch columns_checked frame205_checked match213).transport (by decide +kernel)

def frame206 : Frame :=
  ⟨![5,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62033,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,4,5]⟩,⟨62204,![0,1,2,3,4,5]⟩]
        else ![⟨62487,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62688,![1,2,3,4,5,0]⟩,⟨62034,![1,2,3,4,5,0]⟩,⟨62727,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨62203,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame206_checked : validFrame frame206 = true := by decide +kernel

def groups214 : List Group :=
  [⟨.face 24,[⟨801,7344,1,false,false,146⟩]⟩,
   ⟨.face 25,[⟨802,7347,1,false,false,152⟩]⟩,
   ⟨.face 28,[⟨803,7350,1,false,false,170⟩]⟩,
   ⟨.face 31,[⟨804,7351,6,true,true,62203⟩]⟩]

theorem match214 : passed cols frame206 groups214 = true := by decide +kernel

theorem cover214 : Covers (List.range' 801 4) :=
  (batch columns_checked frame206_checked match214).transport (by decide +kernel)

def frame207 : Frame :=
  ⟨![5,6,8,10,11],
   fun i b => (if b then ![⟨62489,![1,2,3,4,5,0]⟩,⟨62616,![1,2,3,4,5,0]⟩,⟨62690,![1,2,3,4,5,0]⟩,⟨62039,![1,2,3,4,5,0]⟩,⟨62729,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62739,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62202,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62040,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame207_checked : validFrame frame207 = true := by decide +kernel

def groups215 : List Group :=
  [⟨.face 53,[⟨805,7355,3,false,false,566315⟩]⟩]

theorem match215 : passed cols frame207 groups215 = true := by decide +kernel

theorem cover215 : Covers (List.range' 805 1) :=
  (batch columns_checked frame207_checked match215).transport (by decide +kernel)

def frame208 : Frame :=
  ⟨![5,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62693,![1,2,3,4,5,0]⟩,⟨62721,![1,2,3,4,5,0]⟩,⟨62732,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62741,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,3,4,5]⟩]
        else ![⟨62492,![1,2,3,4,5,0]⟩,⟨62619,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62739,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62215,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame208_checked : validFrame frame208 = true := by decide +kernel

def groups216 : List Group :=
  [⟨.face 55,[⟨806,7359,3,true,true,569153⟩]⟩]

theorem match216 : passed cols frame208 groups216 = true := by decide +kernel

theorem cover216 : Covers (List.range' 806 1) :=
  (batch columns_checked frame208_checked match216).transport (by decide +kernel)

def frame209 : Frame :=
  ⟨![5,7,9,10,11],
   fun i b => (if b then ![⟨62493,![1,2,3,4,5,0]⟩,⟨62620,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62059,![1,2,3,4,5,0]⟩,⟨62733,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62740,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62694,![1,2,3,4,5,0]⟩,⟨62060,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62741,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame209_checked : validFrame frame209 = true := by decide +kernel

def groups217 : List Group :=
  [⟨.face 26,[⟨807,7364,6,true,true,62217⟩]⟩,
   ⟨.face 58,[⟨808,7369,6,true,true,62217⟩]⟩]

theorem match217 : passed cols frame209 groups217 = true := by decide +kernel

theorem cover217 : Covers (List.range' 807 2) :=
  (batch columns_checked frame209_checked match217).transport (by decide +kernel)

def frame210 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨61227,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61903,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62224,![0,1,2,3,4,5]⟩]
        else ![⟨61228,![1,2,3,4,5,0]⟩,⟨62623,![1,2,3,4,5,0]⟩,⟨61904,![1,2,3,4,5,0]⟩,⟨62722,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62738,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame210_checked : validFrame frame210 = true := by decide +kernel

def groups218 : List Group :=
  [⟨.face 62,[⟨809,7372,6,false,false,62224⟩]⟩]

theorem match218 : passed cols frame210 groups218 = true := by decide +kernel

theorem cover218 : Covers (List.range' 809 1) :=
  (batch columns_checked frame210_checked match218).transport (by decide +kernel)

def frame211 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨61231,![1,2,3,4,5,0]⟩,⟨62624,![1,2,3,4,5,0]⟩,⟨61907,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62739,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,3,4,5]⟩]
        else ![⟨61232,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61908,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62735,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame211_checked : validFrame frame211 = true := by decide +kernel

def groups219 : List Group :=
  [⟨.face 51,[⟨810,7375,6,true,true,62225⟩]⟩,
   ⟨.face 59,[⟨811,7377,2,true,true,572945⟩]⟩,
   ⟨.face 62,[⟨812,7380,6,true,true,62225⟩]⟩]

theorem match219 : passed cols frame211 groups219 = true := by decide +kernel

theorem cover219 : Covers (List.range' 810 3) :=
  (batch columns_checked frame211_checked match219).transport (by decide +kernel)

def frame212 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨61245,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62201,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,3,4,5]⟩]
        else ![⟨61246,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62697,![1,2,3,4,5,0]⟩,⟨62094,![1,2,3,4,5,0]⟩,⟨62737,![1,2,3,4,5,0]⟩,⟨62202,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62229,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame212_checked : validFrame frame212 = true := by decide +kernel

def groups220 : List Group :=
  [⟨.face 57,[⟨813,7383,6,true,true,62229⟩]⟩]

theorem match220 : passed cols frame212 groups220 = true := by decide +kernel

theorem cover220 : Covers (List.range' 813 1) :=
  (batch columns_checked frame212_checked match220).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover189, ``cover190, ``cover191, ``cover192, ``cover193, ``cover194, ``cover195, ``cover196, ``cover197, ``cover198, ``cover199, ``cover200, ``cover201, ``cover202, ``cover203, ``cover204, ``cover205, ``cover206, ``cover207, ``cover208, ``cover209, ``cover210, ``cover211, ``cover212, ``cover213, ``cover214, ``cover215, ``cover216, ``cover217, ``cover218, ``cover219, ``cover220] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section SumComplete1745
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1745_00
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1745_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1745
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
  (Covers.append (Covers.append cover216 (Covers.append cover217 cover218)) (Covers.append cover219 (Covers.append cover220 cover221)))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered (Covers.append packet3_covered packet4_covered))) (Covers.append (Covers.append packet5_covered packet6_covered) (Covers.append packet7_covered (Covers.append packet8_covered packet9_covered))))

theorem complete : Covers (List.range 818) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1745

-- cert38 section MultiArith1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1745

/-! Interpret the four determinant blocks of the point 1745 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1745 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1745.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1745.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1745.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1745.bindings base B r
  have low' : Trace414.Low (MinorProducts1745.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1745.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1745.truth base B r,MinorProducts1745.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1745.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1745.sound prod
    (SumBatch1745.all SumBatch1745.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section MultiEnd1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1745

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1745
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x1eacb0524,0x140400500) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1745

-- cert38 section Point1745Section
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1745Keys
-- cert38 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1745

/-! Qualitative permanence for all 10 signed applications of point 1745.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1745Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1745Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1745.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem ten :
    keys.length = 10 ∧ keys.Nodup ∧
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
      (fun _ _ => Or.inr rfl) cycles MultiTrace1745.required _ h)

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``ten, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1745Section

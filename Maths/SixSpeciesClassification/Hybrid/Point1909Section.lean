import Maths.SixSpeciesClassification.Hybrid.DualRefute1909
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

-- cert35 section MultiRefute1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1909 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section MultiPrefix1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4480
def cramer : Clauses := (raw.drop 4480).take 207
def walls : Clauses := (raw.drop 4687).take 131
def columns : Clauses := (raw.drop 4818).take 133
def incidence : Clauses := (raw.drop 4951).take 2012
def gains : Clauses := (raw.drop 6963).take 804
def ordered : Clauses := (raw.drop 7767).take 178
def connected : Clauses := (raw.drop 7945).take 1351
def saturation : Clauses := (raw.drop 9296).take 143
def portfolios : Clauses := raw.drop 9439
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9440 ∧
    weak.length = 4480 ∧
    cramer.length = 207 ∧
    walls.length = 131 ∧
    columns.length = 133 ∧
    incidence.length = 2012 ∧
    gains.length = 804 ∧
    ordered.length = 178 ∧
    connected.length = 1351 ∧
    saturation.length = 143 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9440 := by decide +kernel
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
  refine join 4480 h0 ?_
  refine join 207 h1 ?_
  rw [List.drop_drop]
  refine join 131 h2 ?_
  rw [List.drop_drop]
  refine join 133 h3 ?_
  rw [List.drop_drop]
  refine join 2012 h4 ?_
  rw [List.drop_drop]
  refine join 804 h5 ?_
  rw [List.drop_drop]
  refine join 178 h6 ?_
  rw [List.drop_drop]
  refine join 1351 h7 ?_
  rw [List.drop_drop]
  refine join 143 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section MultiGraph1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1909.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section MultiPortfolio1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1909 excludes subsets of the given
8-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1909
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioDualResident.group .p1909))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioDualResident.key .p1909) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioDualResident.not_saturated .p1909 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioDualResident.key .p1909) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioDualResident.key .p1909) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1909

-- cert35 section MultiTrace1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1909

/-! One group of 8 faces at point 1909. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62544,519209,567092,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 2702,5222,7742,10262,11542,11582,2782,5302,7822,10342,12862,15382,11622,16662,3242,5762,8282,10802,13322,15842,18362,41042,
    43562,3282,5802,8322,10842,13362,15882,18402,41082,43602,12142,17182,46162,48682,3342,5862,10902,41142,43662,51222,3362,5882,
    8402,10922,13442,15962,18482,41162,43682,51242,3402,5922,8442,10962,13482,16002,18522,41202,51282,3642,6162,8682,11202,13722,
    16242,18762,41442,43962,51522,183,1443,2703,3963,5223,6483,7743,9003,10263,12783,14043,15303,334084,334085,334086,254704,254705,
    254706,175324,175325,175326,95944,95945,95946,16564,17823,19083,20343,21603,22863,24123,25383,26643,27903,29163,30423,31683,32943,34203,
    35463,36723,37983,39243,40503,41763,43023,44283,45543,46803,48063,49323,50583,51843,53103,54363,55623,56883,58143,59403,60663,61923,
    63183,64443,65703,66963,68223,69483,70743,72003,73263,74523,75783,77043,78303,189,263,1523,2783,4043,5303,6563,7823,9083,
    10343,11603,12863,14123,15383,17903,19163,20423,21683,22943,24203,25463,26723,27983,29243,30503,31763,33023,34283,35543,36803,38063,
    39323,40583,41843,43103,44363,45623,363144,363145,363146,283764,283765,283766,204384,204385,204386,125004,46883,48143,49403,50663,51923,53183,
    54443,55703,373224,373225,373226,293844,293845,293846,214464,214465,214466,135084,135085,135086,55704,56963,58223,59483,60743,62003,63263,64523,
    65783,67043,68303,69563,70823,72083,73343,74603,75863,77123,78383,269,723,1983,3243,4503,5763,7023,8283,9543,10803,12063,
    13323,14583,15843,17103,18363,19623,20883,22143,23403,24663,25923,27183,28443,29703,30963,32223,33483,34743,36003,37263,38523,39783,
    41043,42303,43563,44823,47343,366124,366125,366126,286744,286745,286746,207364,207365,207366,127984,127985,127986,48604,48605,48608,49863,51123,
    52383,53643,54903,56163,57423,58683,59943,61203,62463,63723,64983,66243,67503,68763,70023,71283,72543,73803,75063,76323,77583,78843,
    729,763,2023,3283,4543,5803,7063,8323,9583,10843,12103,13363,14623,15883,17143,18403,19663,20923,22183,23443,24703,25963,
    27223,28483,29743,31003,32263,33523,34783,36043,37303,38563,39823,41083,42343,43603,44863,46123,47383,49903,51163,52423,371204,371205,
    371206,291824,291825,291826,212444,212445,212446,133064,133065,133066,53684,53685,53687,54943,56203,57463,58723,59983,61243,62503,63763,65023,
    66283,67543,68803,70063,71323,72583,73843,75103,76363,77623,78883,769,823,2083,3343,4603,5863,7123,8383,9643,10903,12163,
    13423,14683,15943,17203,18463,19723,20983,22243,23503,24763,26023,27283,28543,29803,31063,32323,33583,34843,36103,37363,38623,39883,
    41143,42403,43663,44923,46183,363704,363705,363706,284324,284325,284326,204944,204945,204946,125564,47443,48703,49963,51223,53743,55003,56263,
    373784,373785,373786,294404,294405,294406,215024,215025,215026,135644,135645,135646,56264,57523,58783,60043,61303,62563,63823,65083,66343,67603,
    68863,70123,71383,72643,73903,75163,76423,77683,78943,829,843,2103,3363,4623,5883,7143,8403,9663,10923,12183,13443,14703,
    15963,17223,18483,19743,21003,22263,23523,24783,26043,27303,28563,29823,31083,32343,33603,34863,36123,37383,38643,39903,41163,42423,
    43683,44943,46203,47463,48723,49983,51243,52503,55023,56283,57543,58803,60063,61323,62583,63843,65103,66363,67623,68883,70143,388924,
    388925,388926,309544,309545,309546,230164,230165,230166,150784,150785,150786,71404,71405,71406,71407,71408,72663,73923,75183,76443,77703,78963,
    849,883,2143,3403,4663,5923,7183,8443,9703,10963,12223,13483,14743,16003,17263,18523,19783,21043,22303,23563,24823,26083,
    27343,28603,29863,31123,32383,33643,34903,36163,37423,38683,39943,41203,42463,43723,44983,46243,47503,48763,50023,51283,52543,371324,
    371325,371326,291944,291945,291946,212564,212565,212566,133184,133185,133186,53804,53805,53808,55063,57583,58843,60103,61363,62623,63883,65143,
    66403,67663,68923,70183,71443,72703,73963,75223,76483,77743,79003,889,1123,2383,3643,4903,6163,7423,8683,9943,11203,12463,
    329984,329985,329986,250604,250605,250606,171224,171225,171226,91844,91845,91846,12464,12466,12467,13723,14983,16243,17503,18763,20023,21283,
    22543,23803,25063,26323,27583,28843,30103,31363,32623,33883,35143,36403,37663,38923,40183,41443,42703,43963,45223,46483,47743,49003,
    50263,51523,52783,370304,370305,370306,290924,290925,290926,211544,211545,211546,132164,132165,132166,52784,52786,52787,54043,55303,56563,57823,
    59083,60343,61603,62863,64123,65383,66643,67903,69163,70423,72943,74203,75463,76723,77983,79243,1129,53,1313,3833,5093,6353,
    7613,8873,10133,11393,12653,13913,15173,16433,17693,18953,20213,21473,22733,23993,25253,26513,27773,29033,30293,31553,32813,34073,
    35333,36593,37853,39113,40373,41633,42893,44153,45413,46673,47933,49193,50453,51713,52973,54233,55493,56753,58013,59273,60533,61793,
    63053,64313,65573,66833,68093,69353,70613,71873,73133,74393,75653,76913,78173,59,93,1353,2613,3873,6393,7653,8913,10173,
    11433,12693,13953,15213,16473,17733,18993,20253,21513,22773,24033,25293,26553,27813,29073,30333,31593,32853,34113,35373,36633,37893,
    39153,40413,41673,42933,44193,45453,46713,47973,49233,50493,51753,53013,54273,55533,56793,58053,59313,60573,61833,63093,64353,65613,
    66873,68133,69393,70653,71913,73173,74433,75693,76953,78213,99,133,1393,2653,3913,5173,6433,8953,10213,11473,12733,13993,
    15253,16513,17773,19033,20293,21553,22813,24073,25333,26593,27853,29113,30373,31633,32893,34153,35413,36673,37933,39193,40453,41713,
    42973,44233,45493,46753,48013,49273,50533,51793,53053,54313,55573,56833,58093,59353,60613,61873,63133,64393,65653,66913,68173,69433,
    70693,71953,73213,74473,75733,76993,78253,139,173,1433,2693,3953,5213,6473,7733,8993,11513,12773,14033,15293,16553,17813,
    19073,20333,21593,22853,24113,25373,26633,27893,29153,30413,31673,32933,34193,35453,36713,37973,39233,40493,41753,43013,44273,45533,
    46793,48053,49313,50573,51833,53093,54353,55613,56873,58133,59393,60653,61913,63173,64433,65693,66953,68213,69473,70733,71993,73253,
    74513,75773,77033,78293,179,213,1473,2733,3993,5253,6513,7773,9033,10293,11553,14073,15333,16593,17853,19113,20373,21633,
    22893,24153,25413,26673,27933,29193,30453,31713,32973,34233,35493,36753,38013,39273,40533,41793,43053,44313,45573,46833,48093,49353,
    50613,51873,53133,54393,55653,56913,58173,59433,60693,61953,63213,64473,65733,66993,68253,69513,70773,72033,73293,74553,75813,77073,
    78333,219,253,1513,2773,4033,5293,6553,7813,9073,10333,11593,12853,14113,16633,17893,19153,20413,21673,22933,24193,25453,
    26713,27973,29233,30493,31753,33013,34273,35533,36793,38053,39313,40573,41833,43093,44353,45613,46873,48133,49393,50653,51913,53173,
    54433,55693,56953,58213,59473,60733,61993,63253,64513,65773,67033,68293,69553,70813,72073,73333,74593,75853,77113,78373,259,293,
    1553,2813,4073,5333,6593,7853,9113,10373,11633,12893,14153,15413,16673,19193,20453,21713,22973,24233,25493,26753,28013,29273,
    30533,31793,33053,34313,35573,36833,38093,39353,40613,41873,43133,44393,45653,46913,48173,49433,50693,51953,53213,54473,55733,56993,
    58253,59513,60773,62033,63293,64553,65813,67073,68333,69593,70853,72113,73373,74633,75893,77153,78413,299,653,1913,3173,4433,
    5693,6953,8213,9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,
    33413,34673,35933,37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,
    62393,63653,64913,66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,78773,659,693,1953,3213,4473,5733,6993,8253,
    9513,10773,12033,13293,14553,15813,17073,18333,19593,20853,22113,23373,24633,25893,27153,28413,29673,30933,32193,33453,34713,35973,
    37233,38493,39753,41013,42273,44793,46053,47313,48573,49833,51093,52353,53613,54873,56133,57393,58653,59913,61173,62433,63693,64953,
    66213,67473,68733,69993,71253,72513,73773,75033,76293,77553,78813,699,813,2073,3333,4593,5853,7113,8373,9633,10893,12153,
    13413,14673,15933,17193,18453,19713,20973,22233,23493,24753,26013,27273,28533,29793,31053,32313,33573,34833,36093,37353,38613,39873,
    41133,42393,43653,44913,46173,47433,48693,49953,52473,53733,54993,56253,57513,58773,60033,61293,62553,63813,65073,66333,67593,68853,
    70113,71373,72633,73893,75153,76413,77673,78933,819 ]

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

theorem portfolio_checked : MultiPortfolio1909.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x7ab8e2208,0x3aa080008) t arithmetic) :
    WallInput.Required (0x7ab8e2208,0x3aa080008) :=
  MultiPortfolio1909.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section MultiCramer1909
-- Generated by generate.py from the portfolio core at 1909 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1909
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x7ab8e2208,0x3aa080008)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x92bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92abc2490509923c3148957891cca04825e7915d0f47b65692a32d48fc7492339c488ce391c40b481d5291547a47adc1929a9848f3df922b0748844e91bb764814bd90dc5447359b906cc346c60a92920348eb4a922272487bb98c781542d15c91b2e1480c28914350479c9790d3bf472d0690642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c480393913abb4794028fec0846454f8f7c7745d5be
          else
            0x924618489f5f8c9bbb42f50291d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a892a47f48fdc69234ee488e3591c55d481ea49155cc47af13929bea48f531922c594885a091bcc848160f914d3747a67e90dda64736ed906e1546c75c92c62a491f7192bd954916dc924e0448a74b92b500490e4792456f489eb691d5de482f25929b4148f488922bb04884f7914c8e47a5d59292ac48ebf392231b487c6291b38a480cd19143f9479d408ff546464e8d92c581491ec8
        else
          if p < 3 then
            0x92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a91d8824831c992c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c489773915f0a47b85192a52848fe6f923597488ede91567547afbc92c6d349201a92be3e491785924ead48a7f492b5a9490ef0
          else
            0x8c820942db5091bcd548161c8c1278426bbf86681b3cc162914d4447a68b90ddb34736fa906e2246c76992c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec38c9b1f42f46691d5eb482f3292ac784905bf923ce748962e91cd5648269d915dc547b70c929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a4736519292b948ec00922328487c6f8c78cb42d21291b397480cde914406479d4d8b99a941f2f085ef4c3c489390d475472dbc8ff553464e9a
      else
        if p < 6 then
          if p < 5 then
            0x92a53548fe7c9235a4488eeb91c613481f5a91568247afc990e6f147403892c6e049202792be4b491792924eba48a8018ca45d42fda492b5b6490efd924625489f6c8c9bc842f50f91d694482fdb8c2c3742857e8681da3cdb2192ad21490668923d904896d78c933342ec7a91cdff482746915e6e47b7b58bb411420d588609b43c62fb92a48c48fdd39234fb488e428c8a9e42e3e591c56a481eb19155d947af208bab7c4204c386011f3c5a6690e648473f8f929bf748f53e922c664885ad
          else
            0x92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a1678c9dc342f70a91d88f4831d692c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be8c9d1a42f66191d7e648312d92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa8ca50642fe4d92b65f490fa69246ce48a01591d73d48308492adca490711923e3948978091cea84827ef915f1747b85e
        else
          if p < 7 then
            0x92c05349199a9250c248aa0992b7be49110592482d48a17491d89c4831e392c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d915f2447b86b92c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f798c9bd542f51c91d6a1482fe892ad2e490675923d9d4896e491ce0c482753915e7b47b7c2929c0448f54b922c734885ba91bce2481629914d5147a69890ddc047370792ca2d49237492c9844922cb
          else
            0x92b72249106992479148a0d88c9d3442f67b91d80048314792ae8d4907d4923efc48984391cf6b4828b2915fda47b92192c7a34920ea92bf0e491855924f7d48a8c48ca52042fe6792b679490fc09246e848a02f8c9c8b42f5d291d75748309e8c2cfa42864186829d3cdbe492ade449072b923e5348979a91cec2482809915f3147b87892a54f48fe969235be488f0591c62d481f7491569c47afe390e70b47405292ca3a49238192c9914922d892c0fc491a4392516b48aab292c8e849222f
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92518548aacc8ca72843006f92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d48315492ae9a4907e1923f09489850915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf8ca71b43006292c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a1818c9ddd42f72491d8a94831f092c84c49219392bfb74918fe92502648a96d
          else
            0x92a3e448fd2b923453488d9a91c4c2481e0991553147ae78929b4f48f496922bbe48850591bc2d481574906d7a46c6c19292ba48ec01922329487c7091b398480cdf914407479d4e9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d
        else
          if p < 11 then
            0x91c614481f5b90e6f247403992c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe924626489f6d91d695482fdc8681db3cdb2292ad22490669923d914896d891ce00482747915e6f47b7b692a48d48fdd49234fc488e438c8a9f42e3e691c56b481eb29155da47af2190e649473f90929bf848f53f922c674885ae91bcd648161d86681c3cc16390ddb44736fb906e2346c76a92c638491f7f92bda34916ea924e1248a75992b50e490e5592457d489ec491d5ec482f33
          else
            0x914d5247a699906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd92b7b24910f992482148a16891d8904831d792c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92ae744907bb923ee348982a91cf52482899915fc147b90892c78a4920d192bef549183c924f6448a8ab8ca50742fe4e92adcb490712923e3a48978191cea94827f092a53648fe7d9235a5488eec
      else
        if p < 14 then
          if p < 13 then
            0x92ca3b49238292c9924922d992c0fd491a4492516c48aab392c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b92c7974920de92bf02491849924f7148a8b892b66d490fb49246dc48a02391d74b48309292a54348fe8a9235b2488ef991569047afd792c6ee49203592be594917a0924ec848a80f92b5c4490f0b924633489f7a91d6a2482fe992a49a48fde1923509488e5091c578481ebf9155e747af2e929c0548f54c922c744885bb91bce348162a
          else
            0x9250d048aa1792b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d98c9d3542f67c91d80148314892ae8e4907d5923efd48984491cf6c4828b3915fdb47b92292c7a44920eb92bf0f491856924f7e48a8c58ca52142fe6892b67a490fc19246e948a03091d75848309f86829e3cdbe592ade549072c923e5448979b91cec348280a915f3247b87992a55048fe979235bf488f0691c62e481f7591569d47afe490e70c474053
        else
          if p < 15 then
            0x92c07b4919c29250ea48aa3192b7e649112d92485548a19c91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a92c06e4919b59250dd48aa2492b7d949112092484848a18f91d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a489851915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c8f649223d92c0614919a8
          else
            0x91d6a3482fea8c2c4642858d8681e93cdb3092ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde292350a488e518c8aad42e3f491c579481ec09155e847af2f8bab8b4204d286012e3c5a7590e657473f9e929c0648f54d922c754885bc91bce448162b86682a3cc171914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae792ca624923a992c9b949230092c124491a6b92519348aada92c910492257
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92bfac4918f392501b48a96292b71749105e92478648a0cd8c9d2942f67091d7f548313c92ae824907c9923ef148983891cf604828a7915fcf47b91692c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a02491d74c48309392add9490720923e4848978f91ceb74827fe92a54448fe8b9235b3488efa91c622481f6991569147afd890e70047404792c6ef49203692be5a4917a1924ec948a8108ca46c42fdb392b5c5490f0c924634489f7b8c9bd742f51e
          else
            0x92bf10491857924f7f48a8c68ca52242fe6992b67b490fc29246ea48a03191d7594830a086829f3cdbe692ade649072d923e5548979c91cec448280b867a0a3cd351915f3347b87a92a55148fe989235c0488f078c8b6342e4aa91c62f481f768c1bd24275198671753ccabc91569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b92b7c049110792482f48a17691d89e4831e592c841492188
        else
          if p < 19 then
            0x92c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a1838c9ddf42f72691d8ab4831f28c2e4e4287958683f13cdd3892c84e49219592bfb949190092502848a96f8ca5cb42ff1292b72449106b92479348a0da8c9d3642f67d91d8024831498c2da54286ec8683483cdc8f92ae8f4907d6923efe4898458c94a142ede891cf6d4828b4915fdc47b9238bb57f420ec6860b223c646992c7a54920ec
          else
            0x8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d8c9df942f74091d8c548320c92ca5649239d92c9ad4922f492c118491a5f92518748aace8ca72a43007192c90449224b92c06f4919b69250de48aa258ca68142ffc892b7da49112192484948a19091d8b84831ff92c85b4921a292bfc649190d92503548a97c8ca5d842ff1f92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c1915fe947b93092ca49492390
      else
        if p < 22 then
          if p < 21 then
            0x91d80348314a92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c78ca52342fe6a92b67c490fc39246eb48a03291d75a4830a18682a03cdbe792ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f0891c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb
          else
            0x92c90549224c92c0704919b79250df48aa2692b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e891d81048315792ae9d4907e4923f0c489853915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa1992b7ce49111592483d48a18491d8ac4831f392c84f49219692bfba49190192502948a97092b72549106c92479448a0db8c9d3742f67e
        else
          if p < 23 then
            0x92503748a97e8ca5da42ff2192b73349107a9247a248a0e98c9d4542f68c91d8114831588c2db44286fb8683573cdc9e92ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae992ca644923ab92c9bb49230292c126491a6d92519548aadc92c91249225992c07d4919c49250ec48aa3392b7e849112f92485748a19e91d8c648320d92ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b430072
          else
            0x92ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd8ca73943008092c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f8c9dfb42f74291d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad08ca72c43007392c90649224d92c0714919b89250e048aa278ca68342ffca92b7dc49112392484b48a19291d8ba4832018684003cdd4792c85d4921a492bfc849190f
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x8ab9d1850f7435be5e30140140a3873af92a73a0cc244fb68bffef3caed98b905e3c3f48409af23a81047e7d6078d30392ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c6
          else
            0x42861a42ed16420df4860a508c8b3a8bac183c5b0242fd973cdb148c9326427cdc420d4b3c62ee805f4a42e3d88c1b008bab6f86011236affc8c81fc8c126b41fc213c51c4418c90308d798ac3b879c4a18ca3a74284c886812442da9a41fb788c78be4262743c48868044e28a4ae942f3b042841f86807b8c91d4427b8a8677e6420bf986085542e2868c19ae3cc8988baa1d3c59078c80aa8c1119418b3e85879a8ac2663b7150865e278b98f385ee968044394182a93bd84c7fd4a87a2a4b
        else
          if p < 27 then
            0x8c93dc8c244b420e01860a5d42e48e4274fd8671598bac253c5b0f4195db859237867945805f574274543cc9f736b0094195323bead57fe7317a3cd441fc2e3c51d136a7748b33568588f9308d86411d0c3b72af35c85279c4ae2a739842fcfb4284d58681318c22f93cd1e38bb3683c62528c81608c11cf3cc0b941fb8585f7e18b32ad8c093a865edd8044ef857fbb362ea530844840a43d3af9e0354f83794bdf42ff9242f6fd8c2e253cdd0f8ca5a28c9d0d4286c386831f8ca4f942f5ab
          else
            0x8ca5d642f6884286f78683538c94ac8bb58a3c64748ca6728683ef42ff104286ea3cdc8d42ede68c250e8bb57d860b2036ba0a8c93f68c2465420e1b3c63be42e4a84275178bac3f8601e28057854195f53096de8ca70e42ffac8c2e3f3cdd2942fe5a8c9c7e8c2ced3cdbd742ed30420e0e8ca46a8c2c448681e78c9340427cf63c6308805f6442db5d426bcc8ba2f485f897804e3a418caa8c2e323cdd1c42fef64286d086832c42edcc8c24f43cd3de8bb5633c644d42f5b8428627868283
      else
        if p < 30 then
          if p < 29 then
            0x8c9486427e3c867a98420eab860b078c93dd8c244c3cd33642e48f4274fe8b3c953beb7f42f51042857f8c93348c23a38679468609b5805f583cc9f84204c43c5a6736b00a8b3bec85918f36407930961c8c820a8c12798588fa7fde9d411d0d3b72b0741a5242fcfc42f4674284d68681324273ac86700842041b8600778c81618c11d03cc0ba411c648c78cc8c093b865ede85ef4d8044f03b69727f65ce79bb713af9e1354f848ca73542ffd342f73e8c2e663cdd5042ffc68c9dea8c2e59
          else
            0x86840a42ffc78c9deb8c2e5a3cdd448ca5d742f6894286f842edf4420ed2860b2e8ca6738c9dde8c2e4d8683f042ff113cdc8e8c94a0427e56420ec53c64688060c48c9c8c8c2cfb8c93f78c24663c63bf36b96242e4a94275188bac408601e38b3caf7a3d988ca70f8ca5bd4286de86833a42fe5b8c9c7f8c2cee3cdbd88c8b558bac338ca46b8c9bd68c2c458681e842e3f38c1b1b86012d36b01742db5e426bcd85f898804e3b8ac3d38ca6598c9dc48c2e333cdd1d42f6624286d186832d
        else
          if p < 31 then
            0x420ed3860b2f867ab38060c58c9c8d8c2cfc42ed3f427dae3c63c036b9638bac418601e48057874195f73beb9a7a3d9942ffae42f7194287888683e442ff054286df86833b8c25033cd3ed8bb5723c645c8c9c808c2cef3cdbd942ed32427da18679fd42e49d42750c8671688bac343c5b1e4195ea42ec89427cf83cd29b3c630a36b8ad4274633cca0636b0183beae47fe7407a3ce38c82188c128785f899804e3c3be24f3637f2411d1b3b72be35c86179c4bd43008a8ca68d8c9df84287ae
          else
            0x8ca69142f7434287b242ffd73cdd548c9dee8c2e5d8c94b08c251f420ed53c647843008c43007f8ca68f4287b086840c42ffc98c9ded8c2e5c3cdd4642ff208c9d448c2db33cdc9d42edf6420ed48ca6758c9de08c2e4f8683f28ca5cc8c2da68683498c94a2427e583c646a8060c642f5d54286448c93f98c24683c63c136b9648c8b648c1bd34205893c5b2c36b0cf8b3cb14287af86840b8c9dec8c2e5b3cdd4542f68a4286f98683558c94ae8c251d

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62543 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62543 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1909

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1909 (table)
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

theorem cramer_checked : cramer.length = 207 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section WallGroup1909
-- Generated by generate.py from 1909 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1909

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1909
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1909 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4688 through 4717.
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
   ⟨39,[(872,false),(60504,false)]⟩,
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

-- Optional core positions 4718 through 4728.
def bundle1 : Bundle :=
  ⟨(![0,1,2,3,10],false,5), ⟨60509,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,5,4]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨17,[(850,false),(60509,false)]⟩,
   ⟨18,[(851,false),(60509,false)]⟩,
   ⟨19,[(852,false),(60509,false)]⟩,
   ⟨20,[(853,false),(60509,false)]⟩,
   ⟨22,[(855,false),(60509,false)]⟩,
   ⟨24,[(857,false),(60509,false)]⟩,
   ⟨25,[(858,false),(60509,false)]⟩,
   ⟨26,[(859,false),(60509,false)]⟩,
   ⟨27,[(860,false),(60509,false)]⟩,
   ⟨29,[(862,false),(60509,false)]⟩,
   ⟨30,[(863,false),(60509,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4729 through 4729.
def bundle2 : Bundle :=
  ⟨(![0,1,3,4,11],true,2), ⟨60576,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨56,[(889,false),(60576,false),(62131,true)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4730 through 4730.
def bundle3 : Bundle :=
  ⟨(![0,1,3,5,8],true,4), ⟨60578,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨43,[(876,false),(60578,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4731 through 4733.
def bundle4 : Bundle :=
  ⟨(![0,3,4,7,11],true,2), ⟨60906,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨42,[(875,false),(60906,false),(62250,true)]⟩,
   ⟨43,[(876,false),(60906,false),(62250,true)]⟩,
   ⟨56,[(889,false),(60906,false),(62250,true)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4734 through 4735.
def bundle5 : Bundle :=
  ⟨(![0,3,4,9,11],true,2), ⟨60918,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62184,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62131,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨43,[(876,false),(60918,false),(62184,false)]⟩,
   ⟨58,[(891,false),(60918,false),(62184,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4736 through 4736.
def bundle6 : Bundle :=
  ⟨(![0,4,5,7,9],true,2), ⟨60972,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,2,3,4,5]⟩]⟩

def rows6 : List Row :=
  [⟨42,[(875,false),(60972,false),(62274,true)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4737 through 4740.
def bundle7 : Bundle :=
  ⟨(![0,4,7,9,11],true,2), ⟨61030,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62250,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62274,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨42,[(875,false),(61030,false)]⟩,
   ⟨43,[(876,false),(61030,false)]⟩,
   ⟨58,[(891,false),(61030,false)]⟩,
   ⟨59,[(892,false),(61030,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4741 through 4770.
def bundle8 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61114,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨2,[(835,false),(61114,false)]⟩,
   ⟨4,[(837,false),(61114,false)]⟩,
   ⟨6,[(839,false),(61114,false)]⟩,
   ⟨8,[(841,false),(61114,false)]⟩,
   ⟨10,[(843,false),(61114,false)]⟩,
   ⟨12,[(845,false),(61114,false)]⟩,
   ⟨14,[(847,false),(61114,false)]⟩,
   ⟨16,[(849,false),(61114,false)]⟩,
   ⟨18,[(851,false),(61114,false)]⟩,
   ⟨20,[(853,false),(61114,false)]⟩,
   ⟨22,[(855,false),(61114,false)]⟩,
   ⟨24,[(857,false),(61114,false)]⟩,
   ⟨26,[(859,false),(61114,false)]⟩,
   ⟨28,[(861,false),(61114,false)]⟩,
   ⟨30,[(863,false),(61114,false)]⟩,
   ⟨32,[(865,false),(61114,false)]⟩,
   ⟨34,[(867,false),(61114,false)]⟩,
   ⟨36,[(869,false),(61114,false)]⟩,
   ⟨38,[(871,false),(61114,false)]⟩,
   ⟨40,[(873,false),(61114,false)]⟩,
   ⟨42,[(875,false),(61114,false)]⟩,
   ⟨44,[(877,false),(61114,false)]⟩,
   ⟨46,[(879,false),(61114,false)]⟩,
   ⟨48,[(881,false),(61114,false)]⟩,
   ⟨50,[(883,false),(61114,false)]⟩,
   ⟨52,[(885,false),(61114,false)]⟩,
   ⟨54,[(887,false),(61114,false)]⟩,
   ⟨56,[(889,false),(61114,false)]⟩,
   ⟨58,[(891,false),(61114,false)]⟩,
   ⟨60,[(893,false),(61114,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4771 through 4773.
def bundle9 : Bundle :=
  ⟨(![1,2,3,6,10],true,5), ⟨61138,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨19,[(852,false),(61138,false)]⟩,
   ⟨21,[(854,false),(61138,false)]⟩,
   ⟨25,[(858,false),(61138,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4774 through 4775.
def bundle10 : Bundle :=
  ⟨(![1,3,4,8,9],false,0), ⟨61283,![0,1,2,3,4,5]⟩,
   ![⟨62129,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨44,[(877,false),(61283,false),(62129,false)]⟩,
   ⟨60,[(893,false),(61283,false),(62129,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4776 through 4777.
def bundle11 : Bundle :=
  ⟨(![1,3,4,8,11],true,0), ⟨61288,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨38,[(871,false),(61288,false)]⟩,
   ⟨56,[(889,false),(61288,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4778 through 4778.
def bundle12 : Bundle :=
  ⟨(![1,3,8,9,11],true,0), ⟨61328,![0,1,2,3,4,5]⟩,
   ![⟨62136,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62320,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨62380,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨60,[(893,false),(61328,false),(62136,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4779 through 4794.
def bundle13 : Bundle :=
  ⟨(![1,5,6,8,9],true,4), ⟨61418,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨14,[(847,false),(61418,false)]⟩,
   ⟨15,[(848,false),(61418,false)]⟩,
   ⟨32,[(865,false),(61418,false)]⟩,
   ⟨33,[(866,false),(61418,false)]⟩,
   ⟨34,[(867,false),(61418,false)]⟩,
   ⟨35,[(868,false),(61418,false)]⟩,
   ⟨36,[(869,false),(61418,false)]⟩,
   ⟨37,[(870,false),(61418,false)]⟩,
   ⟨38,[(871,false),(61418,false)]⟩,
   ⟨39,[(872,false),(61418,false)]⟩,
   ⟨40,[(873,false),(61418,false)]⟩,
   ⟨41,[(874,false),(61418,false)]⟩,
   ⟨42,[(875,false),(61418,false)]⟩,
   ⟨43,[(876,false),(61418,false)]⟩,
   ⟨44,[(877,false),(61418,false)]⟩,
   ⟨45,[(878,false),(61418,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4795 through 4795.
def bundle14 : Bundle :=
  ⟨(![2,3,4,5,7],true,0), ⟨61484,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨58,[(891,false),(61484,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4796 through 4801.
def bundle15 : Bundle :=
  ⟨(![2,3,5,6,7],true,4), ⟨61540,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨6,[(839,false),(61540,false)]⟩,
   ⟨12,[(845,false),(61540,false)]⟩,
   ⟨13,[(846,false),(61540,false)]⟩,
   ⟨40,[(873,false),(61540,false)]⟩,
   ⟨44,[(877,false),(61540,false)]⟩,
   ⟨45,[(878,false),(61540,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4802 through 4810.
def bundle16 : Bundle :=
  ⟨(![2,3,6,7,10],false,5), ⟨61573,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨16,[(849,false),(61573,false)]⟩,
   ⟨21,[(854,false),(61573,false)]⟩,
   ⟨22,[(855,false),(61573,false)]⟩,
   ⟨23,[(856,false),(61573,false)]⟩,
   ⟨24,[(857,false),(61573,false)]⟩,
   ⟨25,[(858,false),(61573,false)]⟩,
   ⟨26,[(859,false),(61573,false)]⟩,
   ⟨27,[(860,false),(61573,false)]⟩,
   ⟨28,[(861,false),(61573,false)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4811 through 4818.
def bundle17 : Bundle :=
  ⟨(![2,5,6,7,9],false,4), ⟨61721,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨13,[(846,false),(61721,false)]⟩,
   ⟨32,[(865,false),(61721,false)]⟩,
   ⟨34,[(867,false),(61721,false)]⟩,
   ⟨36,[(869,false),(61721,false)]⟩,
   ⟨38,[(871,false),(61721,false)]⟩,
   ⟨40,[(873,false),(61721,false)]⟩,
   ⟨41,[(874,false),(61721,false)]⟩,
   ⟨43,[(876,false),(61721,false)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1909

-- cert35 section WallGroups1909
-- Generated by generate.py from 1909 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1909

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1909
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1909 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := (((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1909.free] at h
  exact active s h

theorem rows_length : rows.length = 131 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1909

-- cert35 section MinorProducts1909
-- Generated by generate.py from 1909 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,375 product atoms used by the optional
point-1909 core. A second packed table selects 1,381 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1909
open Maths.Counterexample
open MinorDictionary1909 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 98746 then
    if x < 93983 then
      if x < 77926 then
        if x < 67597 then
          0xf286f30b1034800000000103450000f2e20fc47f28600000fc460000ecf30fbd7f286ecf40fbd60000ecf10fbbcf287ecf20fbb90000ecaf0fbb8f28fecb00fbb50000ecf10fbaff285ecf20fbae0000ec9b0f85bf28eec9c0f85a0000eca60f71ff286eca50f71ef288f2b30f6ea000000000f6e8f2b0f28c0f6e5f286f2b50f6c2f288f2b10f6b4000000000f6b1f2b0ec550f69f0000ec560f69ef286ec970f6980000ec980f695f285ec970f6940000ec980f691000000000f680f2b0f2860f67d0000ec570f474f287ec580f471
        else
          0xef7812c24f28def7712c210000ef6412948f28def6312945f28deedd122170000eede12216f28deec911edb0000eeca11eda0000eeb911becf28deeba11be90000edec110f8f28dedeb110f5f286ee2f1108c0000ee30110890000ecce11088f2e0eccd11085f290ede6110130000ede511012f2b0ed701100f0000ed6f1100ef2e2ecca1100b0000ecc91100af285edde108e00000eddd108ddf2dfec9c108dc0000ec9b108d9000000001082ff286f3221082e0000000010824f2b0f2e4108210000ec9810810f2e0ec971080d
      else
        if x < 93765 then
          0x190f28616e440010f28616e430190000016e420010000016e41018af28616e40000a000016e3d0184f28616e3c0004000016e39018ff28516e34000f000016e310183f28516e2c0003000016e290000f20a15edbf286f20915edaf2e0efbf15ed70000efc015ed60000ee4d15ed3f35dee4e15ed20000f19315ec7f28ef19415ec60000f0a014b18f28df09f14b15f28df070143b30000f06f143b2f28df04a13e470000f04913e46f28ef04013c780000f03f13c75f28df02c138fb0000f02b138faf28def90130670000ef8f13066
        else
          0x268000016f1e00fff28516f1b027f000016f1a0256f28616f0800d6000016f05024af28616f0000ca000016efd0244f28616efc00c4000016ef901af000016e98002ff28716e9501f5f28516e940075000016e9101a9000016e900029f28716e8d01eff28516e8c006f000016e89019d000016e80001df28716e7d01e3f28516e7c0063000016e790197000016e780017f28716e75018b000016e70000bf28716e6d019cf28616e50001c000016e4d01b3f28516e4c0033000016e490196f28616e480016f28616e470016000016e45
    else
      if x < 95687 then
        if x < 94198 then
          0x1e0000016fe80060f28816fe501d4000016fe00054f28816fdd01ce000016fdc004ef28816fd901c8000016fd80048f28816fd501c2000016fd40042f28816fd101bc000016fd0003cf28816fcd01b6000016fcc0036f28816fc901b0000016fc80030f28816fc501aa000016fc4002af28816fc101a4000016fc00024f28816fbd019e000016fbc019ef28816fba001ef28816fb900fb000016f67027bf28716f66012af28616f6302aa000016f6200d7000016f370257f28716f3600cb000016f2f024bf28716f2e00e8f28616f1f
        else
          0x256f28c175c600d6f28c175c502500000175c400d0f28c175c100ca0000175bf024af28c175be02440000175bc00c40000175bb0244f28c175ba00c4f28c175b90006f288174ab01860000174aa0130f28b1748302b00000174820124f28b1747b02a400001747a0257f287173f800d70000173f501e9f289173b000690000173ad00b400001701f0234f2881701e02100000170080090f28817005020a000017004008af2881700102040000170000084f28816ffd01fe000016ffc007ef28816ff90078000016ff701f8f28816ff6
      else
        if x < 96074 then
          0x3c00001773301bcf2901773200f100001772f0271f28d1772e003600001772b01b6f2901772a019d00001768c001df28f17689019900001763c0019f28d17639018100001762c0001f28d17629013600001760702b6f28c17606013000001760302b0f28c1760202aa000017600012af28c175fd01240000175fb02a4f28c175fa012f0000175f302aff28a175f201290000175ef02a9f28a175ee01230000175eb02a3f28a175ea02680000175e000e8f28c175dd027f0000175dc00fff28a175d902560000175c800d60000175c7
        else
          0xf10000181b9004df29c1813f01cd00001813e009300001813b0213f2991813a0035f29c1811b01b500001811a003300001808b01b3f2991808a0031f2921807b01b100001807a0004f2861802b00ae0000177ff022ef290177fe010d0000177fb028df28f177fa009c0000177db021cf290177da00fb0000177d7027bf28f177d601510000177d302d1f28d177d200960000177cf0216f290177ce00f50000177cb0275f28f177ca007e00001779f01fef2901779e00dd00001779b025df28f1779a004e00001774b01cef2901774a
  else
    if x < 111122 then
      if x < 109950 then
        if x < 109148 then
          0xf500001aa590213f2ad1a9cc009300001a9c9021cf2a218df4009c000018df102d1f29d18df00151000018ded0216f2a218dec0096000018de900f90000187f30279f29b187f201090000187ef0289f294187ee02730000187ec00f3f29b187e900f10000187db0271f294187da00c30000187bb0243f29b187ba02410000187ac00c1f294187a9027bf29c1826400fb00001826102d1f29218260015100001825d0275f29c1825c00f500001825900f20000181bf0272f296181be0271f292181bc00f1f292181bb02710000181ba
        else
          0x152f2ab1ad7d02d1f2a61ad7c0151f2a61ad7b02d100001ad7a015100001ad79013cf28c1ad4f02bc00001ad4e012300001ad4b02a3f2ae1ad4a02aaf28c1ad34012a00001ad3102a1f2a61ad30012100001ad2d02a4f28c1ad2c012400001ad2900dcf28c1accf025c00001acce00c300001accb0243f2ae1acca0244f28c1acac00c400001aca9004ef2a11abbf01ce00001abbe003300001abbb01b3f2ae1abba0036f2a11ab9b01b600001ab9a02d2f2aa1ab00015200001aafd015100001aafb02d1f2a51aafa0275f29c1aa5c
      else
        if x < 110815 then
          0x2200001b0dd001500001b0b70195f2851b0b6000f00001b0b3018ff2851b0b20240f2b01b0a800c000001b0a500aef2b01b09b022e00001b09a0096f2b01b08b021600001b08a0054f2b01b05f01d400001b05e004ef2b01b05b01ce00001b05a0048f2b01b05701c800001b056003cf2b01b04f01bc00001b04e0012f2b01b033019200001b0320006f2b01b02b018600001b02a02d2f2ac1b000015200001affd012300001afdb02a3f2af1afda0216f2a21aedc009600001aed902d200001ad80015200001ad7f02d2f2ab1ad7e
        else
          0x10d00001b20f028df2b21b20e013cf2b11b20b02bc00001b20a00e900001b1d30269f2b21b1d200e300001b1cf0263f2b21b1ce00dd00001b1cb025df2b21b1ca00eef2b11b1a7026e00001b1a600e8f2b11b1a3026800001b1a20262f2b11b1a000e2f2b11b19f026200001b19e00e200001b19d025cf2b11b19c00dcf2b11b19b025c00001b19a00dc00001b19901af00001b118002ff2b21b11501a900001b1140029f2b21b11101a300001b1100023f2b21b10d019d00001b10c001df2b21b10901a2f2b11b0e00022f2b11b0df
    else
      if x < 114147 then
        if x < 112196 then
          0xe8f2b31b643026800001b6420262f2b31b64000e200001b63d025cf2b31b63c00dcf2b31b63b025c00001b63a00dc00001b6390256f2b31b63800d600001b63500d0f2b31b633025000001b632024af2b31b63000ca00001b62d0244f2b31b62c00c400001b62901d400001b5780054f2b01b57501a2f2b31b574002200001b57101c800001b5680048f2b01b5650196f2b31b564001600001b56101bc00001b558003cf2b01b555018af2b31b554000a00001b551011300001b2170293f2b21b2160142f2b11b21302c200001b212
        else
          0x26800001bde20262f2b81bde000e200001bddd025cf2b81bddc00dc00001bdd9024f00001bdb400cff28a1bdb102c200001bca00142f2b71bc9d02bc00001bc9c013cf2b71bc9900e900001bc130269f2b21bc1200e300001bc0f0263f2b21bc0e01f5f2891bbb8007500001bbb5029ff2b61b9a8011f00001b9a502e5f2b51b9a4016500001b9a101e000001b6e80060f2b51b6e5025d00001b65c00ddf2b41b659025700001b65800d7f2b41b655025100001b65400d1f2b41b651024500001b64c00c5f2b41b6490268f2b31b644
      else
        if x < 116460 then
          0x6f2bf1c6e902cef2b91c328014e00001c325013cf2b91c31b02bc00001c31a0124f2b91c30b02a400001c30a00e3f2b41c2bf026300001c2be00ddf2b41c2bb025d00001c2ba00d1f2b41c2b3025100001c2b200c5f2b41c2ab024500001c2aa0142f2b81be1f02c200001be1e02bcf2b81be1c013cf2b81be1b02bc00001be1a013c00001be19013500001bdf702b5f28a1bdf6012f00001bdf302aff28a1bdf2012900001bdef02a9f28a1bdee012300001bdeb02a3f28a1bdea00eef2b81bde7026e00001bde600e8f2b81bde3
        else
          0x27300001e55c00f3f29b1e55900da00001e54f025af2c91e54e00daf2c91e54d00d9f2c41e54b025900001e54a00c300001e52b0243f29b1e52a01ce00001e42c004e00001e42b01cef2bf1e42a004ef2bf1e429011900001e01b0299f2cc1e01a016af2c71e01702ea00001e01600e300001dfbb0263f2cc1dfba014200001dfb702c2f2b11dfb6013900001dfb302b9f2c21dfb200dd00001dfaf025df2cc1dfae013c00001dfab02bcf2b11dfaa003300001ddfb01b3f2991ddfa0249f2981dcb000c900001dcad018600001c6ec

private def productPage1 (x : Nat) : Nat :=
  if x < 194857 then
    if x < 151667 then
      if x < 141266 then
        if x < 139355 then
          0x25c00002205a028df2cc21e0c010d000021e0900a9000021d5b0229f2d721d5a00ae00001fa0b022ef2d51fa0a009600001f9eb0216f2d51f9ea028df2cd1ea0c010d00001ea090275f2cd1e9ec00f500001e9e9028a00001e980010af2ca1e97d0109f2c51e97b028900001e97a027200001e97000f2f2ca1e96d0271f2c51e96c00f100001e96900e8f2b31e95b026800001e95a00da00001e957025af2ca1e95600daf2ca1e95500dcf2b31e94b025c00001e94a004ef2c01e82b01ce00001e82a010a00001e57f028af2c91e57e
        else
          0x18a000022640000af2e02263d02d2f2de22610015200002260d02bc0000225ec013cf2b9225e90299f2cd225bc01190000225b9010af2de225b700f5f2cd2258b027500002258a025df2cd2256000dd00002255d025c00002255c00dcf2b9225590153f2af2237b02d300002237a02a3f2af2234c0123000022349022ef2d52228c00ae00002228902c2f2b8220e401420000220e102b9f2d8220e001390000220dd02bcf2b8220dc013c0000220d90109f2d82209b028900002209a00f3f2ae2207b027300002207a00dcf2b82205b
      else
        if x < 143165 then
          0x152f28622f3b01daf2e822ebc005a000022eb9027f000022eb800fff2e622eb5010af2e422eb30054f2e822eaf01d4000022eae00f9000022eab0279f2e622eaa0110f28622ea70290000022ea601c8f2e822e980048000022e9500f8f2e422e9301c2f2e822e900042000022e8d00f2f2e422e8b003cf2e022d0701bc000022d060038f28622d0301b8000022d0200160000228470196f2e42284601900000228440010f2e42284100a20000227db0222f2e2227da01010000227d70281f2e1227d601300000227d302b0f2e0227d2
        else
          0xe3f2e824f9f0263000024f9e00c9000024f9b0249f2f424f9a00e0f28c24f970260000024f9602b60000243080136f2f22430501290000242ef02a9f2f0242ee01230000242eb02a3f2f0242ea003cf2e9241e701bc0000241e6000a0000241e3018af2f2241e20222f2ee239f000a20000239ed02b0f2ec239ec01300000239e90222f2e822f5c00a2f2e822f5b00a2000022f590281f2e722f580101000022f5502d2f2e422f540152f2e422f530152000022f510216f2e822f440096000022f410275f2e722f4000f5000022f3d
    else
      if x < 167659 then
        if x < 153560 then
          0x1010000257d5021cf2fd257d4009c0000257d1027bf2fc257d000fb0000257cd02d8f28e257cc01580000257c902d1f2f6257c801510000257c50216f2fd257c400960000257c10275f2fc257c000f50000257bd02d2f28e257bc01520000257b901bcf2fd2570c003c0000257090278f28e2570800f80000257050271f2f62570400f100002570101b8f28e255e400380000255e101b1f2f6255e000310000255dd000df2f6255b7018d0000255b6013000002528302b0f2f5252820287f2f52507801070000250750158f2f225073
        else
          0x271f30728eea00d0000028eb70250f2e828eb600fd000027e67027df30427e6600f2000027e5b0272f29827e5a01c2f2fd27d100042000027d0d027bf309278ec00fb0000278e902d8f296278e801580000278e502d1f302278e401510000278e10275f309278e000f50000278dd02d2f296278dc01520000278d9027f00002786000fff3082785d00fdf30227847027d0000278460041f309277af01c10000277ae003df3022770701bd00002770601bdf2f825b70003d000025b6d0222f2fd257dc00a20000257d90281f2fc257d8
      else
        if x < 187388 then
          0xf2f2ab2dbf9025000002dbc000d0f2f22dbbd02d8f2aa2da04015800002da0102d1f31a2da00015100002d9fd02b0f2f12d9c0013000002d9bd0124f2f12d9af02a400002d9ae0122f2aa2d9ab02a200002d9aa009df31a2d8c7021d00002d8c60070f2f12d87f01f000002d87e0222f3142a1f000a200002a1ed0216f3142a1e0009600002a1dd02d2f29f2a1dc015200002a1d90072f3142a19f01f200002a19e0218f29f2a084009800002a0810211f30a2a080009100002a07d0212f29f2a07c009200002a07900f1000028eeb
        else
          0x240f3252eea800c000002eea5029ff3242eea4011f00002eea102cef3232eea0014e00002ee9d02ddf31f2ec10015d00002ec0d02b0f2f52ebd8013000002ebd500a200002ddef0222f3142ddee015800002dc8302d8f2ab2dc82015100002dc7f02d1f31b2dc7e013600002dc4702b6f2f22dc46012d00002dc4302adf31b2dc4202b0f2f22dc3e02a400002dc300124f2f22dc2d02a200002dc2c0122f2ab2dc2900fff3212dc1f027f00002dc1e027d00002dc0800fd00002dc07027df31b2dc0600fdf31b2dc05027200002dbfc
  else
    if x < 252724 then
      if x < 226178 then
        if x < 207004 then
          0xdaf2b832899026e000031e6800eef33631e6501fcf33531c5c007c000031c590069000031c2f01e9f2ef31c2e0063000031c2b01e3f2ef31c2a0240f333310a800c00000310a502cef331310a4014e0000310a100f9f32d3065702900000306540110f2b3306510240f32d2fda800c000002fda5029ff32c2fda4011f00002fda102f0f3282fda0017000002fd9d0054f32d2fcb701d400002fcb60110f2b12fcb3029000002fcb2024500002fa4c00c5f32b2fa49025cf32a2fa3c00dc00002fa39018600002f92c0006f3222f929
        else
          0x10900003737f0289f3463737e025a00003734c00daf2c937349029ff34c36e28011f000036e2502f5f34436e240175000036e21004af2c736c1b01ca000036c1a00c0000033ba70240f34133ba6011f000033ba3029ff34033ba20175000033b9f02f5f33933b9e01aa000033a70002af34133a6d02cef33832ba8014e000032ba5013cf33832b9b02bc000032b9a011f0000329a7029ff338329a60170f336329a102630000328a800e3f32d328a502600000328a400e0f2b8328a1025d0000328a000ddf32d3289d025a00003289c
      else
        if x < 249564 then
          0xaaf2db3ced90213f3153a90c009300003a9090240f35639ea800c0000039ea502f5f34e39ea40175000039ea1011900003781f0299f34d3781e028a00003777c010af2ca3777900fd000037777027df34737776026800003776000e8f32a3775d025c00003775000dcf32a3774d025a00003774c00daf2ca3774902560000377480256f32a3774600d6f32a37745024d00003774400cdf347377410222f342376ea01c10000376e80041f34d376e501c200003762001c2f3423761e0042f3423761d01100000373830290f2c937382
        else
          0xf00003db310189f35f3db30000900003db2d00e300003dadf0263f35e3dade025c00003dabc00dcf35d3dab9025000003dab400d0f35d3dab1024400003daac00c4f35d3daa9016a00003d79b02eaf2de3d79a0299f34d3d740011900003d73d017500003d52702f5f35a3d52602f5f3593d2a8017500003d2a5016af2dc3d29b02ea00003d29a010af2dc3d21b028a00003d21a00fff3213d20f027f00003d20e00e8f3363d1ef026800003d1ee017500003d02702f5f3583d02602ea00003d01c016af2db3d019022a00003cedc
    else
      if x < 262359 then
        if x < 261196 then
          0xfdf28c3fc49006900003eeaf01e9f36b3eeae0222f36a3e90000a200003e8fd02b0f3683e8fc013000003e8f90204f36a3e8e0008400003e8dd01f0f3683e814007000003e811024400003e52c00c4f3653e5290216f3653e144009600003e1410275f3643e14000f500003e13d02d100003e13c0151f2863e1390048f3653e097027d00003e09400fdf3603e0910042f3653e08f027d00003e08c00fdf2863e089003cf35d3df0701bc00003df06003100003df0301b1f3603df020195f35f3db38001500003db35018ff35f3db34
        else
          0x27bf374400d6003c00004003301bcf3754003201d300003ffd40053f3743ffd101a300003ff940023f3743ff91018b00003ff74000bf3743ff7101b8f3733ff58003800003ff5502b600003ff080136f3723ff0502b000003ff040130f3723ff0102aa00003ff00012af3723fefd012f00003fef302aff3713fef200c5f3663fe6b024500003fe6a00fbf3723fce7027b00003fce6015100003fce302d1f36e3fce20119f3653fc7b027f00003fc7800fff3703fc75029500003fc740115f28c3fc710101f3653fc4f027d00003fc4c
      else
        if x < 266553 then
          0xca0000410f3024af360410f201d30000410cc0053f381410c90219f37e410c800990000410c501bb0000410a4003bf381410a101b9f37e41014003900004101101b8f37b410080038f37b410070038000041005000a000040fb3018af36040fb20004000040faf0184f36040fae0001f29240fab0181000040faa01bcf37840440003c00004043d01b6f3784043c0036f3784043b01b600004043a0036000040439005000004036701d0f37640366003800004035f01b8f3764035e009c0000400db021cf375400da00fb0000400d7
        else
          0x22900004365a0079f29d4363b01f900004363a01e8f38943638006800004363500f9000042f770279f38742f760273000042f7400f3f38742f710272f38542f6c00f2f38542f6b00f2000042f6901b6f37842e0c0036000042e0900f80000417670278f37d4176600f100004175b0271f2944175a00fb0000411e3027bf381411e200f50000411df0275f381411de0151f292411db02d10000411da00cb00004117b024bf3814117a012a00004117702aaf360411760278f37b4114800f80000411450271f2924113c00f1000041139

private def productPage2 (x : Nat) : Nat :=
  if x < 356055 then
    if x < 301593 then
      if x < 285830 then
        0xf8f39345c850271000045c7c00f1f2a645c7900e2f36e45c5b0262000045c5a00c9000045c570249f39645c56024af36e45c3400ca000045c310244f36e45c3000c4000045c2d0241000045c2c00c1f2a645c290054f38b45b4b01d4000045b4a0039000045b4701b9f39645b46003cf38b45b2301bc000045b2202d8f39245a880158000045a850219f39545954009900004595100b00000441670230f38d44166009800004415f0218f38d4415e009c000043773021cf38c4377201ec000043734006cf38c4373100a9f29d4365b
      else
        0xfff3654913f027f00004913e00fdf2b34913b027d00004913a01bc000048fa0003cf39f48f9d0039f36548f9b01b1f3a348f980031000048f9501a4f39d486e800240000486e501990000486e40019f3a1486e10158000047a0f02d8f39b47a0e02d8f39445f880158000045f850129000045f6302a9f39745f62006cf38c45e1301ec000045e120159000045d1302d9f39645d120158000045d0702d8f39345d0602d1000045cfc0151000045cfb02d1f2a645cfa0151f2a645cf90278000045c8800f8000045c870278f39345c86
    else
      if x < 319833 then
        0x3900004e00301b9f37e4e002001c00004dfdf019cf3a14dfde0019f2c24dfdb019900004dfda02c2f3b24b5200142f3b24b51f02c200004b51e014200004b51d012300004b4eb02a3f3714b4ea008a00004b413020af3ad4b41201aa00004b370002af3ad4b36d01a900004b36c0029f3a74b36900dd00004b21f025df3a64b21e00d9f2b84b21b025900004b21a00eef3b04a7e7026e00004a7e600dcf3b04a7db025c00004a7da0210f3ad49ae80090000049ae50208f3ab49a240088000049a2101fcf3ab49a1c007c000049a19
      else
        if x < 328838 then
          0x10a000050483028af3c75048200f900005046f0279f3875046e027300005046c00f3f38750469005400005033701d4f3bd50336028900004eb7c0109f2c54eb7900f800004eb770278f3c24eb76027100004eb6c00f100004eb6b0271f2c54eb6a00f1f2c54eb690054f3b74ea3301d400004ea32003cf3b74ea1301bc00004ea12010900004e77b0289f2c44e77a00f900004e7630279f3804e76201d400004e6340054f3b64e63100e300004e1bb0263f3c44e1ba014200004e1b702c2f3a14e1b60289f2c24e15c010900004e159
        else
          0x281f3e756ed60152000056ed302d2f3e456ed20170000054b2702f0f3d754b2602d1000054b0c0151f2da54b09027b000054a9400fbf3c554a910290f3d5545a800e20000545630262f3b05456200e2f3b05456100dc00005455f025cf3b05455e00d9f2d85455b025900005455a01d40000544540054f3cd5445102e900005439c0169f2d75439901130000543130293f3c454312022900005425c00a9f2d7542590230f3d0529e800b00000529e501da000051164005af3cd5116101aaf3cd5114201100000504870290f3c750486
  else
    if x < 407705 then
      if x < 373892 then
        0x130f3fd5b481012f00005b47302aff3fb5b472012300005b46b02a3f3fb5b46a00ca00005b43f024af3fd5b43e024f00005b43400cff3fb5b431003cf3ee5b36701bc00005b366000a00005b363018af3fd5b362002af3ee5b34f01aa00005b34e000f00005b34b018ff3fb5b34a001ef3ee5b33f019e00005b33e000300005b33b0183f3fb5b33a0012f3ee5b333019200005b3320006f3ee5b32b018600005b32a0088000059b230208f3f459b220064000059b0b01e4f3f459b0a00a2000056edb0222f3e856eda0101000056ed7
      else
        if x < 389779 then
          0x278f3765f29201bff40b5f184003f00005f181003800005f16f01b8f3765f16e003900005e5fb01b9f4085e5fa009c00005e253021cf4075e25200fb00005e24f027bf4065e24e015800005e24b02d8f3735e24a003c00005e18b01bcf4075e18a00f800005e1870278f3735e186019700005e0a80017f4065e0a5012400005d1fb02a4f4045d1fa012f00005d1f302aff4035d1f20257f3ec5cf0800d700005cf05024d00005cf0400cdf3fd5cf010245f3ec5cef000c500005ceed024100005ceec00c1f2f25cee902b000005b484
        else
          0x101f0f1627fb02ddf307627f8015d0000627f5027bf0f1627f400fbf0f2627f1027df3076277000fd00006276d0271f3076276c00f100006276900c400006272f0244f3e86272e00c1f3076272b024100006272a027bf4126116c00fb00006116902d8f37b611680158000061165024af3e46107c00ca0000610790248f37b6107800c80000610750047f4126103701c7000061036003d000060f8701bdf30260f860038f37b60f8301b8000060f82004200005f29b01c2f40d5f29a003c00005f29701bcf40d5f29600f800005f293
    else
      if x < 433676 then
        0x151000069e09009cf12669cf3021cf12569cf2027f000068e2400fff41e68e210295000068e200115f31b68e1d0250f3fd68dc400d0000068dc1024d000068dc000cdf31b68dbd0048f41568cb701c8000068cb6009f000066c23021ff41a66c220218f38d66c100098000066c0d00a2f12565df9015d000065df702ddf30e65df60219f41765c9c0099000065c99021cf4166506c009c00006506902d8f38965068015800006506500f80000639ef0278f385639ee02500000639bc00d0f3ec639b901c2f40d6389c0042000063899
      else
        if x < 504632 then
          0x18f44d7b335028a00007a804010af3c77a80101daf4497a6c4005a00007a6c10107f44c7920702870000792060278f3c27917400f80000791710290f3c178d840110000078d8100e0f3c178d530260000078d52011f000078827029ff44b7882601d00000786240050f3bf7862101bff40b7677c003f00007677901c90000755840049f33b75581003900007557301b9f4087557200c0000074fa70240f44674fa6011f000074fa3029ff44574fa200d7f42e73337025700007333602ddf31f69e10015d000069e0d02d1f31f69e0c
        else
          0xfffff016af3d87ec2302ea00007ec2202e900007e9a40169f35c7e9a1015df35b7e71702dd00007e7160107f44c7e6a7028700007e6a60110f3d57e1a3029000007e1a200eef4417e177026e00007e176023000007de640230f3d47de6200b0f3d47de61022900007c0a400a9f3517c0a1009900007c0930219f4177c092011f00007bc27029ff44f7bc260165f44d7bc21027500007bbf000f5f44f7bbed02d300007bbec0153f4157bbe900c000007b6270240f44e7b62601da00007b364005af44d7b361019800007b338

private def productPage (x : Nat) : Nat :=
  if x < 124286 then
    productPage0 x
  else
    if x < 276059 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1cab9981c8e550cc0dc72a26605a394e3302b1ca5998108e520cc07c727e63540393c31a981c9c98d4a0e4d8c6a3072546311a39273188b1c9098c360e478c618c7230630623915318271c87984ec8e430c273c72065e9ac39002f4d21c7b979c30e3d0bce0c71dc5e66a38eb2f32b1c74179948e394bcc7c71b85e61c38d92f30a1c68174890e334ba438718e5cabc38c42e55a1c5f172600e2ecb92e071705c95e38b22e4481c561720e0e2a4b904c71465c7ba38a02e3db1c4d171e40e25cb8f0071225c778388e2e3b41c44171c00e214b8ddc70f85baba38792dd53
        else
          0x1d25225668e91d12b2874888958c3a4144ac31d1da25608e8e112adc7464895683a2f44aab1d14a254e8e89912a4c74408950a3a1d44a7b1cffa0e490e7f10723c73f28390a39f641c831cf9a0e3d0e7c1071d873d4838ac39e741c521cef1f0a48e76cf84fc73aa7963239d23cb171ce61dd6a8e724eeb4c738676ad039c03b5601cdd1d5788e6dceabbc73567226a39a8391331cd11c2368e67ce118c73326f7b2399637bcf1cc81b3228e634d990c730e6b922398435c8f1cbd9a9e28e5e0d4eec72de665d2396c332df1cb3198d28e58ccc67072c066332395d3318f
      else
        if x < 3 then
          0x1da3227a20ed0113d00767a89e703b3444f341d98a27980ecb913cb075f089c6a3af544e331d79227150ebbd1389875d289b4a3ae644da31d70226c68eb751362c75ae89abc3ad444d5a1d68a26a90eb3913538759089a323ac544d0f1d5fa26808eaf1133dc756c899ea3ab344ceb1d56a25e40eaa912f00754e8977a3aa444bb31d4f225d80ea6d12ea075308974a3a9544b9b1d47a25c00ea3112de07512896ea3a8644b6b1d40225b40e9f512d8074ee896a03a7444b481d37225788e9ad12b9c74d0895ca3a6544adb1d2e2256c8e96512b6074ac895ae3a5344acf
        else
          0x1e1fa30a80f0e518530786c8c2883c304613d1e16a309d8f091184d078428c2623c1e4612f1e0da30958f0011780877fa8bbfc3bf745d8a1dfa22ec30efb9175c877d68badc3be545be91df122def8ef7116c4477b28b60e3bc74505d1de22282d8eef91406077768a0203bb54500c1dd9228020eeb114000775289ff03ba344ff41dd0227f60ee6913f94772e89fc63b9144fb81dc7227d78ee2113e80770a89f303b7f44f941dbe227c60edd913e2076e689f003b6d44f7c1db5227ba0ed9113dc076c289ed03b5b44f641dac227ae0ed4913d60769e89ea03b4944f4c
    else
      if x < 6 then
        if x < 5 then
          0x1e8d233c78f45d19e147a288cf063d11467791e87233bb8f41519db47a048ced63cff467611e7e233af8f3d919b7479e68cdb63cf0466d11e76a33678f39d1978479c88cbbe3cde465991e6da32cb8f3611963479aa8cb163ccc465811e64a32bf8f30d18e9079808c7383cb7462b41e5a231560f29518a1079448c4f83c9c462151e4ca31098f24d1882479208c40e3c8a462001e43a30fc0f205187c478fc8c3de3c75461d91e39230eb8f1b11873478d28c3963c63461c11e30230df8f1691868078ae8c3303c54461941e28a30c60f12118560788a8c2aa3c4246153
        else
          0x1ef7a7eb28f7b13f56c7bcc953ba3de34a9d31ef0254e88f7752a71c7ba89538a3dd14a9bb1ee2a4bec8f70925f5c7b7e92f9a3dbc497cb1edb24be20f6cd25ef07b5a92f223daa4978f1ed224b988f68525cbc7b3692e083d98496fc1ec9243968f63d21c8c7b1890e423d89487171ec1a438a8f60121c2c7af490a7a3d774853b1eb72429a8f5ad214c87ad090a5c3d654852b1eafa41df0f57120ee87ab2907623d56483af1ea8241a90f53520d387a88903423d414819f1e9da40b90f4e1205b87a64901063d2c467fd1e94a33fd8f49919fc47a468cfde3d1d46791
      else
        if x < 7 then
          0x1f87a88770fc31443a87e0ca21343f03510961f7ea88410fbe9441f87d40a20023e9d50ff71f4ba87c88fa5143e3c7d1ca192a3e8b50c8b1f41284400f9fd421f47cf8a10f63e79508781f382843a8f9b5421c87cd4a10dc3e675086b1f30a83f70f97941fa87cb6a0fc23e58507df1f29283ce8f93d41e4c7c98a0f223e49507871f21a83c28f90141dec7c74a0cdc3e375066a1f1a283308f8c54197c7c56a0c0a3e28505fb1f112819f0f87d40ce87c38a06623e195032f1f09a81690f84140b387c14a02023e07500f71f00a80788f7f9403bc7bf09fe2a3df54ff0b
        else
          0x1fffa8b158fff1458887ff2a2c3c3ff3515791ff828abb8ff9d455b47fc8a2ad63fde515611feda8aaf8ff55453d87fa4a29e43fcc514ea1fe4a8a730ff01453847f7aa29bc3fba514da1fdba8a6b8feb9453547f56a29a43fa8514ce1fd2a8a658fe7d44d207f38a26803f965133c1fc9a899a0fe3544cc07f14a26503f84513241fc0a898e0fde144a847eeaa253e3f72512971fad289128fd5d4488c7ea2a24323f4e512171fa4288fc8fd15447bc7e7ea23a43f3c511ce1f9b288d10fccd446787e5aa223c3f2a5111a1f92288890fc85444387e36a220c3f1851102
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x20702967c903754b3bc81b4a59da40d752ce32068a925c10339492bc8190a462840c55230c205fa9184102f148c00816ca45f840b3522f42056a9172102a948b708142a459c409e522ca204da91631025548b048124a456e4089522b52043291591020d48ab88100a4556407a522a9203ba914f901c548a6480dca452c4065522912031291439017148a1480b2a44f6403e52068201da9030100e148174806aa40a6402f52038201629018100a5480b4804ca4046402052008200ea90001006947ff4802ea3fe6401151645200728b219002d458e88010a2c6c40025162d
        else
          0x20f8aa4bc907b9525bc83d0a92a441e55494e20efaa49110771524788382a907c41be5483a20dc2a419106d5520b8835ea903441ac5481620d32a4011068d51ff8833aa74bc419a53a5a20c8a9d2a906394e9488316a749c418853a4b20c129cf2905fd4e78c82f2a73b24176539d720b829ce6905b54e72c82cea73824164539bf20af29cda9056d4e6c882aaa73544152539a620a629cd0905254e65c8286a732a41405398b2092a9c8e104894e4508238a6bc04119535d82089a9aea104414d7308214a68724107534372080a9a16903f94d0ac81d2a665240e65331f
      else
        if x < 11 then
          0x21602de2410ae96f114856eb787642ae5bc122155ade0710aa16f014854ab780442a25bc01214e2ddf110a656ef788526b710442905b87e21452d83e90a1d6c1ec8502b6028427e5b00c213aad7f6909c96bfac84deb5fd4426c5afe921332d7f11098d6bf7884bab5f02425a5af7f2128ad642109396b2048496b58fe42485ac7c21212d028908fd6813c8478b408c42395a0422119acf98908c167cbc845ab3e4a422a59f232113acf8c9089167c5c843cb3e1a421b59f0b210c2cf809085567bfc841eb33e2420c599ef21032cb089080d6581c83f4aa98841f7554bc
        else
          0x21cab391890e499c89c8718ce3884389671bc21c1b389a90e019c4ac86face24e4377670a221ba3384f10db99c08486d6ce02e43686701421b2b380610d7d9a9c886b8cd4dc4356669e521a9b34ed90d3599e948694ccf364344662ad21a0b315190cf998a848676cc52e43356629521993314590cb1987488652cc39c4323661722190330b710c6998448862ecc21c431165a25218732d0d90c2196044860acb01e42ff5ee21217e2f70f90bd97b70485e6bdb7e42e75be2521722df0d90b796f71485b6b7b7642d55bc8021692de3c10b316f1c88592b78dc42c35bc50
    else
      if x < 14 then
        if x < 13 then
          0x2227b56e291131ab6ec8880d1c2a443d68e13221d34705910dda38248868d1bfe443168dfd2217346fd910ada37cc884ad1b9a442268dc3220fb46e091071a36dc8832d1b66441368c3522083461591035a30a08814d1840440768c1b2200b460690ff9a302887f6d180243f868bff21fab45fb10fc9a2fc887d8d179243e968bbf21f3345dd90f81a2ec487bad174e43da68ba321ea3438b10f45a1c48879cd0e1443cb6870621e2b3c6a90f099e34c8778cf19843b9678c321d9b3bc890ec19de3c875acef0a43aa6778321d3b3bbc90e919dddc873cce580439b672b7
        else
          0x2286383b991425c1dc48a0ce0ece4503707652280383ad913f5c1d6489f4e0e9e44f47074d2278b83a1913b9c1d0489d6e0e6e44e8707352272b83959137dc149489b8e0a3644d970519226b382879134dc143489a0e0a0644ca701ad2263b80d191311c06848982e032e44bb70126225c38091112c9bde24895edef0e44a66f1692251b78af91281bc56c8934dddbc44976eeda224a3776891245bbb3c891cddd8c448b6eec22242b648c11209b244088f8d919a44796c8cb2239b6460911c1b22fc88c8d8b6c44616c5b2222f362d49116db169c88aad5ba244526adc7
      else
        if x < 15 then
          0x22ec3f2e391749f96848b9efcb2e45cc7e59522e4bf2c59170df93788b80fc9b445ba7e18d22dbbf0c1916d1f86048b62fc2ee45ab7e17522d43f0b591689eb3048b3ef597e45997ac2522cb3d61191641decd48b1aef666458777b1122c23bd87915edddcc48af0eee4e457276ac522b7bb55d915b1daae48ad2ed55e456676aad22b1bb55191575daa848ab4ed52e455776a9522aa3b54591539da4808a96ed2304545768d622a13b469114f1d9c388a72ece1445337651622983b289114a9c49448a4ee248e451e70795228db83c591461c1e248a2ae0efe450f7077d
        else
          0x2352465f191a8632f848d3d197ae46958c43123494621391a3230e248d13186fe4683899cd234044ce5919ea256248cef12b0e46748957d2338c4abd919ae253548cd1129a64665894c9233144a6391972252f08cad12920465389488232844a4211936251f08c89128bc46418945a231c44a0c118d6250548c6512826462f8940f2314c49fa1189a24fb08c4112680461d89338230d4499b91852238348c2311c06460e88e012305c46fb91816235048c0511a6e45fc88d0e22fcc4685117da234088be7119fc45ed88a5622f54452911792225f88bc3112f445db7e5d1

private def refPage1 (x : Nat) : Nat :=
  if x < 22 then
    if x < 19 then
      if x < 17 then
        0x23c44c17791e0a60b488eff3059c477697cf523b9cbe7991dc25f3948ed52f3f04767979f023b24bcf611d865e7908eb72f3c04758979d823aacbcea11d4a5e7308e992b670474995b2f239ecaa8a91cea5542c8e4b2a91a47229548b238e4aa4091c66551fc8e27263f24710931ef2386c98f691c2a4c78c8e032260e46fe912fc237dc897a11bd63e3e48de51f1de46ef8f8ed237647c7191ba63e3848dcd1f1ae46e08f625236ec7b1111b6a3d8688daf1ec2c46d18eee423674776e11b223bad48d8b1dd5646b98eb84235b475be11ab632fe48d55197de46a78cbed
      else
        if x < 18 then
          0x2425d6dfc92122b6fbc908b5b7da4842adbe3241e5342e920e69a16c90674cce84830a666c2415533329209e9998c90434cc40481ea6618240c532f812056997a090254cbc8480fa65dc2403532ec1200e9975090014cba047fda65cc23fd532e211fd2993008fe34c97047eea64b023f2d313011f8a989708fbf4c4b047d9a5a8923eb52d4391f4e969f48fa14b4f647caa59e423e3d2cee11f06929e48f7d494de47bba4a6d23dc5253191eca911488f5f4889c47a99b2f523d34d97991e8e6cba48f41365ce479d9b2dd23cd4d96d91e526bd408f2335e90478b982f9
        else
          0x249c5d0e3924d6e86f0926574368492cba1af2494dd0d21249ae8670924173a2c491db9d12248d5ce849245ee741c922372352490eb919f24845c8ce92416e464c91ff7232248fcb91872479dc84e923c2e426c91d57206848e7b902c2470dc80e1237ae405091b17200848d5b8ffc245d5c368922dee1b38916370b8248aeb85b724545bfba92296dfdcc913f6eff2489cb77ef244b5bbe91224eddf38911b6eca4488ab764e24425bb1712206dd8a890f76eb9c4878b75ca24395b83a921bedc1cc90cd6e0a84863b704c242edb64a1216adb23090a95f64a4851afb1b
    else
      if x < 20 then
        0x250fdffbe12872ffdd0942d7fd784a13bfeb42506dff2e1282aff95094097fc124a01bfdff24fc5fe8c127d6ff44093df7fa1849ecbfd0424f35fe801278eff3e093bb7f9b249dabfcd724e8dfda11273afecf893917ed6c49c5bf6b224e15fb54926fefda9c93737eae649b6bf56824d9dfab0126c2fd570935b7eaa849a7bf4ef24d25fa7212686fd37093257981a498fbcc0b24c35dd809260eeebdc9301775ea497dbbaeb24bbddd50925d2eea5c92dd7707a496bbb83324ab5d7c21254eebdec929b7479a494aba3c324a3dd1e092512e8edc928374768493eba3ac
      else
        if x < 21 then
          0x257a61ad392bbb0d67495d786b364ae8c35922572e1ac712b7f0d1c495b9868de4ad9c3465256b61a3192b370cf6495958679e4ac4c33b52560e19d592aef0cb649571865ae4ab2c32642557e192e12ab30c96495538649e4aa3c31ec2550618f212a6b0c0f4952f860664a8ec30182545e180b92a230c03c950585e324a7fc2f17253ce1786929db0bc2c94e785e044a70c2efe2535606609299f032dc94bd8196a4a5bc0cb2252c6065712957032ac949f8146a4a4cc0a3325206050e928f70286c946f805224a34c028f2518e0142928bb00a0c9451801324a25c0097
        else
          0x25e7e8a8712f33454149793a2a064bc3d149d25e068a4992eeb45244976fa290e4bb4d148425d8e8a3e12eaf447889751a23bc4ba5d11d525d1688e992e73445a89733a22cc4b93d0f9925c8687c792e2b42ff4970fa17e64b81cc43525bf6621992dcb3107496df988364b69ca65925b36532b92d832967096bb94b284b57ca31225aa6518712d2328ac8968b9455c4b3fca2a9259e6514f92cdb23994966791cc64b2dc8e5c25956472a12c8723914963d91c884b1bc8e43258c6471d92c4b22894961f914364b09c463525836231992c031184495fb88c1e4af7c35a9
  else
    if x < 25 then
      if x < 23 then
        0x265b70b29132cf85938995bbef6c4caadf7b226526fbc9132877de389919ba1724c89dd0af2641ee736932037398c98f5b9caa4c77dce4b2635ed9df131a36cee898cbb67644c62db3ae262e6d770131676bb6098adb5da64c53daec926286d75f9312b652e4988fb295e4c44d94ac2620eca52130e35b8b4986badc564c2fd1e99261668f479309b478a49847a3c4e4c1dd1a3a260d68d1b1304745ce4981da2e6e4c08d17152602e8b8992ff345bd097f3a2de24bf6d16ef25f9e8b7612fab4566097cfa2b2a4be4d159325f0e8ac812f6f455d097b1a2ad84bd2d1512
      else
        if x < 24 then
          0x26c7786a21362fc34f09b0be134a4d82f09a326be7613a135e7b09b09ae7d84ca4d70ec26326b3f612213593b09049ac3d847e4d5eec23c26ac75f4d13557afa589a9fd7c744d4cebe3626a375b389350fad9bc9a75d6c524d37eb6272698f594e134bbaca509a51d4a624d25ea52f2691752929347fa948c9a33d482a4d16ea40b26887500493437a801c9a0fd3f3a4d04e9f9b2680f4fc9133fba7e3899e5c3ec24cefe1f5e267670fad133a787d5c99bbc3d824cdae1ebf266a70e1c93347870dc9997c34a04cc8e1a482662f0d221330b868f09979c2cba4cb9e165b
        else
          0x273e08cd7939d8466689ce62332c4e6d11982273508cbf13960345a49caa1a2ce4e4f0d12127260688f93900132449c7a0991e4e3a04c85271b82641938d0131e49c62098ee4e2afe1752713ff0b993887f84909c3dfc2384e18fdfbc270afefda1383ff43e89c0dfa0524e03fd02627007e812937ebf40749beffa0364df4fd01226f8fe807137aff33f09bd1f99e84de2fcad426effe56613767f24e49badf926e4dd0fc71426e6fe3861371fdf6e49b89efb5e4dbbf342c26dc79a11936cbccf209b59e1b2a4da9f0d9326d1f86c493683c361c9b2fe1a9a4d94f0d4b
    else
      if x < 27 then
        if x < 26 then
          0x27a70ea2593d206c7c49e8a363de4f3f1a6f9279e0d37b93ce469bb49e6c34dd64f331a6e127980d36f93ca8692849e4e3493e4f241a49527908d24993c6c687e09e30343e04f12175f127878baf793c245d7649e0c2ebae4efd16d19277d0b68793bdc5b4309de82da084eee16cd127758b66393ba05b3109dca2d9784edf11d8c276e08ec213b58475649da623aae4ecd11d41276508e9f93b10472f49d82239764ebb11c9c275c08e4a13a8c468d89d40234644e9d11a29274d08d1393a50467b89d22233d44e8e119e1274588cef93a14466f89d04233744e7f119b1
        else
          0x280d18aea9405cc572ca0225e28a500e2f13b28059789c94020bc4bc9ff855b9a4ff92adcb27f99569a13fc0ab4b09fd4553aa4fe72a9cb27f093bf993f789dfa49fb64efbe4fd5277dc27e913bea13f309d9449f924ec8e4fc32764527e013b1d93ee89d6349f6e4eb164fb42758227d893abf13eac8d1149f50468764fa52343927d111a1793e708c5d49f32462d64f962316927c9918af93e348c2989f14461444f8422e9527c09174993dec8ba289ef045d0c4f721d7d127b78ebe793da475f149ecc3af864f631d7b927b00ebdb93d68752349eae3a9064f511d44d
      else
        if x < 28 then
          0x287ab7a21943bdad858a1d8d6c2450e66b45d2871b5a2994375aa234a1b4d510650d46a7fa2868b53fb1432da61d4a190d30e650c26926c285fb4932142e58d9d4a16cc6cd650b06008c2856b00421429d80164a148c00ae509e5eef5284daf779942617bba4a12abddce5089599a628432ccd1141f4f68c4a0f47b44e50713da2528371ed0d941a0f5b68a0ca7adac505f3aa6c282e1d53214164ea980a0ac754b050503a94d28269d4a194128ea500a08e7527050413a626281f1d311140e0d11a4a06a688ce502f3443128161a21394098c67b4a046633ca5020319e3
        else
          0x51977c46a28ca3e23314639ef3b0a316f79c851857b54628c13daa1145f1ecfd8a2f2f67e451737a4ea28b83d274945b5e9398a2cef48cc51647a46228ac3cd9614555e6ca0a2a4f3648514f79b2328a4ba0f614519d0790a280e8372513d741b7289bb9a3a944d1cd1cca262e68ca512b733d02894399e414495ccf10a244e6778511c72275288cb91399444dc68b0a220e3446510a719a82883b8cd014405be030a1fcdf00850f86f44d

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

def db : Database := MinorProducts.database 62545 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1381).map item

theorem count : rows.length = 1381 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 1,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4819,[(62577,false),(60504,true)]) ∧
    item 1 = (4820,[(62580,false)]) ∧
    item 12 = (4838,[(63170,true),(62133,false),(62086,false)]) ∧
    item 26 = (4860,[(64470,false),(62086,true)]) ∧
    item 213 = (5174,[(95785,false),(1,true)]) ∧
    item 1380 = (6962,[(519203,false),(362,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62545 by omega),
    MinorLinks.extend,MinorDictionary1909.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62545 := by
    by_contra! h
    rw [MinorDictionary1909.outside _ (Or.inr (show 62543 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1909

-- cert35 section ProductTrace1909
-- Generated by generate.py from 1909 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1909

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4819. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1909
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1909 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x14004f0138593013404c1648591012c04a1640049012058f011c0461638045011058d010c042163058b1628041010058900fc03e162003d00f058700ec03a161803900e0585161003700d8583160803500d058100cc03200c4030160002f00b802d00b002b00a857f15f802900a0027009857d15f057b009402415e80230088579008402015e001f007857715d801d007057515d001b00685730064018005c01615c8571005401415c056f004c01215b8011004056d003c00e003456c003056b002c00a15a80090020569001c00615a00050010567000c00215985650004000
        else
          0x2680991724098025c5c80258095171c094024c5c602480911714090023c5c4023808d170c5c2023008b02285c117005bf16f85bd16f05bb16e85b916e05b716d85b516d05b316c85b10224088021c08616c008502105af020c08216b8081020007f01f85ad01f407c16b007b01e85ab01e407816a807701d807501d05a901cc07201c407016a006f01b806d01b05a701ac06a169806901a05a5019c066019406416905a3018c062018406016885a1017c05e017405c168005b016859f01640581678057015859d0154054167059b16685991660597165859516500530148051
      else
        if x < 3 then
          0x3980e503900e317f40e203845fc03800df03780dd17ec5fa03700db17e40da03645f817dc0d8035c5f617d45f417cc0d603545f203500d317c40d203445f003400cf17bc0ce03345ee17b40cc032c5ec03280c917ac0c8031c5ea03180c503100c317a45e803080c103000bf179c0be02f45e602f00bb17945e402e80b902e00b7178c5e217845e0177c5de17745dc02d80b5176c0b402cc5da02c80b117640b002bc5d802b80ad175c5d617545d4174c0ac02ac5d202a80a917440a8029c5d002980a5173c0a4028c5ce02880a117340a0027c5cc027809d172c09c026c5ca
        else
          0x189062304fc13e04f413c188813b04e813904e062104dc13604d4134188013304c861f04c413004bc12e187812d04b061d04ac12a04a41281870127049861b0494124186812304886190484120186011f0478617047411c046c11a185861504641181850613184811704581150450611044c1121840111044060f043c10e183810d043060d042c10a04241081830107041860b04141041828609040c102040410018200ff03f80fd03f060703ec0fa181860503e40f818100f703d860303d460203d00f303c80f118040f003bc0ee03b40ec03ac60017fc0ea03a40e8039c5fe
    else
      if x < 6 then
        if x < 5 then
          0x199c17c05ec666199417a05e466405e0177198c17605d466205d0173198466005c817105c016f197c65e05b816d05b016b197416a05a465c05a0167196c166059465a0590163196465805881610580657195865519506531948651057c15e194015d057064f056c15a1938159056064d055c1561930155055064b054c15219281510540649192014f0538647053414c191814b052864519106431908641190063f18f863d18f063b18e863918e063718d863518d063318c863118c062f18b862d18b062b18a8629052414818a0147051862705141441898625050c1420504140
        else
          0x72069b071c1c61a681c50710699070c1c21a601c1070069706fc1be1a581bd06f06951a506931a486911a4068f1a381bb06e868d06e41b81a301b706d868b06d41b41a281b306c86891a206871a186851a101b106c068306bc1ae06b41ac1a081ab06a868106a41a81a001a7069867f06941a419f81a3068867d19f01a1068019f19ec19e067467a19e419c066c19a0664678066019719dc196065467619d4194064c674064819119cc67219c467019bc66e19b466c064018f063818d19ac18c062c18a062466a0620187061818519a4184060c1820604668060017f05f817d
      else
        if x < 7 then
          0x8682191b246c81b1c218085c6c608582151b14214084c6c408482111b0c210083c6c2083820d1b046c0083020b082820908206bf081c2061af820508106bd080c2021af020108006bb1ae81ff07f81fd07f06b907ec1fa1ae01f907e06b71ad81f707d81f507d06b507cc1f207c41f01ad01ef07b81ed07b01eb07a86b307a41e8079c1e61ac81e507906b1078c1e21ac06af07841e01ab81df07786ad07741dc1ab01db07686ab1aa86a91aa06a71a986a51a901d907606a3075c1d61a881d507506a1074c1d21a801d1074069f1a781cf07381cd073069d072c1ca1a701c9
        else
          0x1bb027709d86eb1ba86e909d427409cc2721ba027109c026f09b86e71b986e509b426c09ac26a09a4268099c2661b90265099026309882611b8c260097c25e097425c1b8825b0968259096025709586e10954254094c6e0094825109406df093c24e093424c1b7824b09286dd09242481b702470918245091024309086db09042401b6823f08f86d908f423c1b6023b08e82391b5c23808dc6d608d823508d02331b5423208c46d408c022f1b4c22e08b46d208b022b08a82291b44228089c6d008982251b3c224088c6ce08882211b34220087c6cc087821d1b2c21c086c6ca
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb582d51c342d40b4c70c0b482d11c2c2d00b3c70a0b382cd0b302cb1c242ca0b247080b202c70b182c51c1c2c40b0c7060b082c11c142c00afc7040af82bd1c0c2bc0aec7021c042ba0ae47000ae02b70ad82b50ad02b31bfc2b20ac42b00abc6fe0ab82ad1bf42ac0aac6fc0aa82a91bec2a80a9c6fa0a982a51be46f80a902a30a882a11bdc2a00a7c29e0a7429c0a6c29a0a646f60a602970a582950a502931bd42920a442900a3c28e0a346f40a3028b0a282891bcc2880a1c6f20a182851bc46f00a102830a086ef0a0428009fc27e09f427c1bb827b09e86ed09e4278
        else
          0xcb032b0ca87370ca43280c9c3261cd83250c903230c887350c843201cd07331cc831f0c787311cc072f1cb872d1cb031d0c7072b0c6c31a1ca83190c603170c587291ca03150c503131c9c3120c443100c3c30e0c347260c3030b0c283091c943080c1c7240c183051c8c7221c843040c0c7201c7c3020c043000bfc2fe0bf471e1c742fc0bec71c0be82f91c6c2f80bdc71a0bd82f50bd02f31c642f20bc42f00bbc7180bb87170bb42ec0bac2ea1c587150ba42e81c507130b9c2e60b942e41c482e30b887110b842e00b7c7100b782dd0b702db1c3c2da0b6470e0b602d7
      else
        if x < 11 then
          0x1d9037f0df87630df437c1d8837b0de87610de43781d8075f1d7875d1d7075b1d687590ddc3761d603750dd07570dcc3721d583710dc07550dbc36e1d5036d0db07530dac36a1d483690da07510d9c3661d4074f0d943641d383630d8874d0d843601d3035f0d7835d0d7074b0d6c35a1d283590d607490d5c3561d203550d507470d4c3520d443501d187450d3c34e0d3434c0d2c7440d283490d207431d083470d183451d043440d0c3420d047400d0033f1cfc33e0cf433c0cec73e0ce83391cf43380cdc3360cd43340ccc73c0cc83311cec3300cbc73a0cb832d1ce4738
        else
          0xf483d10f407910f3c3ce1e4078f0f343cc0f2c3ca1e383c90f2078d1e3078b0f1c3c61e283c50f103c30f087890f043c01e203bf0ef87870ef43bc1e183bb0ee87850ee43b81e107830edc3b61e083b50ed07810ecc3b21e003b10ec077f1df83af0eb877d0eb43ac0eac3aa1df03a90ea03a70e983a51dec3a40e8c3a21de87791de07770e843a01dd87750e7c39e0e7439c1dd039b0e687730e643981dc87711dc076f1db876d0e5c3961db03950e503930e483910e4076b0e3c38e0e3476a0e3038b0e287690e243880e1c3861da03850e107670e0c3821d983810e00765
    else
      if x < 14 then
        if x < 13 then
          0x10a04271eec7ba109842510904231ee442210847b8108041f107841d1edc41c106c7b6106841910604171ed44161054414104c7b410484111ecc410103c7b2103840d1ec440c102c7b01ebc7ae10284091eb4408101c7ac10184051eac404100c7aa1ea47a810084011e9c4000ffc7a60ff83fd1e943fc0fec7a41e8c3fa0fe43f80fdc7a20fd83f51e843f40fcc7a00fc83f11e7c3f00fbc79e0fb83ed0fb03eb1e743ea0fa43e80f9c79c1e6c3e60f9479a0f903e31e643e20f847980f803df0f783dd1e5c3dc0f6c7960f683d91e547940f603d70f587930f543d41e483d3
        else
          0x1fa847911e07e91fa047711d847511d07e711cc4721f9847111c07e511bc46e1f907e311b446c1f8846b11a87e111a4468119c4661f8046511907df118c4621f78461118045f11787dd1f707db117445c116c45a1f687d91f6045911607d7115c4561f58455115045311487d51144450113c44e1f5044d11307d3112c44a1f487d11f407cf1f387cd11244481f3044711187cb11144441f287c91f20443110844111007c710fc43e10f443c10ec7c610e843910e04371f147c410d84351f0c43410cc7c210c84311f0443010bc7c01efc42e10b47be10b042b1ef47bc10a8429
      else
        if x < 15 then
          0x13284c920644c8131c4c6131481813104c3205c4c2130481613004bf20544be12f481412f04bb204c8122044810203c80e12e84b912e04b720344b612d44b412cc80c12c84b112c04af202c4ae12b480a12b04ab2024808201c80620144aa12a480412a04a7200c80220044a612944a4128c4a21284800128049f1ffc49e12747fe127049b1ff449a1ff07fb1264498125c7fa125849512504931fe449212447f8124048f1fdc48e12347f6123048b1fd448a12247f41fcc488121c7f212187f112144841fc048312087ef1fb848112007ed11fc47e1fb047d11f07eb11ec47a
        else
          0x20fc83e149052320f4522148483c148051f147851d20ec51c146c51a146483a146051720e45161454838145051320dc512144451020d850f1438835143450c142c50a20d083320c85091420831141c50620c0505141082f140c502140482e14004ff20b44fe13f482c13f04fb20ac4fa13e44f813dc82a13d84f513d04f320a44f213c44f013bc82813b84ed209c4ec13ac82613a84e920944e8139c82413984e513904e3208c4e2138482213804df20844de137482013704db13684d913604d7207c4d613544d4134c81e13484d120744d0133c81c13384cd206c81a13304cb

private def selectorPage1 (_x : Nat) : Nat :=
  0x8601590563217c562158485e158055f217455e157485c157055b156885b15645582168859216055715585551550857154c55221585511540855153c54e1534854153054b1528549214c548151c85215185452144544150c8501508541213c54014fc84e14f853d213453c14ec84c14e8539212c53814dc84a14d8535212453414cc84814c8531211c53014bc84614b852d211452c14ac52a14a4844210c84214a052721048401498525

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 4 then
    if x < 2 then
      if x < 1 then
        0x501013d304e50137204d48133204c4812f204b4812b204a4812720494812320484811f20474811b2046481136043d010b404158101403f500f9403cd80ed6039d80e34037d00d96035500d23033900ca4031900c2402f900ba402e080b6202d080b2202c080ae202b080aa2028dc09f4027480994025500914023500894021c808520205007d401e50075401c5006d401a5006720190c05e6015a005420139804c20128804730110c041300f8c03c200e10036200c9002c600a1002440088801f30070c0193005c801430041000d3002500063001080004
      else
        0xafd02bb40ad582af60aad02a560a85029b60a5d029340a3d028b40a1d0281609f50279409dc8275209bd826b4099d02634097d02596095502514093502494090d823f408ed0237408cd0230308a9822280871821660841820c408198202407f901fa407d901f2407c081ee207b081e84079101e04077101d84075101d04073101c84070981be406e901b6406c901ae406a901a82069881a42068881a020678819c20661019440641018c40621018620610818220600817c405e10174405c1016c405a1016440581015c40561015440541014c4052101444
    else
      if x < 3 then
        0xfd903f150fb503e940f9503e140f7503d940f58c3d240f3903ca40f1903c240ef903ba40ed903b420ec883b020eb883ac20ea883a820e89839c60e59839060e29838640e09037e40de9037640dc9036e40da9036640d89035e40d69035640d49034e40d2cc34920d1c834520d0c834120cfc833b40cdd033340cbd032b40c9d032340c7d031b40c5d031340c3d030d20c2c830920c1c830520c0c830120bfc82fd20bec82f920bdc82f520bcc82f120bbc82ed20bac82e920b9c82e520b8c82e120b7c82dd20b6c82d920b5c82d340b3d02cb40b1d02c34
      else
        0x1599856061565c55541545054c515210544414f20538414d10530414ad452741485851d4146505154143d850b4141d0503413fd04fb413dd04f3413bd04ed213ac84e74138d04df4136d04d74134d04cd6132144c44130104bc412e104b4412c4c4ad412a504a541285049b6124e048d61225048631209047e411e90476411c90470211b8846c211a8846821198846241179045a41159045241139044a411190442410f9043a410d90432410b9042a41099042421088842021078841c2106884182105104104103104084101104022100083fe20ff083fa2
  else
    if x < 6 then
      if x < 5 then
        0x1c2d470831c1106fe61be906f461bc106e881b9106e041b7106da21b5906d151b3146c841b1886c421b0106be21af086ba21ae086b621ac906ae41aa186a621a89069b71a59469241a39068c21a28868641a10867c819e88676419c9066e419a186626197cc659619550651419350649419150641418ed8637418c5862d418a506254187d861b418558611418350609418150601417f505f9417c605eb6179d05e34177d05db4175d05d16172d85c1a16e605b1816ad85a74168d05a121675059671649058e416290588216188580615e98578215c9856c6
      else
        0x21e90877321cd086f421ad086742185885b6215d08534213d084b421158841420f50839420d8c832420b1882842091082042071081a22060881442039880a42019080241ff907fa41fe087f441fc107ec41fa107e621f8907dd51f5d87d341f4487cf21f3487c941f1c87c161ef507b941edc87b521ecc87b121ebc87ab41e91c7a041e71079751e4d078f41e2d078921e15078141df5077941ddc877521dcc877121dbc876d21dac876741d8d075f41d6d075741d4d074f41d2d074741d0d073f41ced073741cc5872d41ca5072541c85071b61c5947106
    else
      if x < 7 then
        0x27a509e72279489de7276909d64274909cf3272d09c83270989be426e909b6426c909ae426b089a842694c9a1426750999426550991426350989426150981425f50979425d50971425b5096942595095f6256d095742545894f2252d0947425148943224fd093b424d58930524b1092842498892422488892022478891a42459091242440890e224254903623f948fc223e108f4423c108ec423a108e44238108dc4236108d44234108cc4231988c2422f188b6622c908ae422a908a64229088a222279089a42259089242240888e22229088642209087e4
      else
        0x2d6d0b5742d4d0b4f42d2d0b4742d0d0b3f42cf0cb3842cd10b3042cad4b2742c8d0b1f42c6d0b1742c4d0b0f42c2d0b0742c0d0aff42bed0af742bcd0aed62bac8ae922b950ae322b7d0adb42b5d0ad342b358ac762b0d0abf42aed0ab652ac90aac62aa88aa822a910aa042a710a9752a4d0a8f42a2d0a85629fd8a79629d50a71429b50a694298d8a5f4296d0a574293e0a49629150a41428f50a3b228d94a31528b50a29428950a21428750a1b228648a17228548a13228358a076280589fd427e509f7227d489f3227c489ed4

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x108d98769003b2721dbcc0f2b3879950420be2105d0f32a084124420861e6541081088406c3b77820691103458798d83cbca1e5180f2e887e23c3f11a1e5c00f2e48794303b4521f7af0fbd68765903b4521f7790fbb987ddc43eed61d9b20fbaf87dd743b24e1da1e0ed1087dd7c3eeba1d9280eca58767903e16e1f0b50ecca07b8fc3dc7a1d9600f6e887b72c3dba81e5710f6c207b5a43dac61e5700eca087b4fc3da7a1d9300f69887b4ac3b2701d9330f69487b48c3b1541ed010f67d8795983cac61e50c0ec5d87a3a43d1c61d8aa
        else
          0xf233078f543b8541e2a114b188a58ac3b72c1e239143b38a1d943b6681e1bd13e4789f2343b5c01e1bd13c7889e3ac3bbc41e15b138fb89c7d43b5281e13f0eedd0775fc3c1281e033130678983343b4401dfd712c2489610c3b3ac1df7f12948894a2c3b33c1de71122178910b43b2501de2b11edb88f6d43b1e0237d911be98763143bb881ddc311bec88df4c3b1841dd750eec40887c4443d61dc9c0ee66888464442262211111085876f503b99a220271101288807c4403a220171100a8771603b8561d9640edec88470442376211b9
      else
        if x < 3 then
          0x16e8c8b744c3b154000fd16e808b73ec5b9f22dcf30ec550003c45b9e22dceb0ec550003645b9c22dcdb0ec550002745b9422dc9b16e4c8b724c3b1540009116e488b722c3b1541d8ad000488b72380010a2dc8916e418762a83b1562dc8716e42800210000f22dc8116e3d8762a8000da2dc7916e398762a8000aa2dc6916e318762a80007a2dc5916e298762a8000621d8aa001988762b03b15600030000128762a83b156000240000c8762a83b156000180f1198792c057b6e2bdb515ed78af6b457b4e2bda50f1940af63c57b1a1df7f
        else
          0xec588012ec5bee81d8b116fbc8b7dcc003741d8b10005f0762c400164000a70ec580762c40014c1d8b10004d0762c40011c1d8b1000410762c4000ec1d8b1000350762c4000bc1d8b1000290762c40008c1d8b10001d0762c40005c1d8b1000110762c40002c1d8ab16f678b7b345bd8e2dec50009c0762ac5bcde2de6d000780762ac5bcbe2de5d0006c0762ac5bc7e2de3d16f1b8b78d4001680009116f088b782c3b1540007916f008b77ec3b1540006d16efc8b77cc3b1540012116e988b74ac5ba522dd230ec550004545ba422dd1b
    else
      if x < 6 then
        if x < 5 then
          0xec5e8b9fc45cfd600330000848b9d845ceb61d8ba001f88762f03b176000f00ec5d8003903b176000d81701f8b80f40044e1d8b00ec588b80445c016001de0ec588b80245c006001d20ec588b80045bff6001c60ec588b7fe45bfe6001ba16ff78b7fb40035e1d8b00ec588b7f445bf960023e0ec588b7f045bf76002260ec588b7ee45bf660021a0ec588b7ec45bf560020e0ec588b7ea45bf46002020ec588b7e845bf36001f60ec588b7e645bf26001ea0ec588b7e445bf16001de0ec588b7e245bf06001d20ec588b7e045bef6001c6
        else
          0xec608bb0045d7f6001f6000f58bafdc5d7ea1d8c0000e98baf9c5d7ca1d8c00ec5f8baf9c5d7ca004d2000e38baf7c5d7ba1d8c0000dd8baf5c5d7aa1d8c00ec608baf045d7762ebb9175d98008c80041e2eb8f175c68763003b1822eb91175c58008383b1822eb89175c1800808003ee2eb7f175be876300003d62eb77175ba8763003b1822eb79175b98007a80035e1d8c00ec608006b8009461d8be000d18763003b182001a2000cb8763003b18200196174ab8ba554000161d8c00ec5d8ba41c5d20a001440ec5d8ba3dc5d1ea0012c
      else
        if x < 7 then
          0xec618bbffc5dffa2eff7177fa8009e03b1862efb7177da8bbebc5df5a2efa7177d28009505df3e2ef9d177cb8bbe5400a921d8c40ec618bbe7c5df3a2ef97177ca8009203b1862ef3f1779e8bbcdc5de6a002781774b8bba54009721d8c40ec618bb99c5dcca2ee5f1772e8006505dcae2ee55002448763103b1862ee571772a8006203b18a2ed1917689800fe00008a2ec79176398763083b18a2ec7917639800d10000721d8c20ec62800ce03b186000380ec628bb1645d8a600314001078bb03c5d81a1d8c0001018bb01c5d80a1d8c0
        else
          0x18de98015243b1dc1d8f118dec8c6f4c00490000f90ec780763bc007f0004c5187f38c3f9461fbe30fdd0ec700006e461fb230fd30ec6f07637c61f6e30fb5000ca0012e461eee30f750ec7007638461eb230f530024a07635460992304c3182608c12ec002701d8d51825c8c12cc0025800085181bf8c0df43b1a800079181bb8c0dd43b1a81d8d5181bc8c0dcc000f00015d1813f8c09f4604ee302750ec6a0004b46046e302350ec6a0002746022e301150ec6a07634c6022e30115001ce0001e4601ee300f50ec6a0763540061a30056
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x13c0764b46bb7235db3001e400080c6b5fe35afd0ec940764a46b60235afb001010007dc6b5ee35af50ec940764a46b5f235af3000fb0006ec6b53e35a9d1ad4b8d6a543b2501d9291ad348d698c6b4c235a5b000cb0764a46b4b235a53000c50006ec6b33e3599d1accb8d66543b2501d9291acac8d654c003143577f1abbe80026c6aeee357750ec940d5cdc6ae6a0006b0ec940005146ac02355fb0ec9107648c6abee355f50009c0764946a972354b3001b60005746a732353930ec910763c4637d231be318df08c6f6c004a831bd9
        else
          0xec980d827c6c13a001f30ec980764bc6c13e3609d002790d819c6c0ca0019f0ec980d815c6c0aa001870ec9800052c3b2600013f0ec980764bc0087c001330ec980764bc00864001270ec980764bc0084c000eb0ec980764bc007d4000df0ec980764bc007bc000d30ec980764bc007a4000c70ec980764bc0078c0008b0ec980001fc3b2601d92f001bf0001cc3b2601d92f001b900019c3b2601d92f001b30000ac3b2601d92f0019500007c3b2601d92f0018f00004c3b2601d92f001890009846c00235ffb0ec950764ac6bf6e35fb5
      else
        if x < 11 then
          0x1b19d8764c83b2663633f1b19e8002a00013a363391b1998764c83b266363371b19a80027000242362311b1158764c80022a362291b1118764c800212362211b10d8764c8001fa362191b1098764c800152361c11b0dd8764c83b26a000a91b0df0001843b2641d933000300001543b2641d9330002a0001243b2641d933000240764cc6c2de3616d000180764cc6c2ce36165000120764c46c2a23614b001650d84dc6c26a002a70ec980d845c6c22a002a70ec980d82fc6c17a001f30ec980d82dc6c16a001e70ec980d82bc6c15a0020b
        else
          0x2798764f83b28236c611b62d8007c83b28236c591b6298007980033e1d940000d58765003b27e004aa000cf8765003b2820019e0eca08006483b27e004920eca08dabc46d5d636ae91b5718001c83b28236ad11b5658dab246d5860008a0eca08daac46d55636aa91b5518001c83b2663642f1b2168d909c6c84a001680ec998d907c6c83a364171b20a8005703b266363a71b1d2800450008123639f1b1ce8764d03b2663639f1b1ce8004203b266363971b1ca8003f03b2663634f1b1a68003003b266363471b1a28002d00015236341
    else
      if x < 14 then
        if x < 13 then
          0xecaa8de4e46f2660015c0002a8de09c6f04a1d9540eca98de07c6f03a00348000908765500082a1d9520008a8765503b2aa00114000848765503b2aa377711bbb58003c06e6a23734b1b9a48dcd0c3b2941d9451b6e88db72c0047c1d9411b65c8db2cc0048c1d9411b6588db2ac004d41d9411b6548db28c004bc1d9411b64c8db24c0048c36c871b6428007fc3b2801d93f000ff8db2203b28236c811b63d8007c86d8ee36c75000f38765003b28236c791b6398007983b28236c711b6358008286d8ce36c65000ff8765006d8c236c5b
        else
          0x1c2be80124870aee38575000c387659070ace38565000cf87659070aae38555000c38765903b2ae37c3f1be1e8008980043637c391be198765583b2ae37c371be1a8008683b2ae37bef1bdf68006b83b2ae37be71bdf28006883b2ae37bdf1bdee8006583b2ae37bd71bdea8006283b2ae37bcf1bde68008f83b2ae37bc71bde28008c80044e37bc11bddd8765580043637bb91bdd9876558003be1d9560ecab800778003a61d9560ecab8007480038e1d9560ecac8013183b2ae001c6000d18deda46f6c61d9560ecaa8de5046f27600168
      else
        if x < 15 then
          0x1e54b8f2a543b358001891e52b8f29543b3583c8571e42a8000e43b3581d9ad1e42c8f214c000701d99f1e01b8f00d47805e3c02d000ba07667c77eee3bf751dfb78efdb477ece3bf650008407667c77ebe3bf5d1dfab8efd54001f81d99f1ddfb8eefd4000d83b9611dcad87666871bb238dd3000c48765b83b2e238dd91c6e98012203b2ca386511c325800b2870c6e386350015387659070c2e3861500153876590004d61d9640ecb18015a8004be1d9640ecb1801578004a61d9640ecb180154870afe3857d000c98765903b2c63857f
        else
          0xed100002748783243c130ed0d07686c8756e43ab5000b407675c7e82e3f4150013c07675c7e7ae3f3d500124076764007901d9d7000640f50647a826002a70ecd90f4f647a7a6002a70ecd90007fc7a6023d2fb0ecd90766cc7a5ee3d2f5000f90007fc7a5c23d2db0ecd90007cc7a5b23d2d30ecd90766cc7a56e3d2b51e9578f4ab40033c1d9b31e95b8f4ad40093e3d2aa0ecd98f4a5c7a52a001860ecd98f415c7a0aa00066000e88f2bfc795fa1d9ac0ecd68f2ae47956600188000e88f2a7c7953a1d9ac0ecd580074479534001c5

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x22d0691681c8b40a1da400004891423c8a11a1da300ed189142248a106000840ed15913edc89f6a44faf227d6913e9c89f4a002a4226409131ec000e21da2a0ed1491308489836002be0ed14912f64897a6002460ed14912de4896e6004ff225b7112c5c8962a001e70ed140768a48958244abb2255c912acc0030c1da232237b911bd4004901da252234c911a4c00a9044519222898003e43b4441da21220e491070c88382441bb000e307688488372441b3000dd00089c8826e441350ed100007ac881ee440f50ed100006ec8816e440b5
        else
          0x250789283ac941cc49f3f24f9e927cdc93e6a49f2f24f96876a203b4e248611243058008380038e485df242ee8769c000376485d7242ea8769c03b4e2001ae000c58769c09079e483cd0003b920f1c9078a1da700ed2e91cf848e7b6473d9239e9800a90001a21da5c0ed20917ac48bd5645ea922f51917ad83b48245eb922f59917ac48bd5645ea60ed20917a248bd0645e8122f3d9179d83b48245d7922eb99175c48bad645d6622eaf9175748baae45d5522ea79175343b4801da4122e989174ac8ba4c1da4122e9091746c8ba2c45a0f
      else
        if x < 19 then
          0x278e093c6ec9e3724f1b300096076b849e1824f0bb0005a0002449e11e4f08d0ed700005149debe4ef5d0ed700002449dc1e4ee0d0ed700001c496dc24b6db0ed5112bee495f664afb1257d58015843b5241da95257dc92becc95f624afab00130076a5495f524afa3257d092be6c95f324af93257c892be2c004a81da95257c492be0c95f024af7b257bc92bdcc004901da952570c92b84c95c224ae0b2570492b80c003281da95255e492af0c957824abbb0000a076a4c956de4ab6d00196076a2c94a0e4a505001520009443b5141da89
        else
          0x2da0496d00cb68025b3fb0009c076e54b67025b37b00072000334b66be5b35d2d9ab96cd543b728001512d8c796c6343b728000e52d87f96c3f43b7281db352a1f0950f6c004c01db352a1e0950eeca8772543b300124150cfca867a002610ed9a076cd4a8212541032a0809503ec001a81db352a07c9503cc00190001f128eeb9477543b62051d6f28eb68006143b6201daeb27e6793f334003581daeb27e5b93f2d4003104fa2127d0d8000843b5d41daed27d1093e86c006401dae1278ec93c74c9e3a24f1cb278e493c70c002701dae1
    else
      if x < 22 then
        if x < 21 then
          0x2fa398007980030e1dbd40edea8006183b7aa5f2592f9298000180007a1dbc60eddc977544bba965dd492eea1977504bba76002e000020876ee0005625d8212ec0d876eb8baf625d7ab00122876eb8b77be5bbdd00070876e703b72e5b9072dc8296e3fcb71fa001f60edcb96e23cb711a5b8872dc428006b83b732001a32dc3e00062cb70c25b85b2dc2c96e14c3b72c005332dc1f96e0f43b7301db972dc1f96e0f4004640020f2dc0896e02c3b72c1db972dc0796e0340041c001eb2dbfc96dfcc3b72c001a32dbc096ddec3b72c1db95
        else
          0x32b9b995cd4005aa1dc38001408770e03b8666534f329a6994d08ca2a26514b328a499450c3b864651413289d9944e4ca2661dc320ee1098f344c79960023e000e3877080003761dc20000ae98e2e4c71661dc1a00090877068002121dc1a0ee0d800420001fa1dc1a0ee0e800ff03b8366385f31c2e8003603b8366385731c2a8003303b80a62151310a5988524c4286002e0000808770103b7da60ca9306519832b8bf6a25fb4b2fda497ed0cbf6825fb3b0edeb17e5bcbf2da5f9672fcb2876f603b7aa5f4992fa498009183b7aa5f479
      else
        if x < 23 then
          0x3781e800afc3b9981dccd3777c9bbbcc003cc0020b377779bbbb43b9981dccd377609bbaec0033c1dccd377509bba6cddd326ee93000c3077334009566ee89377419bba303b99a6ee91377459bba24ddd06001aa0ee669bb744ddb960043f376ea077334006fe6ec3c0ee669bb104dd8760007e0ee619b9c1cdce0a6e6ff3737e800710003726e699373498773083b9726dc5136e259b7124db886001800004e9b60dcdb06a1dcb80ee2999dd3ccee9a6774733ba299dcfccee7a0029c33a7099d36c003a21dc520ee1c995d44cae96002e0
        else
          0x3dab49ed58c003f41dd753daac9ed54c003c41dd75000e50775d4003641dd75000cd0775d4003041dd75000250775d4000641dd750000d000a9cf5e6e7af350eeb60775b4f5d027ae7b000ff07759cf549e7aa4d0014e077594f4aa27a54b0011f00086cf4a6e7a5350eeb200086cf486e7a4350eeb200080cf483e7a41d0eeb200074cf47be7a3dd0eeb207757cf409e7a04d000c0000574f40727a0330eeaf077584f40727a0330022e000574f3b7279db30eeaf0774a4ea4327521300092077444e7aa273d4b39ea49cf50c005386f03f
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0xeed300062c3bb4c001093eeaf9f75743bb481dda5000721f4804fa3f67d1f93e8f9800aec3bb247d1c13e8dd8009cc3bb247d0293e8118004ec3bb240010b0eec907764c002141dd930007900036c3bb241dd930006d077624f94b27ca53000f11f0a24f85067c2813e13d9f09e4f84e61dd7e0eec09f04a4f82467c12e0eec09f0464f82267c11e3df079ef834f7c0e7be050eec0000184f6ce27b66b0eebb000154f6cd27b6630eebb000124f6cc27b65b0eebb0000c43baec7b5bf3dade8009cc3bae81dd753dabc9ed5cc004241dd75
        else
          0x40367a01b34001561ddd0000498777403bba2000924035fa01af4000f61ddd00eee1a006dd0036a801af400d68009503bb868006740032800650fff527ffa3000828777083bb8a7ff293ff918010103bb8a7fee93ff71800f500005a7feb13ff558777080008a1ddc20eee09ff844ffc16002ba0eee09ff824ffc06002ba0eee09ff804ffbf6002a23fef39ff794005161ddc00012d877700ff9ae7fcd5000c1877700ff39e7f9cd3fce39fe7143bb781ddbd3fc789fe3acff1d27f8e33fc7b0776f4ff1327f8933fc4f0006bc3bb4c001a3
      else
        if x < 27 then
          0xeef80777bd05d6e82eb50024407778d0478e823c50009c07778d0477e823bd411dba08ed4002581dde34117ba08bd5045de822ed0006c000245045228228b0eef1077795045228228b001c80001b5044f2822730eef107778d043ce821e50000c0005a50433282193410c8a0862c3bbc400139410a4a0850c3bbc4000a941014a0808c3bbc40009141008a0802c3bbc41dde500048a080383bbc681f6740fb28000603bbc681f5f40faea07d5d03eaa0000c0eee8a02205010f6001e24043ba021d4003c61ddd00eee8a021e5010e6001e2
        else
          0x45c2da2e165170a60018a45b4ba2da540014e8b68f45b468779c116c8e8b6450003b8779c0002a28b51145a858779a8002d28b2a9459518779a91059e882cd000b5877910002a61de440ef228005491057e882bd0009d8779103bc5686ee7437728009510dcd286e630012a8778a83bc5686cb74365a8003e00020a1de2a0ef158004103bc5686c774363a8003e0001da86c71436358778a83bc3685eef42f768008490bdd285ee3001098778690bdb285ed3000fd8778683bc3a001fb42f6b0778750b83285c13001b10006b505d9e82ecd
    else
      if x < 30 then
        if x < 29 then
          0xef77800429244fe9227d4913ba489d43bdb01ded948fa0a47ced23e6291f2b48f9b24374521b9690dc9486e1877b18003561dec247a0fa3d074005761dea000136a2fc4517e161de720ef39a2fb1d17d8a002840ef39a2f09d1784a000d400113a2e89d1744a1de700ef37a2e89d1744a0052600107a2e83d1741a1de70000f5a2e7dd173ea1de700ef38a2e7e5173e6001ea00107a2e43d1721a1de700ef38a2e445172160020e0ef38a2e3e5171e6001ea000e3a2e2dd1716a8b8af45c568779c03bce28b86945c318006583bce28b861
        else
          0x84000275385729c2b30efbf077dfd3800e9c0050003c077dfd37f7e9bfbd4dfdba6fed4000781df53001b125a9052d476002d30ef91077c8d2d47e96a3d00169000a2c3be441df2300145077c8d2d3ae969d500121077c8d2d04e9682500085259b852cdb6966d94b36980012c3be449643f4b21ea590dd2c86a1df200ef85a53f3d29f9a0023e0ef85a53edd29f6a0021a000ef877c28003a61df0a000dd877c28002421df080008a877c2126ba2935cb00145877bb92689293443000b5877bb92687293433000a9877bb8002161deee
      else
        if x < 31 then
          0xb5878018001aa1dfd60efeaa88b2544586002320efea80134d44508a090f504868008ac3bf78a0907504828008ac3bf78a08df5046e80078c3bf781dfbb5046fa82374009c41dfbd5046ca8234c003c4a066f5033680024c3bf78001e74eb7ca75bcc3bf241df934eb77a75bb400414001e74eb6ca75b4c3bf241df934eb6ba75b54003cc1df934ea33a75194000e41df934ea13a75094000e4001b94e77ba73bd43bf18001954e763a73b143bf181df8b4e763a73b14009281df8d4e634a7318c000881df7f4e1bba70dd5386de9c36d
        else
          0x5b33280008c3c220b66575b32a80002c3c220000e50f08507842c001c81e10b0006c07842c00198b364759b228005ac3c1c0b361759b0a80048c3c1c00010b0f07007834c00188addb756edaab76bd5bb5aadda756ed28782003c076a964f54b26800b280054ea961954b098780e952a52a9523000f98780e83c0660053f545a80780cd5158ea8ac5000e30780cc0098ea8ac20f019aa2afd5157aa8ab75455a8006e951152a88a3000538780c8008baa8739543998780b800152a8627543128780c0008baa84b9542598780b94a7a2a53cb

private def payloadPage2 (x : Nat) : Nat :=
  if x < 34 then
    if x < 33 then
      0x12a07856d7862ebc3155e187af0c3400328bc1515e0a58003b43c2b4ba3f75d1fa800a8c3c288ba3e75d1f2800a2c3c2881e145001212e784573c16b9e095cf018784f973bc2b9ddb5ceecae774c3c27c1e1115b484ada40c00404001d35b473ada3943c220001bb5b46bada3543c220001f75b43fada1f43c2201e1115b434ada18c003a4001a30f088078444003441e111000cb00062c3c2201e111000c52d9b3d6cd9a000775b363ad9b143c220b669f5b34e80014d6cd2eb66950f0882d99fd6ccfa0003b5b33bad99d43c220b6667
    else
      0x6389cb1c4cc000f61e2120f0f680169589fe2c4feb627fb0787b589fd2c4fe30015800139589dc2c4edb0f0f50787b589db2c4ed3000f231397d89cba001856272bb139543c3d81e1bd6116cb08b4d845a2c22cb0009c0786f5841f2c20f361078b083ac000300015161037b081b43c3780008560f87b07c343c3780007960f83b07c143c3781e1835f29baf94d4003f41e1835f297af94b57ca4ebe525000f12f8c257c606000ab0f0c107860d7c5bebe2dd000312f2fdd797ea000a10f0b607856d7894ebc4a55e24faf12757892ebc495
  else
    if x < 35 then
      0x74fa3ba7d1400538002730f1f8078fc4004e4e666f733368006ac3c7a8002b10f15c078ae5a7842d3c1b00152001695a7832d3c130f15b078ae5a7832d3c130015234e79da73ca001310f15c078a85a3892d1c4368e20b470ec004641e2a168dc4b46e0da3702d1b7b000d13465bda32da0008f0f15033611d9b08a0016b0f1360789b59b042cd81b0009107893c00b4acbbef65df6b2efc997272cb933000b08789383c472ca0d965069b2834594196002540f1198002f83c4660009a0f109b1cf7d8e7ba001e2639bcb1cdcc003361e212
    else
      if x < 36 then
        0x2340793d4002d2fbcc4000aabe0525f02861e4ca0f265be049df024a001300f25fbde13def09af78427bbf0bddf6deefb2f77d30f25f0792cded89ef6c4d0014e0792c5ecd92f66c3001190792c5ecce2f666b000d73d4025ea006002130f24f3d3625e9b06000ab0f24f0791ede481ef240d001650007cde45d2f22e30f23d0791d5e3612f1b03000e2000715e354ef1aa50f23a07919de209ef104d000c00002a5e1892f0c430f2330790e5d9df2ecef30003d000255d5612eab030f20907904dd55ceeaae500038078fedd3e9ee9f4d
      else
        0x3f611dfb08a002d30f284000b55fa692fd3430f281000afdf9c5efce2d0f2803f353df9a9a0020b0f28000089df868efc3450f27c00077df85defc2ed0f27c0005a5f7992fbcc30f2790793d5f7992fbcc3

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

def leftover : Clauses := (List.range 764).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1381 then (item (selector i)).2
  else remaining ((selector i - 1381) % 764)

def suffix : Clauses := (List.range 2145).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 764 ∧ suffix.length = 2145 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1381) % 764,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 764)),rfl⟩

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
    [[(62577,false),(60504,true)],
     [(62580,false)],
     [(60501,false),(62577,true),(62580,true),(60509,true)],
     [(62086,false),(62129,true)],
     [(63101,false),(62086,true)],
     [(63104,false)],
     [(62131,false),(63101,true),(63104,true)],
     [(63121,false)],
     [(63124,false),(60567,true)],
     [(60501,false),(63121,true),(63124,true),(60569,true)],
     [(63125,false)],
     [(63128,false),(60567,true)],
     [(60572,false),(63125,true),(63128,true)],
     [(63134,false)],
     [(63135,false),(60501,true)],
     [(60568,false),(63134,true),(63135,true),(60576,true)],
     [(63153,false)],
     [(63156,false),(62129,true)],
     [(62136,false),(63153,true),(63156,true)],
     [(63170,true),(62133,false),(62086,false)],
     [(63170,false),(62136,true)],
     [(63205,false),(62092,true)],
     [(63208,false)],
     [(63210,true),(62131,false),(62088,false)],
     [(63210,false),(63205,true),(63208,true)],
     [(63262,false),(60581,true)],
     [(63263,false)],
     [(60592,false),(63262,true),(63263,true)],
     [(63578,false),(60572,true)],
     [(63579,false)],
     [(60618,false),(63578,true),(63579,true)],
     [(60658,false),(60581,true)],
     [(64430,false),(60658,true)],
     [(64431,false)],
     [(60564,false),(64430,true),(64431,true),(60688,true)],
     [(60687,false),(60563,true),(64430,true),(64431,true)],
     [(64437,false),(60592,true)],
     [(64440,false)],
     [(64441,false),(60658,true)],
     [(64444,false)],
     [(60633,false),(64437,true),(64440,true),(64441,true),(64444,true),(60692,true)],
     [(64470,false),(62086,true)],
     [(64471,false)],
     [(60594,false),(64470,true),(64471,true),(60692,true)],
     [(62086,false),(62180,true)],
     [(64582,false)],
     [(64583,false)],
     [(62176,false),(64582,true),(64583,true),(62184,true)],
     [(62092,false),(62194,true)],
     [(66373,false)],
     [(66376,false),(62086,true)],
     [(62235,false),(66373,true),(66376,true)],
     [(67597,false),(60567,true)],
     [(67600,false)],
     [(60894,false),(67597,true),(67600,true)],
     [(67617,false),(62180,true)],
     [(67620,false)],
     [(62250,false),(67617,true),(67620,true)],
     [(67630,false),(62086,true)],
     [(67631,false)],
     [(62250,false),(67630,true),(67631,true)],
     [(62250,false),(62131,true)],
     [(60902,false),(60572,true)],
     [(67801,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1909

-- cert35 section SumBatch1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1909 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
open Maths.Counterexample
open MinorDictionary1909 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1909 (db)
open ProductTrace1909 (selector remaining)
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
  4819 ≤ q.core ∧ q.core ≤ 6963 ∧ q.index < 764 ∧
    selector (q.core - 4819) = 1381 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4819 ≤ n ∧ n ≤ 6963 ∧ selector (n - 4819) = 1381 + k ∧
    ProductTrace1909.row (n - 4819) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1909.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 764))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1909.truth base B r) ProductTrace1909.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1909.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1909.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumOrder1909
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1909

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 1)) ++ (List.range' 3 3 ++ (List.range' 6 1 ++ List.range' 7 1))) ++ ((List.range' 8 1 ++ (List.range' 9 1 ++ List.range' 10 1)) ++ (List.range' 11 1 ++ (List.range' 12 3 ++ List.range' 15 1)))) ++ (((List.range' 16 1 ++ (List.range' 17 1 ++ List.range' 18 1)) ++ (List.range' 19 1 ++ (List.range' 20 1 ++ List.range' 21 1))) ++ ((List.range' 22 1 ++ (List.range' 23 1 ++ List.range' 24 2)) ++ (List.range' 26 1 ++ (List.range' 27 1 ++ List.range' 28 1)))))

def packet1 : List Nat :=
  ((((List.range' 29 1 ++ (List.range' 30 1 ++ List.range' 31 2)) ++ (List.range' 33 1 ++ (List.range' 34 1 ++ List.range' 35 1))) ++ ((List.range' 36 1 ++ (List.range' 37 1 ++ List.range' 38 1)) ++ (List.range' 39 1 ++ (List.range' 40 1 ++ List.range' 41 1)))) ++ (((List.range' 42 1 ++ (List.range' 43 1 ++ List.range' 44 1)) ++ (List.range' 45 1 ++ (List.range' 46 2 ++ List.range' 48 1))) ++ ((List.range' 49 28 ++ (List.range' 77 34 ++ List.range' 111 8)) ++ (List.range' 119 23 ++ (List.range' 142 16 ++ List.range' 158 11)))))

def packet2 : List Nat :=
  ((((List.range' 169 5 ++ (List.range' 174 5 ++ List.range' 179 4)) ++ (List.range' 183 11 ++ (List.range' 194 3 ++ List.range' 197 38))) ++ ((List.range' 235 26 ++ (List.range' 261 24 ++ List.range' 285 1)) ++ (List.range' 286 1 ++ (List.range' 287 10 ++ List.range' 297 19)))) ++ (((List.range' 316 14 ++ (List.range' 330 2 ++ List.range' 332 1)) ++ (List.range' 333 4 ++ (List.range' 337 8 ++ List.range' 345 10))) ++ ((List.range' 355 4 ++ (List.range' 359 2 ++ List.range' 361 5)) ++ (List.range' 366 3 ++ (List.range' 369 5 ++ List.range' 374 2)))))

def packet3 : List Nat :=
  ((((List.range' 376 2 ++ (List.range' 378 8 ++ List.range' 386 2)) ++ (List.range' 388 6 ++ (List.range' 394 2 ++ List.range' 396 2))) ++ ((List.range' 398 7 ++ (List.range' 405 1 ++ List.range' 406 6)) ++ (List.range' 412 4 ++ (List.range' 416 2 ++ List.range' 418 5)))) ++ (((List.range' 423 5 ++ (List.range' 428 10 ++ List.range' 438 1)) ++ (List.range' 439 2 ++ (List.range' 441 2 ++ List.range' 443 1))) ++ ((List.range' 444 5 ++ (List.range' 449 2 ++ List.range' 451 1)) ++ (List.range' 452 2 ++ (List.range' 454 8 ++ List.range' 462 3)))))

def packet4 : List Nat :=
  ((((List.range' 465 3 ++ (List.range' 468 3 ++ List.range' 471 2)) ++ (List.range' 473 2 ++ (List.range' 475 2 ++ List.range' 477 10))) ++ ((List.range' 487 1 ++ (List.range' 488 1 ++ List.range' 489 4)) ++ (List.range' 493 5 ++ (List.range' 498 1 ++ List.range' 499 2)))) ++ (((List.range' 501 11 ++ (List.range' 512 4 ++ List.range' 516 4)) ++ (List.range' 520 1 ++ (List.range' 521 8 ++ List.range' 529 2))) ++ ((List.range' 531 3 ++ (List.range' 534 3 ++ List.range' 537 6)) ++ (List.range' 543 7 ++ (List.range' 550 7 ++ List.range' 557 14)))))

def packet5 : List Nat :=
  ((((List.range' 571 2 ++ (List.range' 573 5 ++ List.range' 578 7)) ++ (List.range' 585 4 ++ (List.range' 589 2 ++ List.range' 591 13))) ++ ((List.range' 604 3 ++ (List.range' 607 1 ++ List.range' 608 1)) ++ (List.range' 609 1 ++ (List.range' 610 2 ++ List.range' 612 5)))) ++ (((List.range' 617 2 ++ (List.range' 619 5 ++ List.range' 624 1)) ++ (List.range' 625 7 ++ (List.range' 632 1 ++ List.range' 633 4))) ++ ((List.range' 637 4 ++ (List.range' 641 6 ++ List.range' 647 6)) ++ (List.range' 653 2 ++ (List.range' 655 1 ++ List.range' 656 1)))))

def packet6 : List Nat :=
  ((((List.range' 657 3 ++ (List.range' 660 5 ++ List.range' 665 3)) ++ (List.range' 668 1 ++ (List.range' 669 1 ++ List.range' 670 3))) ++ ((List.range' 673 4 ++ (List.range' 677 15 ++ List.range' 692 2)) ++ (List.range' 694 3 ++ (List.range' 697 3 ++ List.range' 700 1)))) ++ (((List.range' 701 4 ++ (List.range' 705 5 ++ List.range' 710 5)) ++ (List.range' 715 3 ++ (List.range' 718 2 ++ List.range' 720 1))) ++ ((List.range' 721 2 ++ (List.range' 723 2 ++ List.range' 725 3)) ++ (List.range' 728 5 ++ (List.range' 733 1 ++ List.range' 734 2)))))

def packet7 : List Nat :=
  ((((List.range' 736 1 ++ List.range' 737 2) ++ (List.range' 739 1 ++ List.range' 740 2)) ++ ((List.range' 742 2 ++ List.range' 744 2) ++ (List.range' 746 2 ++ List.range' 748 2))) ++ (((List.range' 750 1 ++ List.range' 751 2) ++ (List.range' 753 2 ++ List.range' 755 3)) ++ ((List.range' 758 2 ++ List.range' 760 2) ++ (List.range' 762 1 ++ List.range' 763 1))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 764 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumColumns1909
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1909

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62175,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62301,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62176,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62302,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨62177,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨62095,![0,1,2,5,3,4]⟩,⟨1,id⟩,⟨62087,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨62178,![0,5,1,2,3,4]⟩,⟨62128,![0,1,5,2,3,4]⟩,⟨62096,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumPilot1909
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1909

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 4,[⟨0,4821,4,true,true,60501⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60570,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 3,[⟨1,4822,5,true,false,62086⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def groups54 : List Group :=
  [⟨.face 2,[⟨235,5404,5,false,false,18⟩]⟩,
   ⟨.face 3,[⟨236,5407,5,false,false,24⟩]⟩,
   ⟨.face 5,[⟨237,5408,5,false,false,36⟩,⟨238,5409,6,true,true,60569⟩]⟩,
   ⟨.face 6,[⟨239,5410,5,false,false,42⟩,⟨240,5411,6,true,true,60569⟩]⟩,
   ⟨.face 7,[⟨241,5412,5,false,false,48⟩,⟨242,5413,6,true,true,60569⟩]⟩,
   ⟨.face 13,[⟨243,5417,3,true,true,110815⟩,⟨244,5418,6,true,true,60569⟩]⟩,
   ⟨.face 20,[⟨245,5421,6,true,true,60569⟩]⟩,
   ⟨.face 21,[⟨246,5424,6,true,true,60569⟩]⟩,
   ⟨.face 22,[⟨247,5427,6,true,true,60569⟩]⟩,
   ⟨.face 23,[⟨248,5430,6,true,true,60569⟩]⟩,
   ⟨.face 44,[⟨249,5435,5,false,false,78⟩,⟨250,5436,6,true,true,60569⟩]⟩,
   ⟨.face 45,[⟨251,5441,5,false,false,84⟩,⟨252,5442,6,true,true,60569⟩]⟩,
   ⟨.face 46,[⟨253,5445,5,false,false,90⟩]⟩,
   ⟨.face 47,[⟨254,5448,5,false,false,96⟩]⟩,
   ⟨.face 52,[⟨255,5451,5,false,false,126⟩]⟩,
   ⟨.face 53,[⟨256,5454,5,false,false,132⟩,⟨257,5455,6,false,false,60570⟩]⟩,
   ⟨.face 54,[⟨258,5458,5,false,false,138⟩]⟩,
   ⟨.face 60,[⟨259,5463,5,false,false,174⟩]⟩,
   ⟨.face 61,[⟨260,5468,5,false,false,180⟩]⟩]

theorem match54 : passed cols frame1 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 235 26) :=
  (batch columns_checked frame1_checked match54).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,3,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60572,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,3,4,5]⟩,⟨60571,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 5,[⟨2,4825,6,true,true,62131⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60569,![0,1,2,3,5,4]⟩,⟨60571,![0,1,2,3,5,4]⟩,⟨60573,![0,1,2,3,5,4]⟩,⟨60575,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60570,![0,1,2,3,5,4]⟩,⟨60572,![0,1,2,3,5,4]⟩,⟨60574,![0,1,2,3,5,4]⟩,⟨60576,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 2,[⟨3,4828,2,true,true,60501⟩]⟩,
   ⟨.column 3,[⟨4,4831,6,true,true,60572⟩]⟩,
   ⟨.column 5,[⟨5,4834,5,false,false,60568⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 3 3) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,3,4,5]⟩,⟨62086,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.face 1,[⟨49,4952,5,false,false,12⟩,⟨50,4953,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨51,4954,5,false,false,18⟩,⟨52,4955,6,true,true,60501⟩]⟩,
   ⟨.face 3,[⟨53,4956,5,false,false,24⟩,⟨54,4957,6,false,false,60502⟩,⟨55,4958,6,true,true,60501⟩]⟩,
   ⟨.face 4,[⟨56,4961,6,true,true,60501⟩]⟩,
   ⟨.face 6,[⟨57,4964,6,true,true,60501⟩]⟩,
   ⟨.face 8,[⟨58,4967,6,true,true,60501⟩]⟩,
   ⟨.face 9,[⟨59,4970,6,true,true,60501⟩]⟩,
   ⟨.face 10,[⟨60,4975,5,false,false,66⟩,⟨61,4976,6,true,true,60501⟩]⟩,
   ⟨.face 11,[⟨62,4981,3,true,true,93767⟩,⟨63,4982,6,true,true,60501⟩]⟩,
   ⟨.face 12,[⟨64,4987,6,true,true,60501⟩]⟩,
   ⟨.face 17,[⟨65,4990,6,true,true,60501⟩]⟩,
   ⟨.face 19,[⟨66,4993,6,true,true,60501⟩]⟩,
   ⟨.face 20,[⟨67,4998,6,true,true,60501⟩]⟩,
   ⟨.face 22,[⟨68,5003,6,true,true,60501⟩]⟩,
   ⟨.face 23,[⟨69,5008,6,true,true,60501⟩]⟩,
   ⟨.face 40,[⟨70,5011,6,true,true,60501⟩]⟩,
   ⟨.face 41,[⟨71,5014,6,true,true,60501⟩]⟩,
   ⟨.face 43,[⟨72,5017,6,true,true,60501⟩]⟩,
   ⟨.face 46,[⟨73,5022,5,false,false,90⟩]⟩,
   ⟨.face 49,[⟨74,5025,5,false,false,108⟩]⟩,
   ⟨.face 51,[⟨75,5028,5,false,false,120⟩]⟩,
   ⟨.face 57,[⟨76,5033,5,false,false,156⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 49 28) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover54, ``cover2, ``cover3, ``cover42] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumStress1909
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1909

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame53 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,3,4,5]⟩,⟨60568,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 1,[⟨197,5346,2,false,true,393⟩,⟨198,5347,6,false,false,60568⟩]⟩,
   ⟨.face 2,[⟨199,5348,2,false,true,399⟩,⟨200,5349,6,false,false,60568⟩]⟩,
   ⟨.face 3,[⟨201,5350,2,false,true,405⟩,⟨202,5351,6,false,false,60568⟩]⟩,
   ⟨.face 8,[⟨203,5352,2,false,true,435⟩,⟨204,5353,6,false,false,60568⟩]⟩,
   ⟨.face 9,[⟨205,5354,2,false,true,441⟩,⟨206,5355,6,false,false,60568⟩]⟩,
   ⟨.face 10,[⟨207,5356,2,false,true,447⟩,⟨208,5357,6,false,false,60568⟩]⟩,
   ⟨.face 11,[⟨209,5358,6,false,false,60568⟩]⟩,
   ⟨.face 16,[⟨210,5359,2,false,true,483⟩,⟨211,5360,6,false,false,60568⟩]⟩,
   ⟨.face 17,[⟨212,5361,2,false,true,489⟩,⟨213,5362,6,false,false,60568⟩]⟩,
   ⟨.face 18,[⟨214,5363,2,false,true,495⟩,⟨215,5364,6,false,false,60568⟩]⟩,
   ⟨.face 19,[⟨216,5365,2,false,true,501⟩,⟨217,5366,6,false,false,60568⟩]⟩,
   ⟨.face 24,[⟨218,5367,2,false,true,531⟩,⟨219,5368,6,false,false,60568⟩]⟩,
   ⟨.face 25,[⟨220,5369,2,false,true,537⟩,⟨221,5370,6,false,false,60568⟩]⟩,
   ⟨.face 26,[⟨222,5371,2,false,true,543⟩,⟨223,5372,6,false,false,60568⟩]⟩,
   ⟨.face 27,[⟨224,5373,6,false,false,60568⟩]⟩,
   ⟨.face 32,[⟨225,5376,6,false,false,60568⟩]⟩,
   ⟨.face 34,[⟨226,5379,6,false,false,60568⟩]⟩,
   ⟨.face 41,[⟨227,5382,2,false,true,633⟩,⟨228,5383,6,false,false,60568⟩]⟩,
   ⟨.face 43,[⟨229,5386,6,false,false,60568⟩]⟩,
   ⟨.face 44,[⟨230,5389,6,false,false,60568⟩]⟩,
   ⟨.face 45,[⟨231,5392,6,false,false,60568⟩]⟩,
   ⟨.face 56,[⟨232,5395,6,false,false,60568⟩]⟩,
   ⟨.face 60,[⟨233,5398,6,false,false,60568⟩]⟩,
   ⟨.face 63,[⟨234,5401,2,true,true,357⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 197 38) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62424,![1,2,3,4,5,0]⟩,⟨61789,![1,2,3,4,5,0]⟩,⟨62532,![1,2,3,4,5,0]⟩,⟨62027,![1,2,3,4,5,0]⟩,⟨62061,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61790,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62028,![1,2,3,4,5,0]⟩,⟨62062,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 60,[⟨763,6963,6,false,false,62084⟩]⟩]

theorem match183 : passed cols frame177 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 763 1) :=
  (batch columns_checked frame177_checked match183).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover53, ``cover183] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumPacked1909_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1909

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60584,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,2,3,4,5]⟩,⟨60583,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 5,[⟨6,4837,6,true,true,62136⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 6 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62133,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 3,[⟨7,4839,5,true,false,63170⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def groups59 : List Group :=
  [⟨.face 34,[⟨297,5560,6,true,true,60587⟩]⟩,
   ⟨.face 37,[⟨298,5561,4,false,false,227⟩,⟨299,5562,4,true,false,611⟩,⟨300,5563,6,true,true,60587⟩]⟩,
   ⟨.face 38,[⟨301,5564,4,false,false,233⟩,⟨302,5565,6,true,true,60587⟩]⟩,
   ⟨.face 39,[⟨303,5566,4,false,false,239⟩,⟨304,5567,6,true,true,60587⟩]⟩,
   ⟨.face 44,[⟨305,5570,6,true,true,60587⟩]⟩,
   ⟨.face 45,[⟨306,5573,6,true,true,60587⟩]⟩,
   ⟨.face 46,[⟨307,5576,4,false,false,281⟩]⟩,
   ⟨.face 47,[⟨308,5579,4,false,false,287⟩]⟩,
   ⟨.face 48,[⟨309,5582,4,false,false,197⟩]⟩,
   ⟨.face 49,[⟨310,5585,4,false,false,203⟩]⟩,
   ⟨.face 50,[⟨311,5588,4,false,false,209⟩]⟩,
   ⟨.face 51,[⟨312,5591,4,false,false,215⟩]⟩,
   ⟨.face 60,[⟨313,5596,4,false,false,269⟩,⟨314,5597,6,true,true,60587⟩]⟩,
   ⟨.face 61,[⟨315,5600,4,false,false,275⟩]⟩]

theorem match59 : passed cols frame5 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 297 19) :=
  (batch columns_checked frame5_checked match59).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,3,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62131,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62137,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 5,[⟨8,4843,4,true,false,63210⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨60582,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,2,4,5,3]⟩,⟨60592,![0,1,2,4,5,3]⟩,⟨60594,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨60581,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,2,4,5,3]⟩,⟨60591,![0,1,2,4,5,3]⟩,⟨60593,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 3,[⟨9,4846,6,false,false,60592⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 9 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,4,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,3,4,5,2]⟩,⟨60571,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60602,![0,1,2,4,5,3]⟩,⟨60610,![0,1,2,4,5,3]⟩,⟨60618,![0,1,2,4,5,3]⟩,⟨60624,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60631,![0,1,2,3,5,4]⟩,⟨60633,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60522,![0,1,3,4,5,2]⟩,⟨60572,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60601,![0,1,2,4,5,3]⟩,⟨60609,![0,1,2,4,5,3]⟩,⟨60617,![0,1,2,4,5,3]⟩,⟨60623,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60632,![0,1,2,3,5,4]⟩,⟨60634,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 1,[⟨10,4849,6,false,false,60618⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 10 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60537,![0,1,3,4,5,2]⟩,⟨60581,![0,1,3,4,5,2]⟩,⟨60605,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60642,![0,1,2,4,5,3]⟩,⟨60648,![0,1,2,4,5,3]⟩,⟨60654,![0,1,2,4,5,3]⟩,⟨60658,![0,1,2,4,5,3]⟩,⟨60660,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60538,![0,1,3,4,5,2]⟩,⟨60582,![0,1,3,4,5,2]⟩,⟨60606,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60641,![0,1,2,4,5,3]⟩,⟨60647,![0,1,2,4,5,3]⟩,⟨60653,![0,1,2,4,5,3]⟩,⟨60657,![0,1,2,4,5,3]⟩,⟨60659,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 3,[⟨11,4850,6,false,false,60658⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 11 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,3,4,5,2]⟩,⟨60591,![0,1,3,4,5,2]⟩,⟨60633,![0,1,3,4,5,2]⟩,⟨60657,![0,1,3,4,5,2]⟩,⟨60669,![0,1,3,4,5,2]⟩,⟨60681,![0,1,3,4,5,2]⟩,⟨60687,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60692,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60564,![0,1,3,4,5,2]⟩,⟨60592,![0,1,3,4,5,2]⟩,⟨60634,![0,1,3,4,5,2]⟩,⟨60658,![0,1,3,4,5,2]⟩,⟨60670,![0,1,3,4,5,2]⟩,⟨60682,![0,1,3,4,5,2]⟩,⟨60688,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60691,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 2,[⟨12,4853,2,false,false,60564⟩,⟨13,4854,6,false,false,60687⟩]⟩,
   ⟨.column 4,[⟨14,4859,4,true,true,60633⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 12 3) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,3,4,5,2]⟩,⟨60593,![0,1,3,4,5,2]⟩,⟨60635,![0,1,3,4,5,2]⟩,⟨60659,![0,1,3,4,5,2]⟩,⟨60671,![0,1,3,4,5,2]⟩,⟨60683,![0,1,3,4,5,2]⟩,⟨60689,![0,1,3,4,5,2]⟩,⟨60691,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,3,4,5,2]⟩,⟨60594,![0,1,3,4,5,2]⟩,⟨60636,![0,1,3,4,5,2]⟩,⟨60660,![0,1,3,4,5,2]⟩,⟨60672,![0,1,3,4,5,2]⟩,⟨60684,![0,1,3,4,5,2]⟩,⟨60690,![0,1,3,4,5,2]⟩,⟨60692,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 3,[⟨15,4862,3,false,false,60594⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 15 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62181,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60696,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62179,![0,1,2,3,4,5]⟩,⟨62180,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60695,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 3,[⟨16,4863,5,false,true,62086⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 16 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def groups72 : List Group :=
  [⟨.face 10,[⟨376,5781,5,true,true,66⟩]⟩,
   ⟨.face 11,[⟨377,5784,6,false,false,60696⟩]⟩]

theorem match72 : passed cols frame12 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 376 2) :=
  (batch columns_checked frame12_checked match72).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62178,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60699,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60705,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60710,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60700,![0,1,2,3,5,4]⟩,⟨62184,![0,1,2,3,5,4]⟩,⟨60706,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60709,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 3,[⟨17,4866,1,false,false,62176⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 17 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,3,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62092,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,2,4,5,3]⟩,⟨62189,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62194,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60740,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60739,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 1,[⟨18,4867,1,true,true,62092⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 18 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def groups76 : List Group :=
  [⟨.face 37,[⟨394,5855,6,false,false,60740⟩]⟩,
   ⟨.face 59,[⟨395,5859,1,true,true,151667⟩]⟩]

theorem match76 : passed cols frame14 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 394 2) :=
  (batch columns_checked frame14_checked match76).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62212,![0,1,3,4,5,2]⟩,⟨62219,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,5,4]⟩,⟨62235,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 3,[⟨19,4870,6,true,true,62235⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 19 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60568,![0,2,3,4,5,1]⟩,⟨60694,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60889,![0,1,2,3,5,4]⟩,⟨60891,![0,1,2,3,5,4]⟩,⟨60893,![0,1,2,3,5,4]⟩,⟨60895,![0,1,2,3,5,4]⟩,⟨60897,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60567,![0,2,3,4,5,1]⟩,⟨60693,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60890,![0,1,2,3,5,4]⟩,⟨60892,![0,1,2,3,5,4]⟩,⟨60894,![0,1,2,3,5,4]⟩,⟨60896,![0,1,2,3,5,4]⟩,⟨60898,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 3,[⟨20,4873,6,true,true,60894⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 20 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,3,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60902,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62180,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,4,5]⟩,⟨60901,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 5,[⟨21,4876,6,true,true,62250⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 21 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60906,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60905,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 3,[⟨22,4879,6,false,false,62250⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 22 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def groups90 : List Group :=
  [⟨.face 0,[⟨444,6036,2,true,true,3⟩]⟩,
   ⟨.face 32,[⟨445,6037,2,true,true,195⟩,⟨446,6038,6,false,false,60906⟩]⟩,
   ⟨.face 44,[⟨447,6041,2,true,true,243⟩]⟩,
   ⟨.face 48,[⟨448,6044,2,true,true,291⟩]⟩]

theorem match90 : passed cols frame18 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 444 5) :=
  (batch columns_checked frame18_checked match90).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,3,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62184,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60918,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62131,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62250,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60917,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 1,[⟨23,4880,6,true,true,62250⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 23 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def groups92 : List Group :=
  [⟨.face 45,[⟨451,6060,2,true,true,198231⟩]⟩]

theorem match92 : passed cols frame19 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 451 1) :=
  (batch columns_checked frame19_checked match92).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,3,4,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60572,![0,2,3,4,5,1]⟩,⟨60704,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60894,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60902,![0,1,2,4,5,3]⟩,⟨60908,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60915,![0,1,2,3,5,4]⟩,⟨60917,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60571,![0,2,3,4,5,1]⟩,⟨60703,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60893,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60901,![0,1,2,4,5,3]⟩,⟨60907,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60916,![0,1,2,3,5,4]⟩,⟨60918,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 1,[⟨24,4881,6,false,false,60902⟩]⟩,
   ⟨.column 2,[⟨25,4886,2,true,true,60704⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 24 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,3,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60594,![0,2,3,4,5,1]⟩,⟨60742,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60919,![0,1,3,4,5,2]⟩,⟨60937,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60949,![0,1,3,4,5,2]⟩,⟨60955,![0,1,3,4,5,2]⟩,⟨60957,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60593,![0,2,3,4,5,1]⟩,⟨60741,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60920,![0,1,3,4,5,2]⟩,⟨60938,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60950,![0,1,3,4,5,2]⟩,⟨60956,![0,1,3,4,5,2]⟩,⟨60958,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 1,[⟨26,4887,1,true,true,60594⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 26 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,4,7,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60618,![0,2,3,4,5,1]⟩,⟨60784,![0,2,3,4,5,1]⟩,⟨60902,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60971,![0,1,3,4,5,2]⟩,⟨60999,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61020,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61027,![0,1,2,3,5,4]⟩,⟨61029,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60617,![0,2,3,4,5,1]⟩,⟨60783,![0,2,3,4,5,1]⟩,⟨60901,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60972,![0,1,3,4,5,2]⟩,⟨61000,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61019,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61028,![0,1,2,3,5,4]⟩,⟨61030,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 5,[⟨27,4894,5,false,false,60972⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 27 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,4,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60622,![0,2,3,4,5,1]⟩,⟨60790,![0,2,3,4,5,1]⟩,⟨60906,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60975,![0,1,3,4,5,2]⟩,⟨61003,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61026,![0,1,2,4,5,3]⟩,⟨61030,![0,1,2,4,5,3]⟩,⟨61032,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60621,![0,2,3,4,5,1]⟩,⟨60789,![0,2,3,4,5,1]⟩,⟨60905,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60976,![0,1,3,4,5,2]⟩,⟨61004,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61025,![0,1,2,4,5,3]⟩,⟨61029,![0,1,2,4,5,3]⟩,⟨61031,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 3,[⟨28,4899,3,true,true,60906⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 28 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,4,8,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60624,![0,2,3,4,5,1]⟩,⟨60796,![0,2,3,4,5,1]⟩,⟨60908,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60981,![0,1,3,4,5,2]⟩,⟨61005,![0,1,3,4,5,2]⟩,⟨61019,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61035,![0,1,2,3,5,4]⟩,⟨61037,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60623,![0,2,3,4,5,1]⟩,⟨60795,![0,2,3,4,5,1]⟩,⟨60907,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60982,![0,1,3,4,5,2]⟩,⟨61006,![0,1,3,4,5,2]⟩,⟨61020,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61036,![0,1,2,3,5,4]⟩,⟨61038,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 0,[⟨29,4902,6,true,true,61006⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 29 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,2,3,4,12],
   fun i b => (if b then ![⟨60501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61113,![0,1,2,3,5,4]⟩,⟨61115,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61117,![0,1,2,3,5,4]⟩,⟨61119,![0,1,2,3,5,4]⟩,⟨61121,![0,1,2,3,5,4]⟩,⟨61123,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,5,4]⟩,⟨61116,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61118,![0,1,2,3,5,4]⟩,⟨61120,![0,1,2,3,5,4]⟩,⟨61122,![0,1,2,3,5,4]⟩,⟨61124,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 5,[⟨30,4903,6,true,true,61124⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 30 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,4,5,12],
   fun i b => (if b then ![⟨60513,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61113,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61153,![0,1,2,3,5,4]⟩,⟨61155,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61159,![0,1,2,3,5,4]⟩,⟨61161,![0,1,2,3,5,4]⟩,⟨61163,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60514,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,1,2,3,5,4]⟩,⟨61156,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61160,![0,1,2,3,5,4]⟩,⟨61162,![0,1,2,3,5,4]⟩,⟨61164,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 0,[⟨31,4906,0,true,true,60513⟩,⟨32,4907,6,true,true,61154⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 31 2) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,5,10,12],
   fun i b => (if b then ![⟨60535,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61129,![0,1,3,4,5,2]⟩,⟨61161,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61206,![0,1,2,4,5,3]⟩,⟨61212,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61218,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61221,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60536,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61130,![0,1,3,4,5,2]⟩,⟨61162,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61205,![0,1,2,4,5,3]⟩,⟨61211,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61217,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61222,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨33,4910,0,false,false,60536⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 33 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,2,9,11,12],
   fun i b => (if b then ![⟨60563,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,3,4,5,2]⟩,⟨61197,![0,1,3,4,5,2]⟩,⟨61219,![0,1,3,4,5,2]⟩,⟨61239,![0,1,3,4,5,2]⟩,⟨61251,![0,1,3,4,5,2]⟩,⟨61259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60564,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,3,4,5,2]⟩,⟨61198,![0,1,3,4,5,2]⟩,⟨61220,![0,1,3,4,5,2]⟩,⟨61240,![0,1,3,4,5,2]⟩,⟨61252,![0,1,3,4,5,2]⟩,⟨61260,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61263,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨34,4913,0,false,false,60564⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 34 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,4,8,9,12],
   fun i b => (if b then ![⟨60623,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61188,![0,2,3,4,5,1]⟩,⟨61284,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61353,![0,1,3,4,5,2]⟩,⟨61375,![0,1,3,4,5,2]⟩,⟨61389,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61403,![0,1,2,3,5,4]⟩,⟨61405,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60624,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61187,![0,2,3,4,5,1]⟩,⟨61283,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61354,![0,1,3,4,5,2]⟩,⟨61376,![0,1,3,4,5,2]⟩,⟨61390,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61404,![0,1,2,3,5,4]⟩,⟨61406,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 0,[⟨35,4916,0,true,true,60623⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 35 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,5,8,10,12],
   fun i b => (if b then ![⟨60651,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61304,![0,2,3,4,5,1]⟩,⟨61356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61419,![0,1,3,4,5,2]⟩,⟨61431,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61444,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61447,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60652,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61303,![0,2,3,4,5,1]⟩,⟨61355,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61420,![0,1,3,4,5,2]⟩,⟨61432,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61443,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61448,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨36,4919,0,true,true,60651⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 36 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,8,9,11,12],
   fun i b => (if b then ![⟨60687,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61260,![0,2,3,4,5,1]⟩,⟨61328,![0,2,3,4,5,1]⟩,⟨61406,![0,2,3,4,5,1]⟩,⟨61446,![0,2,3,4,5,1]⟩,⟨61466,![0,2,3,4,5,1]⟩,⟨61474,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61480,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60688,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61259,![0,2,3,4,5,1]⟩,⟨61327,![0,2,3,4,5,1]⟩,⟨61405,![0,2,3,4,5,1]⟩,⟨61445,![0,2,3,4,5,1]⟩,⟨61465,![0,2,3,4,5,1]⟩,⟨61473,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61479,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 0,[⟨37,4922,0,false,false,60688⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 37 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![2,3,4,9,12],
   fun i b => (if b then ![⟨60703,![1,2,3,4,5,0]⟩,⟨61119,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61490,![0,1,2,4,5,3]⟩,⟨61504,![0,1,2,4,5,3]⟩,⟨61514,![0,1,2,4,5,3]⟩,⟨61524,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61533,![0,1,2,3,5,4]⟩,⟨61535,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60704,![1,2,3,4,5,0]⟩,⟨61120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61489,![0,1,2,4,5,3]⟩,⟨61503,![0,1,2,4,5,3]⟩,⟨61513,![0,1,2,4,5,3]⟩,⟨61523,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61534,![0,1,2,3,5,4]⟩,⟨61536,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 1,[⟨38,4923,6,false,false,61514⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 38 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![2,3,9,11,12],
   fun i b => (if b then ![⟨60739,![1,2,3,4,5,0]⟩,⟨61149,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61535,![0,1,3,4,5,2]⟩,⟨61565,![0,1,3,4,5,2]⟩,⟨61587,![0,1,3,4,5,2]⟩,⟨61599,![0,1,3,4,5,2]⟩,⟨61607,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61612,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60740,![1,2,3,4,5,0]⟩,⟨61150,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61536,![0,1,3,4,5,2]⟩,⟨61566,![0,1,3,4,5,2]⟩,⟨61588,![0,1,3,4,5,2]⟩,⟨61600,![0,1,3,4,5,2]⟩,⟨61608,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61611,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 1,[⟨39,4924,1,true,true,61149⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 39 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![2,4,5,7,12],
   fun i b => (if b then ![⟨60745,![1,2,3,4,5,0]⟩,⟨61155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61484,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61614,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61629,![0,1,2,3,5,4]⟩,⟨61633,![0,1,2,3,5,4]⟩,⟨61635,![0,1,2,3,5,4]⟩,⟨61637,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60746,![1,2,3,4,5,0]⟩,⟨61156,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61483,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61613,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61630,![0,1,2,3,5,4]⟩,⟨61634,![0,1,2,3,5,4]⟩,⟨61636,![0,1,2,3,5,4]⟩,⟨61638,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 0,[⟨40,4927,0,false,false,60746⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 40 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![2,4,6,9,12],
   fun i b => (if b then ![⟨60769,![1,2,3,4,5,0]⟩,⟨61169,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61621,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61662,![0,1,2,4,5,3]⟩,⟨61674,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61683,![0,1,2,3,5,4]⟩,⟨61685,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60770,![1,2,3,4,5,0]⟩,⟨61170,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61622,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61661,![0,1,2,4,5,3]⟩,⟨61673,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61684,![0,1,2,3,5,4]⟩,⟨61686,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 1,[⟨41,4930,1,true,true,61169⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 41 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![2,4,7,9,12],
   fun i b => (if b then ![⟨60783,![1,2,3,4,5,0]⟩,⟨61179,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61514,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61633,![0,1,3,4,5,2]⟩,⟨61661,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61694,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61703,![0,1,2,3,5,4]⟩,⟨61705,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60784,![1,2,3,4,5,0]⟩,⟨61180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61513,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61634,![0,1,3,4,5,2]⟩,⟨61662,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61693,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61704,![0,1,2,3,5,4]⟩,⟨61706,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 0,[⟨42,4933,0,false,false,60784⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 42 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![2,5,7,10,12],
   fun i b => (if b then ![⟨60825,![1,2,3,4,5,0]⟩,⟨61211,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61552,![0,2,3,4,5,1]⟩,⟨61636,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61723,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61744,![0,1,2,4,5,3]⟩,⟨61750,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61753,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60826,![1,2,3,4,5,0]⟩,⟨61212,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61551,![0,2,3,4,5,1]⟩,⟨61635,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61724,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61743,![0,1,2,4,5,3]⟩,⟨61749,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61754,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 0,[⟨43,4936,0,false,false,60826⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 43 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![2,7,9,11,12],
   fun i b => (if b then ![⟨60875,![1,2,3,4,5,0]⟩,⟨61251,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61600,![0,2,3,4,5,1]⟩,⟨61706,![0,2,3,4,5,1]⟩,⟨61752,![0,2,3,4,5,1]⟩,⟨61776,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61793,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61798,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60876,![1,2,3,4,5,0]⟩,⟨61252,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61599,![0,2,3,4,5,1]⟩,⟨61705,![0,2,3,4,5,1]⟩,⟨61751,![0,2,3,4,5,1]⟩,⟨61775,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61794,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61797,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 0,[⟨44,4939,0,true,true,60875⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 44 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![3,7,10,11,12],
   fun i b => (if b then ![⟨60949,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61601,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61868,![0,2,3,4,5,1]⟩,⟨61908,![0,2,3,4,5,1]⟩,⟨61930,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61943,![0,1,3,4,5,2]⟩,⟨61945,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60950,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61602,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61867,![0,2,3,4,5,1]⟩,⟨61907,![0,2,3,4,5,1]⟩,⟨61929,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61944,![0,1,3,4,5,2]⟩,⟨61946,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 0,[⟨45,4940,0,true,true,60949⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 45 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![4,6,8,9,12],
   fun i b => (if b then ![⟨61005,![1,2,3,4,5,0]⟩,⟨61375,![1,2,3,4,5,0]⟩,⟨61673,![1,2,3,4,5,0]⟩,⟨61843,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61962,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62003,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62019,![0,1,2,3,5,4]⟩,⟨62021,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨61006,![1,2,3,4,5,0]⟩,⟨61376,![1,2,3,4,5,0]⟩,⟨61674,![1,2,3,4,5,0]⟩,⟨61844,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61961,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62004,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62020,![0,1,2,3,5,4]⟩,⟨62022,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 1,[⟨46,4943,6,false,false,62003⟩]⟩,
   ⟨.column 3,[⟨47,4950,3,false,false,61844⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 46 2) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover59, ``cover6, ``cover7, ``cover8, ``cover9, ``cover10, ``cover11, ``cover12, ``cover72, ``cover13, ``cover14, ``cover76, ``cover15, ``cover16, ``cover17, ``cover18, ``cover90, ``cover19, ``cover92, ``cover20, ``cover21, ``cover22, ``cover23, ``cover24, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37, ``cover38, ``cover39, ``cover40] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame41 : Frame :=
  ⟨![5,6,7,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61721,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61951,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62040,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62045,![0,1,2,3,5,4]⟩,⟨62047,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61722,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61952,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62039,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62046,![0,1,2,3,5,4]⟩,⟨62048,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 2,[⟨48,4951,6,false,false,62040⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 48 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,4,5]⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 1,[⟨77,5034,4,true,true,11⟩]⟩,
   ⟨.face 2,[⟨78,5035,4,true,true,17⟩]⟩,
   ⟨.face 3,[⟨79,5036,4,true,true,23⟩]⟩,
   ⟨.face 4,[⟨80,5037,4,true,true,29⟩]⟩,
   ⟨.face 5,[⟨81,5038,4,true,true,35⟩]⟩,
   ⟨.face 6,[⟨82,5039,4,true,true,41⟩]⟩,
   ⟨.face 7,[⟨83,5040,4,true,true,47⟩]⟩,
   ⟨.face 8,[⟨84,5041,4,true,true,53⟩]⟩,
   ⟨.face 9,[⟨85,5042,4,true,true,59⟩]⟩,
   ⟨.face 10,[⟨86,5043,4,true,true,65⟩]⟩,
   ⟨.face 11,[⟨87,5044,4,true,true,71⟩]⟩,
   ⟨.face 12,[⟨88,5045,4,true,true,77⟩]⟩,
   ⟨.face 13,[⟨89,5046,4,true,true,83⟩,⟨90,5047,6,false,false,60504⟩]⟩,
   ⟨.face 14,[⟨91,5048,4,true,true,89⟩]⟩,
   ⟨.face 15,[⟨92,5049,4,true,true,95⟩]⟩,
   ⟨.face 36,[⟨93,5053,4,true,true,221⟩,⟨94,5054,5,true,false,94138⟩]⟩,
   ⟨.face 37,[⟨95,5057,4,true,true,227⟩]⟩,
   ⟨.face 38,[⟨96,5060,4,true,true,233⟩]⟩,
   ⟨.face 39,[⟨97,5063,4,true,true,239⟩]⟩,
   ⟨.face 40,[⟨98,5066,4,true,true,245⟩]⟩,
   ⟨.face 41,[⟨99,5069,4,true,true,251⟩]⟩,
   ⟨.face 42,[⟨100,5072,4,true,true,257⟩]⟩,
   ⟨.face 43,[⟨101,5075,4,true,true,263⟩]⟩,
   ⟨.face 44,[⟨102,5078,4,true,true,269⟩]⟩,
   ⟨.face 45,[⟨103,5081,4,true,true,275⟩]⟩,
   ⟨.face 47,[⟨104,5084,4,true,true,287⟩]⟩,
   ⟨.face 51,[⟨105,5087,6,false,false,60504⟩]⟩,
   ⟨.face 52,[⟨106,5090,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨107,5093,4,true,true,227⟩]⟩,
   ⟨.face 54,[⟨108,5096,4,true,true,233⟩]⟩,
   ⟨.face 55,[⟨109,5099,4,true,true,239⟩]⟩,
   ⟨.face 61,[⟨110,5102,6,false,false,60504⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 77 34) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,5,4]⟩,⟨62091,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60510,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60509,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 17,[⟨111,5103,5,false,false,108⟩]⟩,
   ⟨.face 18,[⟨112,5104,5,false,false,114⟩]⟩,
   ⟨.face 19,[⟨113,5105,5,false,false,120⟩,⟨114,5106,6,false,false,60510⟩]⟩,
   ⟨.face 21,[⟨115,5109,6,true,true,60509⟩]⟩,
   ⟨.face 35,[⟨116,5112,5,true,false,408⟩]⟩,
   ⟨.face 56,[⟨117,5115,5,false,false,150⟩]⟩,
   ⟨.face 58,[⟨118,5118,5,false,false,162⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 111 8) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62088,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60512,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,5,4]⟩,⟨62092,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.face 0,[⟨119,5121,6,false,false,60512⟩]⟩,
   ⟨.face 33,[⟨120,5122,4,true,true,203⟩,⟨121,5123,6,false,false,60512⟩]⟩,
   ⟨.face 34,[⟨122,5124,4,true,true,209⟩,⟨123,5125,6,false,false,60512⟩,⟨124,5126,6,true,true,60511⟩]⟩,
   ⟨.face 35,[⟨125,5127,4,true,true,215⟩,⟨126,5128,6,false,false,60512⟩]⟩,
   ⟨.face 40,[⟨127,5133,4,true,true,245⟩,⟨128,5134,6,false,false,60512⟩]⟩,
   ⟨.face 41,[⟨129,5137,6,false,false,60512⟩]⟩,
   ⟨.face 42,[⟨130,5140,4,true,true,257⟩]⟩,
   ⟨.face 43,[⟨131,5145,4,true,true,263⟩,⟨132,5146,6,false,false,60512⟩]⟩,
   ⟨.face 46,[⟨133,5151,4,true,true,281⟩]⟩,
   ⟨.face 52,[⟨134,5154,6,false,false,60512⟩]⟩,
   ⟨.face 53,[⟨135,5157,6,false,false,60512⟩]⟩,
   ⟨.face 54,[⟨136,5160,4,false,true,617⟩,⟨137,5161,6,false,false,60512⟩]⟩,
   ⟨.face 56,[⟨138,5164,6,false,false,60512⟩]⟩,
   ⟨.face 57,[⟨139,5167,4,true,true,251⟩]⟩,
   ⟨.face 58,[⟨140,5170,6,false,false,60512⟩]⟩,
   ⟨.face 59,[⟨141,5173,6,false,false,60512⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 119 23) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62095,![0,1,2,3,4,5]⟩,⟨62096,![0,1,2,3,4,5]⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 1,[⟨142,5176,3,true,false,394⟩]⟩,
   ⟨.face 4,[⟨143,5177,3,false,false,28⟩,⟨144,5178,3,true,false,412⟩,⟨145,5179,6,true,true,60513⟩]⟩,
   ⟨.face 5,[⟨146,5182,3,true,false,418⟩,⟨147,5183,6,true,true,60513⟩]⟩,
   ⟨.face 20,[⟨148,5186,3,true,false,508⟩]⟩,
   ⟨.face 40,[⟨149,5189,3,false,false,196⟩,⟨150,5190,6,false,false,60514⟩]⟩,
   ⟨.face 41,[⟨151,5195,3,false,false,202⟩]⟩,
   ⟨.face 44,[⟨152,5198,6,false,false,60514⟩]⟩,
   ⟨.face 52,[⟨153,5203,3,false,false,316⟩]⟩,
   ⟨.face 56,[⟨154,5208,3,false,false,292⟩,⟨155,5209,6,false,false,60514⟩]⟩,
   ⟨.face 57,[⟨156,5216,3,false,false,298⟩]⟩,
   ⟨.face 60,[⟨157,5221,3,false,false,316⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 142 16) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62098,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,5,4]⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 0,[⟨158,5223,3,true,true,98347⟩]⟩,
   ⟨.face 9,[⟨159,5226,6,false,false,60522⟩]⟩,
   ⟨.face 12,[⟨160,5229,5,false,true,462⟩,⟨161,5230,6,false,false,60522⟩]⟩,
   ⟨.face 24,[⟨162,5233,6,false,false,60522⟩]⟩,
   ⟨.face 28,[⟨163,5238,6,false,false,60522⟩]⟩,
   ⟨.face 41,[⟨164,5243,5,true,true,60⟩,⟨165,5244,6,false,false,60522⟩]⟩,
   ⟨.face 42,[⟨166,5247,6,false,false,60522⟩]⟩,
   ⟨.face 56,[⟨167,5250,5,true,true,150⟩]⟩,
   ⟨.face 57,[⟨168,5255,5,true,true,156⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 158 11) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62104,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62107,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 33,[⟨169,5258,3,true,false,586⟩]⟩,
   ⟨.face 36,[⟨170,5261,6,false,false,60528⟩]⟩,
   ⟨.face 41,[⟨171,5264,3,false,false,202⟩]⟩,
   ⟨.face 44,[⟨172,5267,6,true,true,60527⟩]⟩,
   ⟨.face 45,[⟨173,5272,6,false,false,60528⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 169 5) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62109,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62114,![0,1,2,3,4,5]⟩,⟨60536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 20,[⟨174,5273,3,false,true,508⟩,⟨175,5274,6,false,false,60536⟩]⟩,
   ⟨.face 56,[⟨176,5277,3,true,true,292⟩,⟨177,5278,6,true,true,60535⟩]⟩,
   ⟨.face 57,[⟨178,5283,3,true,true,298⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 174 5) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,4,5,3]⟩,⟨62125,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60562,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62117,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60561,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 28,[⟨179,5286,6,true,true,60561⟩]⟩,
   ⟨.face 40,[⟨180,5289,5,true,false,438⟩]⟩,
   ⟨.face 57,[⟨181,5292,5,false,false,156⟩]⟩,
   ⟨.face 58,[⟨182,5295,6,true,true,60561⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 179 4) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62092,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62113,![0,1,2,4,5,3]⟩,⟨62118,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60564,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,2,4,5,3]⟩,⟨62126,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 8,[⟨183,5298,6,false,false,60564⟩]⟩,
   ⟨.face 12,[⟨184,5303,6,false,false,60564⟩]⟩,
   ⟨.face 32,[⟨185,5306,4,true,true,197⟩]⟩,
   ⟨.face 36,[⟨186,5311,6,false,false,60564⟩]⟩,
   ⟨.face 48,[⟨187,5314,4,true,true,197⟩]⟩,
   ⟨.face 49,[⟨188,5319,4,true,true,203⟩]⟩,
   ⟨.face 52,[⟨189,5324,6,false,false,60564⟩]⟩,
   ⟨.face 57,[⟨190,5329,4,true,true,251⟩,⟨191,5330,6,false,false,60564⟩]⟩,
   ⟨.face 58,[⟨192,5335,4,true,true,257⟩,⟨193,5336,6,false,false,60564⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 183 11) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60524,![0,1,2,4,5,3]⟩,⟨62114,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62124,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60566,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60523,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62119,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62127,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 24,[⟨194,5339,3,true,false,484⟩]⟩,
   ⟨.face 52,[⟨195,5342,3,false,false,316⟩]⟩,
   ⟨.face 58,[⟨196,5345,6,true,true,60565⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 194 3) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62131,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 9,[⟨261,5473,2,true,true,57⟩]⟩,
   ⟨.face 11,[⟨262,5478,2,true,true,69⟩]⟩,
   ⟨.face 13,[⟨263,5483,2,true,true,57⟩]⟩,
   ⟨.face 33,[⟨264,5484,2,false,true,585⟩,⟨265,5485,2,true,true,201⟩]⟩,
   ⟨.face 34,[⟨266,5486,2,true,true,207⟩,⟨267,5487,6,false,false,60576⟩]⟩,
   ⟨.face 35,[⟨268,5488,2,false,true,597⟩,⟨269,5489,6,false,false,60576⟩]⟩,
   ⟨.face 38,[⟨270,5490,6,false,false,60576⟩]⟩,
   ⟨.face 40,[⟨271,5493,2,true,true,243⟩]⟩,
   ⟨.face 41,[⟨272,5496,2,true,true,249⟩,⟨273,5497,6,true,true,60575⟩]⟩,
   ⟨.face 42,[⟨274,5500,6,false,false,60576⟩]⟩,
   ⟨.face 43,[⟨275,5503,2,true,true,261⟩]⟩,
   ⟨.face 44,[⟨276,5508,2,true,true,243⟩,⟨277,5509,6,false,false,60576⟩]⟩,
   ⟨.face 45,[⟨278,5512,2,true,true,249⟩]⟩,
   ⟨.face 46,[⟨279,5516,3,false,true,112196⟩,⟨280,5517,6,false,false,60576⟩]⟩,
   ⟨.face 48,[⟨281,5520,2,true,true,291⟩]⟩,
   ⟨.face 50,[⟨282,5523,2,true,true,303⟩]⟩,
   ⟨.face 51,[⟨283,5526,2,true,true,309⟩]⟩,
   ⟨.face 52,[⟨284,5529,2,true,true,291⟩]⟩]

theorem match55 : passed cols frame54 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 261 24) :=
  (batch columns_checked frame54_checked match55).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,4,5]⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 47,[⟨285,5532,4,true,true,287⟩]⟩]

theorem match56 : passed cols frame55 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 285 1) :=
  (batch columns_checked frame55_checked match56).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62134,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 63,[⟨286,5537,6,true,true,60581⟩]⟩]

theorem match57 : passed cols frame56 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 286 1) :=
  (batch columns_checked frame56_checked match57).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 19,[⟨287,5540,5,true,true,120⟩]⟩,
   ⟨.face 21,[⟨288,5541,6,false,false,60586⟩]⟩,
   ⟨.face 22,[⟨289,5542,5,true,true,138⟩,⟨290,5543,6,false,false,60586⟩,⟨291,5544,6,true,true,60585⟩]⟩,
   ⟨.face 23,[⟨292,5545,6,false,false,60586⟩]⟩,
   ⟨.face 37,[⟨293,5548,5,false,true,420⟩]⟩,
   ⟨.face 38,[⟨294,5551,6,false,false,60586⟩]⟩,
   ⟨.face 60,[⟨295,5554,5,true,true,174⟩]⟩,
   ⟨.face 61,[⟨296,5557,5,true,true,180⟩]⟩]

theorem match58 : passed cols frame57 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 287 10) :=
  (batch columns_checked frame57_checked match58).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62132,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60594,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60593,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 32,[⟨316,5603,6,false,false,60594⟩]⟩,
   ⟨.face 34,[⟨317,5606,6,false,false,60594⟩]⟩,
   ⟨.face 36,[⟨318,5609,6,false,false,60594⟩]⟩,
   ⟨.face 37,[⟨319,5612,2,false,true,585⟩,⟨320,5613,6,false,false,60594⟩]⟩,
   ⟨.face 49,[⟨321,5614,2,false,true,681⟩,⟨322,5615,6,false,false,60594⟩]⟩,
   ⟨.face 50,[⟨323,5616,2,false,true,687⟩,⟨324,5617,6,false,false,60594⟩]⟩,
   ⟨.face 51,[⟨325,5618,2,false,true,693⟩,⟨326,5619,6,false,false,60594⟩]⟩,
   ⟨.face 56,[⟨327,5622,6,false,false,60594⟩]⟩,
   ⟨.face 60,[⟨328,5625,6,false,false,60594⟩]⟩,
   ⟨.face 63,[⟨329,5628,2,true,true,357⟩]⟩]

theorem match60 : passed cols frame58 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 316 14) :=
  (batch columns_checked frame58_checked match60).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60600,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62142,![0,1,2,3,4,5]⟩,⟨62143,![0,1,2,3,4,5]⟩,⟨60599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 32,[⟨330,5631,3,true,false,580⟩,⟨331,5632,6,true,true,60599⟩]⟩]

theorem match61 : passed cols frame59 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 330 2) :=
  (batch columns_checked frame59_checked match61).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover41, ``cover43, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover55, ``cover56, ``cover57, ``cover58, ``cover60, ``cover61] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame60 : Frame :=
  ⟨![0,1,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,2,3,5,4]⟩,⟨62154,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60622,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60621,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 33,[⟨332,5635,6,true,true,60621⟩]⟩]

theorem match62 : passed cols frame60 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 332 1) :=
  (batch columns_checked frame60_checked match62).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60624,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,3,4,5,2]⟩,⟨62129,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62146,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60623,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 8,[⟨333,5638,5,false,false,54⟩]⟩,
   ⟨.face 52,[⟨334,5643,5,false,false,126⟩]⟩,
   ⟨.face 53,[⟨335,5650,5,false,false,132⟩]⟩,
   ⟨.face 62,[⟨336,5655,5,false,false,186⟩]⟩]

theorem match63 : passed cols frame61 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 333 4) :=
  (batch columns_checked frame61_checked match63).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60625,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60630,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60626,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60629,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 12,[⟨337,5660,3,true,true,28⟩,⟨338,5661,6,false,false,60630⟩]⟩,
   ⟨.face 32,[⟨339,5664,6,false,false,60630⟩]⟩,
   ⟨.face 37,[⟨340,5667,6,false,false,60630⟩]⟩,
   ⟨.face 38,[⟨341,5672,1,false,false,124237⟩,⟨342,5673,6,false,false,60630⟩]⟩,
   ⟨.face 40,[⟨343,5676,3,true,true,196⟩]⟩,
   ⟨.face 46,[⟨344,5679,6,false,false,60630⟩]⟩]

theorem match64 : passed cols frame62 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 337 8) :=
  (batch columns_checked frame62_checked match64).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62144,![0,1,2,4,5,3]⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 12,[⟨345,5682,2,false,false,51⟩]⟩,
   ⟨.face 36,[⟨346,5685,2,false,false,195⟩]⟩,
   ⟨.face 38,[⟨347,5691,1,false,false,125269⟩,⟨348,5692,2,false,false,207⟩]⟩,
   ⟨.face 41,[⟨349,5695,6,true,true,60633⟩]⟩,
   ⟨.face 42,[⟨350,5698,6,true,true,60633⟩]⟩,
   ⟨.face 45,[⟨351,5701,2,false,false,249⟩]⟩,
   ⟨.face 46,[⟨352,5704,6,true,true,60633⟩]⟩,
   ⟨.face 56,[⟨353,5707,6,true,true,60633⟩]⟩,
   ⟨.face 60,[⟨354,5710,6,true,true,60633⟩]⟩]

theorem match65 : passed cols frame63 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 345 10) :=
  (batch columns_checked frame63_checked match65).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60652,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62165,![0,1,2,3,4,5]⟩,⟨60651,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 16,[⟨355,5711,3,false,false,100⟩,⟨356,5712,3,true,false,484⟩]⟩,
   ⟨.face 56,[⟨357,5715,3,false,false,292⟩]⟩,
   ⟨.face 60,[⟨358,5718,3,false,false,316⟩]⟩]

theorem match66 : passed cols frame64 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 355 4) :=
  (batch columns_checked frame64_checked match66).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60686,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,3,4,5,2]⟩,⟨62135,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62167,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60685,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 29,[⟨359,5721,5,false,false,180⟩]⟩,
   ⟨.face 44,[⟨360,5724,6,true,true,60685⟩]⟩]

theorem match67 : passed cols frame65 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 359 2) :=
  (batch columns_checked frame65_checked match67).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,3,4,5,2]⟩,⟨62136,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨62168,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60688,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60687,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 36,[⟨361,5727,6,false,false,60688⟩]⟩,
   ⟨.face 40,[⟨362,5730,6,false,false,60688⟩]⟩,
   ⟨.face 45,[⟨363,5733,6,false,false,60688⟩]⟩,
   ⟨.face 52,[⟨364,5736,4,true,true,221⟩]⟩,
   ⟨.face 53,[⟨365,5741,4,true,true,227⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 361 5) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62127,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60625,![0,1,3,4,5,2]⟩,⟨62165,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62173,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60690,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60626,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62169,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60689,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 28,[⟨366,5744,6,true,true,60689⟩]⟩,
   ⟨.face 48,[⟨367,5747,3,true,false,676⟩]⟩,
   ⟨.face 56,[⟨368,5750,3,false,false,292⟩]⟩]

theorem match69 : passed cols frame67 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 366 3) :=
  (batch columns_checked frame67_checked match69).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60692,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62166,![0,1,3,4,5,2]⟩,⟨62170,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60691,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 36,[⟨369,5755,2,true,true,195⟩]⟩,
   ⟨.face 40,[⟨370,5758,6,false,false,60692⟩]⟩,
   ⟨.face 46,[⟨371,5762,1,true,true,140727⟩]⟩,
   ⟨.face 52,[⟨372,5765,2,true,true,291⟩]⟩,
   ⟨.face 58,[⟨373,5768,2,true,true,351⟩]⟩]

theorem match70 : passed cols frame68 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 369 5) :=
  (batch columns_checked frame68_checked match70).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60694,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,4,5]⟩,⟨62177,![0,1,2,3,4,5]⟩,⟨62178,![0,1,2,3,4,5]⟩,⟨60693,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 9,[⟨374,5771,6,true,true,60693⟩]⟩,
   ⟨.face 58,[⟨375,5778,1,false,false,338⟩]⟩]

theorem match71 : passed cols frame69 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 374 2) :=
  (batch columns_checked frame69_checked match71).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,2,3,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62086,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62180,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62183,![0,1,2,3,4,5]⟩,⟨62184,![0,1,2,3,4,5]⟩,⟨60704,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62182,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60703,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 9,[⟨378,5789,6,false,false,60704⟩]⟩,
   ⟨.face 42,[⟨379,5793,1,true,true,142987⟩]⟩,
   ⟨.face 43,[⟨380,5797,1,true,true,142995⟩]⟩,
   ⟨.face 45,[⟨381,5804,6,false,false,60704⟩]⟩,
   ⟨.face 46,[⟨382,5810,1,true,true,143027⟩]⟩,
   ⟨.face 56,[⟨383,5816,1,true,true,143163⟩]⟩,
   ⟨.face 58,[⟨384,5825,1,true,true,143187⟩,⟨385,5826,5,true,true,143195⟩]⟩]

theorem match73 : passed cols frame70 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 378 8) :=
  (batch columns_checked frame70_checked match73).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62188,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62190,![0,1,2,3,4,5]⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 17,[⟨386,5827,6,false,false,60718⟩]⟩,
   ⟨.face 58,[⟨387,5832,1,true,true,338⟩]⟩]

theorem match74 : passed cols frame71 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 386 2) :=
  (batch columns_checked frame71_checked match74).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62185,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60728,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62192,![0,1,2,3,5,4]⟩,⟨62194,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60727,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 9,[⟨388,5837,6,false,false,60728⟩]⟩,
   ⟨.face 32,[⟨389,5838,6,false,false,60728⟩]⟩,
   ⟨.face 35,[⟨390,5839,4,true,true,215⟩]⟩,
   ⟨.face 52,[⟨391,5842,6,false,false,60728⟩]⟩,
   ⟨.face 53,[⟨392,5845,6,false,false,60728⟩]⟩,
   ⟨.face 59,[⟨393,5848,4,true,true,263⟩]⟩]

theorem match75 : passed cols frame72 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 388 6) :=
  (batch columns_checked frame72_checked match75).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60706,![0,1,2,4,5,3]⟩,⟨62190,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60732,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60742,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60705,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60731,![0,1,2,4,5,3]⟩,⟨62197,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60741,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 49,[⟨396,5860,6,true,true,60741⟩]⟩,
   ⟨.face 58,[⟨397,5863,1,false,false,338⟩]⟩]

theorem match77 : passed cols frame73 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 396 2) :=
  (batch columns_checked frame73_checked match77).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62094,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62204,![0,1,2,3,4,5]⟩,⟨62205,![0,1,2,3,4,5]⟩,⟨60746,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60745,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 3,[⟨398,5866,3,false,true,406⟩]⟩,
   ⟨.face 9,[⟨399,5871,3,true,true,10⟩]⟩,
   ⟨.face 41,[⟨400,5878,3,true,true,202⟩]⟩,
   ⟨.face 56,[⟨401,5885,3,true,true,292⟩]⟩,
   ⟨.face 57,[⟨402,5894,3,true,true,298⟩]⟩,
   ⟨.face 58,[⟨403,5899,3,true,true,304⟩,⟨404,5900,6,true,true,60745⟩]⟩]

theorem match78 : passed cols frame74 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 398 7) :=
  (batch columns_checked frame74_checked match78).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62206,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60750,![0,1,2,3,4,5]⟩,⟨60752,![0,1,2,3,4,5]⟩,⟨60754,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60749,![0,1,2,3,4,5]⟩,⟨60751,![0,1,2,3,4,5]⟩,⟨60753,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 11,[⟨405,5903,6,true,true,60753⟩]⟩]

theorem match79 : passed cols frame75 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 405 1) :=
  (batch columns_checked frame75_checked match79).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62102,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62180,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62210,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60784,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60783,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 11,[⟨406,5906,6,false,false,60784⟩]⟩,
   ⟨.face 26,[⟨407,5909,6,false,false,60784⟩]⟩,
   ⟨.face 43,[⟨408,5912,6,false,false,60784⟩]⟩,
   ⟨.face 46,[⟨409,5915,5,true,true,90⟩]⟩,
   ⟨.face 56,[⟨410,5920,5,true,true,150⟩]⟩,
   ⟨.face 57,[⟨411,5927,5,true,true,156⟩]⟩]

theorem match80 : passed cols frame76 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 406 6) :=
  (batch columns_checked frame76_checked match80).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60779,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60785,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60790,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62104,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62212,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60780,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60786,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60789,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 10,[⟨412,5930,3,true,false,400⟩,⟨413,5931,6,true,true,60789⟩]⟩,
   ⟨.face 40,[⟨414,5934,3,false,false,196⟩]⟩,
   ⟨.face 43,[⟨415,5937,3,false,false,214⟩]⟩]

theorem match81 : passed cols frame77 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 412 4) :=
  (batch columns_checked frame77_checked match81).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60752,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60794,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60803,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60808,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60751,![0,1,2,4,5,3]⟩,⟨62215,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60793,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60804,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60807,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 34,[⟨416,5940,6,false,false,60808⟩]⟩,
   ⟨.face 41,[⟨417,5943,6,false,false,60808⟩]⟩]

theorem match82 : passed cols frame78 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 416 2) :=
  (batch columns_checked frame78_checked match82).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62111,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,4,5]⟩,⟨60826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 24,[⟨418,5946,3,true,true,100⟩]⟩,
   ⟨.face 25,[⟨419,5951,3,true,true,106⟩]⟩,
   ⟨.face 50,[⟨420,5954,6,false,false,60826⟩]⟩,
   ⟨.face 56,[⟨421,5959,3,true,true,292⟩]⟩,
   ⟨.face 58,[⟨422,5962,3,true,true,304⟩]⟩]

theorem match83 : passed cols frame79 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 418 5) :=
  (batch columns_checked frame79_checked match83).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62122,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62193,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60874,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60873,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 18,[⟨423,5965,6,false,false,60874⟩]⟩,
   ⟨.face 27,[⟨424,5968,6,false,false,60874⟩]⟩,
   ⟨.face 48,[⟨425,5973,6,false,false,60874⟩]⟩,
   ⟨.face 50,[⟨426,5976,5,true,true,114⟩]⟩,
   ⟨.face 57,[⟨427,5981,5,true,true,156⟩]⟩]

theorem match84 : passed cols frame80 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 423 5) :=
  (batch columns_checked frame80_checked match84).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62123,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62227,![0,1,3,4,5,2]⟩,⟨62235,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 34,[⟨428,5985,6,true,true,60875⟩]⟩,
   ⟨.face 40,[⟨429,5988,6,true,true,60875⟩]⟩,
   ⟨.face 43,[⟨430,5993,4,false,false,263⟩,⟨431,5994,6,true,true,60875⟩]⟩,
   ⟨.face 46,[⟨432,5997,4,false,false,281⟩,⟨433,5998,6,false,false,60876⟩]⟩,
   ⟨.face 48,[⟨434,6003,6,true,true,60875⟩]⟩,
   ⟨.face 50,[⟨435,6005,3,true,false,187454⟩]⟩,
   ⟨.face 51,[⟨436,6010,4,false,false,215⟩]⟩,
   ⟨.face 57,[⟨437,6015,4,false,false,251⟩]⟩]

theorem match85 : passed cols frame81 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 428 10) :=
  (batch columns_checked frame81_checked match85).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62124,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨60785,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60868,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60878,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60786,![0,1,3,4,5,2]⟩,⟨62228,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60867,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60877,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 26,[⟨438,6018,6,false,false,60878⟩]⟩]

theorem match86 : passed cols frame82 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 438 1) :=
  (batch columns_checked frame82_checked match86).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62197,![0,1,3,4,5,2]⟩,⟨60803,![0,1,3,4,5,2]⟩,⟨60835,![0,1,3,4,5,2]⟩,⟨62239,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60879,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60804,![0,1,3,4,5,2]⟩,⟨60836,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨60880,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60887,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 50,[⟨439,6021,6,true,true,60887⟩]⟩,
   ⟨.face 59,[⟨440,6024,6,true,true,60887⟩]⟩]

theorem match87 : passed cols frame83 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 439 2) :=
  (batch columns_checked frame83_checked match87).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62175,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62243,![0,1,2,3,4,5]⟩,⟨62244,![0,1,2,3,4,5]⟩,⟨62245,![0,1,2,3,4,5]⟩,⟨60892,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60891,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 5,[⟨441,6025,6,false,false,60892⟩]⟩,
   ⟨.face 63,[⟨442,6032,1,true,true,368⟩]⟩]

theorem match88 : passed cols frame84 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 441 2) :=
  (batch columns_checked frame84_checked match88).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62179,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 4,[⟨443,6033,6,true,true,60899⟩]⟩]

theorem match89 : passed cols frame85 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 443 1) :=
  (batch columns_checked frame85_checked match89).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,3,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62129,![0,2,3,4,5,1]⟩,⟨62182,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,4,5]⟩,⟨62253,![0,1,2,3,4,5]⟩,⟨60908,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60907,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 45,[⟨449,6049,6,false,false,60908⟩]⟩,
   ⟨.face 63,[⟨450,6056,6,true,true,60907⟩]⟩]

theorem match91 : passed cols frame86 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 449 2) :=
  (batch columns_checked frame86_checked match91).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62186,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62257,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62259,![0,1,2,3,4,5]⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 21,[⟨452,6061,6,false,false,60930⟩]⟩,
   ⟨.face 63,[⟨453,6066,1,true,true,368⟩]⟩]

theorem match93 : passed cols frame87 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 452 2) :=
  (batch columns_checked frame87_checked match93).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover62, ``cover63, ``cover64, ``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover73, ``cover74, ``cover75, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover91, ``cover93] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumPacked1909_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1909

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame88 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60942,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62191,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60941,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 16,[⟨454,6069,5,false,false,102⟩]⟩,
   ⟨.face 17,[⟨455,6072,5,false,false,108⟩]⟩,
   ⟨.face 20,[⟨456,6073,5,true,false,510⟩,⟨457,6074,6,true,true,60941⟩]⟩,
   ⟨.face 21,[⟨458,6075,5,false,false,132⟩,⟨459,6076,6,true,true,60941⟩]⟩,
   ⟨.face 23,[⟨460,6077,6,true,true,60941⟩]⟩,
   ⟨.face 28,[⟨461,6080,6,true,true,60941⟩]⟩]

theorem match94 : passed cols frame88 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 454 8) :=
  (batch columns_checked frame88_checked match94).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62192,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 36,[⟨462,6081,6,false,false,60944⟩]⟩,
   ⟨.face 37,[⟨463,6082,6,false,false,60944⟩]⟩,
   ⟨.face 47,[⟨464,6085,4,true,true,287⟩]⟩]

theorem match95 : passed cols frame89 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 462 3) :=
  (batch columns_checked frame89_checked match95).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,3,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60954,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62136,![0,2,3,4,5,1]⟩,⟨62196,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨62258,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60953,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 36,[⟨465,6090,6,true,true,60953⟩]⟩,
   ⟨.face 37,[⟨466,6095,6,true,true,60953⟩]⟩,
   ⟨.face 63,[⟨467,6099,1,false,false,207265⟩]⟩]

theorem match96 : passed cols frame90 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 465 3) :=
  (batch columns_checked frame90_checked match96).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨60732,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60909,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62264,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60956,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60731,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60910,![0,1,3,4,5,2]⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60955,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 53,[⟨468,6100,6,false,false,60956⟩]⟩,
   ⟨.face 60,[⟨469,6103,6,false,false,60956⟩]⟩,
   ⟨.face 63,[⟨470,6106,1,true,true,368⟩]⟩]

theorem match97 : passed cols frame91 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 468 3) :=
  (batch columns_checked frame91_checked match97).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,4,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60970,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62140,![0,2,3,4,5,1]⟩,⟨62203,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62272,![0,1,2,3,4,5]⟩,⟨62273,![0,1,2,3,4,5]⟩,⟨60969,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 38,[⟨471,6109,6,true,true,60969⟩]⟩,
   ⟨.face 63,[⟨472,6116,3,false,false,334⟩]⟩]

theorem match98 : passed cols frame92 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 471 2) :=
  (batch columns_checked frame92_checked match98).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62151,![0,2,3,4,5,1]⟩,⟨62216,![0,2,3,4,5,1]⟩,⟨62248,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62276,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61020,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61019,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 12,[⟨473,6119,6,false,false,61020⟩]⟩,
   ⟨.face 63,[⟨474,6124,5,true,true,192⟩]⟩]

theorem match99 : passed cols frame93 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 473 2) :=
  (batch columns_checked frame93_checked match99).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60780,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61021,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61026,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62153,![0,2,3,4,5,1]⟩,⟨60779,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61022,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61025,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 36,[⟨475,6127,6,true,true,61025⟩]⟩,
   ⟨.face 45,[⟨476,6132,3,false,false,226⟩]⟩]

theorem match100 : passed cols frame94 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 475 2) :=
  (batch columns_checked frame94_checked match100).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61030,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62250,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62274,![0,1,3,4,5,2]⟩,⟨62279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61029,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 10,[⟨477,6136,2,true,true,63⟩,⟨478,6137,5,true,false,226846⟩]⟩,
   ⟨.face 26,[⟨479,6141,5,true,false,227050⟩]⟩,
   ⟨.face 35,[⟨480,6147,2,true,true,213⟩,⟨481,6148,3,true,false,227142⟩]⟩,
   ⟨.face 36,[⟨482,6153,2,true,true,195⟩]⟩,
   ⟨.face 38,[⟨483,6156,2,true,true,207⟩]⟩,
   ⟨.face 43,[⟨484,6159,6,false,false,61030⟩]⟩,
   ⟨.face 44,[⟨485,6162,2,true,true,243⟩]⟩,
   ⟨.face 62,[⟨486,6165,6,false,false,61030⟩]⟩]

theorem match101 : passed cols frame95 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 477 10) :=
  (batch columns_checked frame95_checked match101).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62161,![0,2,3,4,5,1]⟩,⟨62225,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62286,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,4,5]⟩,⟨61064,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61063,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 63,[⟨487,6170,3,true,true,334⟩]⟩]

theorem match102 : passed cols frame96 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 487 1) :=
  (batch columns_checked frame96_checked match102).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62229,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60978,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩,⟨61076,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,2,3,4,5,1]⟩,⟨60977,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62289,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩,⟨61075,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 24,[⟨488,6173,1,true,true,146⟩]⟩]

theorem match103 : passed cols frame97 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 488 1) :=
  (batch columns_checked frame97_checked match103).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61104,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62171,![0,2,3,4,5,1]⟩,⟨62240,![0,2,3,4,5,1]⟩,⟨62261,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62296,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61103,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 28,[⟨489,6176,6,true,true,61103⟩]⟩,
   ⟨.face 60,[⟨490,6179,5,true,false,558⟩,⟨491,6180,6,true,true,61103⟩]⟩,
   ⟨.face 63,[⟨492,6183,5,false,false,192⟩]⟩]

theorem match104 : passed cols frame98 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 489 4) :=
  (batch columns_checked frame98_checked match104).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62172,![0,2,3,4,5,1]⟩,⟨62241,![0,2,3,4,5,1]⟩,⟨62262,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62293,![0,2,3,4,5,1]⟩,⟨62297,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 38,[⟨493,6186,6,false,false,61106⟩]⟩,
   ⟨.face 42,[⟨494,6189,6,false,false,61106⟩]⟩,
   ⟨.face 44,[⟨495,6192,6,false,false,61106⟩]⟩,
   ⟨.face 60,[⟨496,6195,6,false,false,61106⟩]⟩,
   ⟨.face 63,[⟨497,6198,4,true,true,287⟩]⟩]

theorem match105 : passed cols frame99 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 493 5) :=
  (batch columns_checked frame99_checked match105).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60868,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61022,![0,2,3,4,5,1]⟩,⟨62294,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61108,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62173,![0,2,3,4,5,1]⟩,⟨60867,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨61021,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62298,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61107,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 63,[⟨498,6201,3,false,false,334⟩]⟩]

theorem match106 : passed cols frame100 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 498 1) :=
  (batch columns_checked frame100_checked match106).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62285,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61110,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62174,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62263,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62295,![0,2,3,4,5,1]⟩,⟨62299,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 46,[⟨499,6204,2,true,true,255⟩]⟩,
   ⟨.face 60,[⟨500,6207,6,false,false,61110⟩]⟩]

theorem match107 : passed cols frame101 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 499 2) :=
  (batch columns_checked frame101_checked match107).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,2,3,4,5]⟩,⟨62302,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 2,[⟨501,6208,0,true,true,13⟩]⟩,
   ⟨.face 4,[⟨502,6209,0,true,true,25⟩]⟩,
   ⟨.face 6,[⟨503,6210,0,true,true,37⟩]⟩,
   ⟨.face 32,[⟨504,6211,0,true,true,193⟩]⟩,
   ⟨.face 34,[⟨505,6212,0,true,true,205⟩]⟩,
   ⟨.face 36,[⟨506,6213,0,true,true,217⟩]⟩,
   ⟨.face 38,[⟨507,6214,0,true,true,229⟩]⟩,
   ⟨.face 40,[⟨508,6217,0,true,true,241⟩]⟩,
   ⟨.face 42,[⟨509,6220,0,true,true,253⟩]⟩,
   ⟨.face 44,[⟨510,6223,0,true,true,265⟩]⟩,
   ⟨.face 53,[⟨511,6226,6,false,false,61114⟩]⟩]

theorem match108 : passed cols frame102 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 501 11) :=
  (batch columns_checked frame102_checked match108).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,3,4,5]⟩,⟨62304,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61116,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61115,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 3,[⟨512,6227,6,true,true,61115⟩]⟩,
   ⟨.face 5,[⟨513,6230,6,true,true,61115⟩]⟩,
   ⟨.face 6,[⟨514,6233,6,true,true,61115⟩]⟩,
   ⟨.face 7,[⟨515,6236,6,true,true,61115⟩]⟩]

theorem match109 : passed cols frame103 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 512 4) :=
  (batch columns_checked frame103_checked match109).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![1,2,3,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,3,4,5]⟩,⟨62309,![0,1,2,3,4,5]⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨62086,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62306,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 9,[⟨516,6241,6,false,false,61120⟩]⟩,
   ⟨.face 42,[⟨517,6245,5,true,true,254095⟩]⟩,
   ⟨.face 43,[⟨518,6249,5,true,true,254103⟩]⟩,
   ⟨.face 56,[⟨519,6256,6,true,true,61119⟩]⟩]

theorem match110 : passed cols frame104 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 516 4) :=
  (batch columns_checked frame104_checked match110).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,3,5,4]⟩,⟨62310,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 40,[⟨520,6259,0,true,true,241⟩]⟩]

theorem match111 : passed cols frame105 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 520 1) :=
  (batch columns_checked frame105_checked match111).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62314,![0,1,2,3,4,5]⟩,⟨61130,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 18,[⟨521,6260,0,false,false,109⟩,⟨522,6261,6,true,true,61129⟩]⟩,
   ⟨.face 20,[⟨523,6262,0,false,false,121⟩]⟩,
   ⟨.face 22,[⟨524,6263,0,false,false,133⟩,⟨525,6264,6,true,true,61129⟩]⟩,
   ⟨.face 26,[⟨526,6267,6,true,true,61129⟩]⟩,
   ⟨.face 53,[⟨527,6270,6,true,true,61129⟩]⟩,
   ⟨.face 58,[⟨528,6275,6,true,true,61129⟩]⟩]

theorem match112 : passed cols frame106 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 521 8) :=
  (batch columns_checked frame106_checked match112).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61138,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62315,![0,1,2,3,5,4]⟩,⟨62317,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61137,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 18,[⟨529,6276,5,true,true,114⟩]⟩,
   ⟨.face 21,[⟨530,6279,6,false,false,61138⟩]⟩]

theorem match113 : passed cols frame107 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 529 2) :=
  (batch columns_checked frame107_checked match113).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62316,![0,1,2,3,5,4]⟩,⟨62318,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61140,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62311,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61139,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 32,[⟨531,6280,6,true,true,61139⟩]⟩,
   ⟨.face 34,[⟨532,6281,6,true,true,61139⟩]⟩,
   ⟨.face 35,[⟨533,6282,6,true,true,61139⟩]⟩]

theorem match114 : passed cols frame108 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 531 3) :=
  (batch columns_checked frame108_checked match114).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![1,2,3,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,4,5,3]⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62322,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61150,![0,1,2,3,4,5]⟩]
        else ![⟨62092,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62320,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 42,[⟨534,6286,4,true,true,261199⟩]⟩,
   ⟨.face 46,[⟨535,6292,4,true,true,261243⟩]⟩,
   ⟨.face 57,[⟨536,6297,6,false,false,61150⟩]⟩]

theorem match115 : passed cols frame109 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 534 3) :=
  (batch columns_checked frame109_checked match115).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,2,4,5,3]⟩,⟨62314,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61152,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,4,5,3]⟩,⟨62322,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61151,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 32,[⟨537,6300,6,false,false,61152⟩]⟩,
   ⟨.face 50,[⟨538,6301,6,false,false,61152⟩]⟩,
   ⟨.face 54,[⟨539,6304,6,false,false,61152⟩]⟩,
   ⟨.face 57,[⟨540,6307,0,true,true,337⟩]⟩,
   ⟨.face 58,[⟨541,6310,0,true,true,349⟩]⟩,
   ⟨.face 59,[⟨542,6313,0,true,true,349⟩]⟩]

theorem match116 : passed cols frame110 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 537 6) :=
  (batch columns_checked frame110_checked match116).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,2,4,5,6],
   fun i b => (if b then ![⟨62093,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62323,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62324,![0,1,2,3,4,5]⟩,⟨62325,![0,1,2,3,4,5]⟩,⟨61153,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 5,[⟨543,6314,6,true,true,61153⟩]⟩,
   ⟨.face 11,[⟨544,6317,6,true,true,61153⟩]⟩,
   ⟨.face 17,[⟨545,6320,3,true,false,490⟩]⟩,
   ⟨.face 21,[⟨546,6323,3,true,false,514⟩]⟩,
   ⟨.face 29,[⟨547,6326,6,true,true,61153⟩]⟩,
   ⟨.face 41,[⟨548,6329,3,false,false,202⟩]⟩,
   ⟨.face 57,[⟨549,6334,3,false,false,298⟩]⟩]

theorem match117 : passed cols frame111 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 543 7) :=
  (batch columns_checked frame111_checked match117).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62301,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61158,![0,1,2,3,4,5]⟩,⟨62328,![0,1,2,3,4,5]⟩,⟨61160,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61157,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61159,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 11,[⟨550,6337,6,false,false,61160⟩]⟩,
   ⟨.face 12,[⟨551,6338,0,true,true,73⟩,⟨552,6339,6,false,false,61160⟩]⟩,
   ⟨.face 15,[⟨553,6342,6,false,false,61160⟩]⟩,
   ⟨.face 40,[⟨554,6347,0,true,true,241⟩,⟨555,6348,6,false,false,61160⟩]⟩,
   ⟨.face 41,[⟨556,6351,0,true,true,241⟩]⟩]

theorem match118 : passed cols frame112 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 550 7) :=
  (batch columns_checked frame112_checked match118).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨62098,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,5,4]⟩,⟨62334,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61170,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61169,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 0,[⟨557,6356,5,false,false,6⟩]⟩,
   ⟨.face 1,[⟨558,6359,5,false,false,12⟩]⟩,
   ⟨.face 11,[⟨559,6363,1,true,true,266247⟩,⟨560,6364,6,true,true,61169⟩]⟩,
   ⟨.face 13,[⟨561,6367,6,true,true,61169⟩]⟩,
   ⟨.face 25,[⟨562,6370,6,true,true,61169⟩]⟩,
   ⟨.face 29,[⟨563,6375,6,true,true,61169⟩]⟩,
   ⟨.face 33,[⟨564,6378,5,false,false,12⟩]⟩,
   ⟨.face 40,[⟨565,6381,6,true,true,61169⟩]⟩,
   ⟨.face 43,[⟨566,6384,5,true,false,456⟩,⟨567,6385,6,true,true,61169⟩]⟩,
   ⟨.face 49,[⟨568,6390,5,false,false,108⟩]⟩,
   ⟨.face 56,[⟨569,6395,5,false,false,150⟩]⟩,
   ⟨.face 57,[⟨570,6398,5,false,false,156⟩]⟩]

theorem match119 : passed cols frame113 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 557 14) :=
  (batch columns_checked frame113_checked match119).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61171,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61176,![0,1,2,3,4,5]⟩]
        else ![⟨62100,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62333,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61172,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61175,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 40,[⟨571,6401,3,false,true,580⟩]⟩,
   ⟨.face 43,[⟨572,6404,6,false,false,61176⟩]⟩]

theorem match120 : passed cols frame114 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 571 2) :=
  (batch columns_checked frame114_checked match120).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover118, ``cover119, ``cover120] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame115 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62341,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61193,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61198,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62343,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61194,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61197,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 8,[⟨573,6407,0,true,false,433⟩]⟩,
   ⟨.face 42,[⟨574,6412,1,true,true,274283⟩,⟨575,6413,6,true,true,61197⟩]⟩,
   ⟨.face 44,[⟨576,6416,6,true,true,61197⟩]⟩,
   ⟨.face 45,[⟨577,6419,0,false,false,265⟩]⟩]

theorem match121 : passed cols frame115 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 573 5) :=
  (batch columns_checked frame115_checked match121).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨62109,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61206,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62348,![0,1,2,3,4,5]⟩,⟨61205,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 19,[⟨578,6422,6,true,true,61205⟩]⟩,
   ⟨.face 20,[⟨579,6425,3,false,false,124⟩]⟩,
   ⟨.face 21,[⟨580,6426,3,false,false,130⟩,⟨581,6427,6,true,true,61205⟩]⟩,
   ⟨.face 28,[⟨582,6430,3,false,false,124⟩]⟩,
   ⟨.face 49,[⟨583,6433,6,true,true,61205⟩]⟩,
   ⟨.face 57,[⟨584,6436,3,false,false,298⟩]⟩]

theorem match122 : passed cols frame116 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 578 7) :=
  (batch columns_checked frame116_checked match122).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,3,4,5,2]⟩,⟨61157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61216,![0,1,2,3,4,5]⟩,⟨61218,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61158,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61215,![0,1,2,3,4,5]⟩,⟨61217,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 27,[⟨585,6439,6,false,false,61218⟩]⟩,
   ⟨.face 28,[⟨586,6440,0,true,true,169⟩,⟨587,6441,6,false,false,61218⟩]⟩,
   ⟨.face 31,[⟨588,6444,6,false,false,61218⟩]⟩]

theorem match123 : passed cols frame117 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 585 4) :=
  (batch columns_checked frame117_checked match123).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨62117,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62354,![0,1,2,4,5,3]⟩,⟨62357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61238,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61237,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 29,[⟨589,6447,6,true,true,61237⟩]⟩,
   ⟨.face 59,[⟨590,6450,6,true,true,61237⟩]⟩]

theorem match124 : passed cols frame118 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 589 2) :=
  (batch columns_checked frame118_checked match124).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62347,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61240,![0,1,2,3,4,5]⟩]
        else ![⟨62118,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62355,![0,1,2,4,5,3]⟩,⟨62358,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61239,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 9,[⟨591,6453,6,false,false,61240⟩]⟩,
   ⟨.face 13,[⟨592,6458,6,false,false,61240⟩]⟩,
   ⟨.face 32,[⟨593,6463,4,true,true,197⟩]⟩,
   ⟨.face 33,[⟨594,6466,4,true,true,203⟩]⟩,
   ⟨.face 37,[⟨595,6471,6,false,false,61240⟩]⟩,
   ⟨.face 40,[⟨596,6474,4,true,true,245⟩]⟩,
   ⟨.face 43,[⟨597,6479,4,true,true,263⟩,⟨598,6480,6,false,false,61240⟩]⟩,
   ⟨.face 56,[⟨599,6485,4,true,true,245⟩,⟨600,6486,6,false,false,61240⟩]⟩,
   ⟨.face 59,[⟨601,6489,6,false,false,61240⟩]⟩,
   ⟨.face 61,[⟨602,6492,4,false,true,659⟩,⟨603,6493,6,false,false,61240⟩]⟩]

theorem match125 : passed cols frame119 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 591 13) :=
  (batch columns_checked frame119_checked match125).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨62119,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61171,![0,1,3,4,5,2]⟩,⟨62348,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62356,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61242,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61172,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61241,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 17,[⟨604,6496,3,false,false,106⟩]⟩,
   ⟨.face 53,[⟨605,6499,3,false,false,322⟩]⟩,
   ⟨.face 59,[⟨606,6502,6,true,true,61241⟩]⟩]

theorem match126 : passed cols frame120 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 604 3) :=
  (batch columns_checked frame120_checked match126).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62322,![0,1,3,4,5,2]⟩,⟨61193,![0,1,3,4,5,2]⟩,⟨61215,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61264,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61194,![0,1,3,4,5,2]⟩,⟨61216,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62363,![0,1,3,4,5,2]⟩,⟨61256,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61263,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 59,[⟨607,6505,6,false,false,61264⟩]⟩]

theorem match127 : passed cols frame121 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 607 1) :=
  (batch columns_checked frame121_checked match127).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61282,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61281,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 35,[⟨608,6506,6,true,true,61281⟩]⟩]

theorem match128 : passed cols frame122 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 608 1) :=
  (batch columns_checked frame122_checked match128).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,3,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62373,![0,1,2,3,4,5]⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨61284,![0,1,2,3,4,5]⟩]
        else ![⟨62129,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62369,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61283,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 5,[⟨609,6511,6,true,true,61283⟩]⟩]

theorem match129 : passed cols frame123 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 609 1) :=
  (batch columns_checked frame123_checked match129).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,3,4,9,11],
   fun i b => (if b then ![⟨62131,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62309,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62374,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61292,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62376,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61291,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 9,[⟨610,6517,2,true,true,298907⟩]⟩,
   ⟨.face 42,[⟨611,6522,6,false,false,61292⟩]⟩]

theorem match130 : passed cols frame124 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 610 2) :=
  (batch columns_checked frame124_checked match130).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62381,![0,1,2,3,4,5]⟩,⟨61304,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61303,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 22,[⟨612,6523,0,false,false,133⟩,⟨613,6524,6,true,true,61303⟩]⟩,
   ⟨.face 28,[⟨614,6527,6,true,true,61303⟩]⟩,
   ⟨.face 30,[⟨615,6530,6,true,true,61303⟩]⟩,
   ⟨.face 55,[⟨616,6533,6,true,true,61303⟩]⟩]

theorem match131 : passed cols frame125 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 612 5) :=
  (batch columns_checked frame125_checked match131).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62315,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61316,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62370,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61315,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 22,[⟨617,6534,6,false,false,61316⟩]⟩,
   ⟨.face 23,[⟨618,6535,6,false,false,61316⟩]⟩]

theorem match132 : passed cols frame126 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 617 2) :=
  (batch columns_checked frame126_checked match132).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61318,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62316,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62377,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61317,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 36,[⟨619,6536,6,true,true,61317⟩]⟩,
   ⟨.face 38,[⟨620,6537,6,true,true,61317⟩]⟩,
   ⟨.face 39,[⟨621,6538,6,true,true,61317⟩]⟩,
   ⟨.face 44,[⟨622,6541,4,false,false,269⟩]⟩,
   ⟨.face 47,[⟨623,6544,4,false,false,287⟩]⟩]

theorem match133 : passed cols frame127 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 619 5) :=
  (batch columns_checked frame127_checked match133).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,3,8,9,11],
   fun i b => (if b then ![⟨62136,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61328,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62320,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨62380,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61327,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 36,[⟨624,6549,6,false,false,61328⟩]⟩]

theorem match134 : passed cols frame128 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 624 1) :=
  (batch columns_checked frame128_checked match134).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61330,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62321,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62375,![0,1,3,4,5,2]⟩,⟨62381,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61329,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 6,[⟨625,6554,6,true,true,61329⟩]⟩,
   ⟨.face 22,[⟨626,6557,0,false,false,133⟩]⟩,
   ⟨.face 48,[⟨627,6560,0,false,false,289⟩]⟩,
   ⟨.face 54,[⟨628,6561,0,false,false,325⟩,⟨629,6562,6,true,true,61329⟩]⟩,
   ⟨.face 61,[⟨630,6567,0,false,false,361⟩,⟨631,6568,6,true,true,61329⟩]⟩]

theorem match135 : passed cols frame129 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 625 7) :=
  (batch columns_checked frame129_checked match135).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,4,5,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61352,![0,1,2,3,4,5]⟩,⟨62397,![0,1,2,3,4,5]⟩,⟨61354,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61351,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61353,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 8,[⟨632,6569,0,false,true,433⟩]⟩]

theorem match136 : passed cols frame130 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 632 1) :=
  (batch columns_checked frame130_checked match136).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨62146,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61376,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62334,![0,2,3,4,5,1]⟩,⟨62369,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62404,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61375,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 4,[⟨633,6574,5,false,false,30⟩]⟩,
   ⟨.face 9,[⟨634,6577,5,false,false,60⟩]⟩,
   ⟨.face 44,[⟨635,6580,6,true,true,61375⟩]⟩,
   ⟨.face 53,[⟨636,6585,5,false,false,132⟩]⟩]

theorem match137 : passed cols frame131 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 633 4) :=
  (batch columns_checked frame131_checked match137).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61377,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61382,![0,1,2,3,4,5]⟩]
        else ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62336,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62401,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61378,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61381,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 13,[⟨637,6588,3,true,true,34⟩]⟩,
   ⟨.face 41,[⟨638,6591,3,false,true,586⟩,⟨639,6592,6,false,false,61382⟩]⟩,
   ⟨.face 44,[⟨640,6595,6,false,false,61382⟩]⟩]

theorem match138 : passed cols frame132 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 637 4) :=
  (batch columns_checked frame132_checked match138).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62391,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61386,![0,1,2,3,4,5]⟩]
        else ![⟨62149,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61385,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 9,[⟨641,6598,2,false,false,57⟩]⟩,
   ⟨.face 13,[⟨642,6601,2,false,false,57⟩]⟩,
   ⟨.face 40,[⟨643,6606,2,false,false,243⟩,⟨644,6607,6,true,true,61385⟩]⟩,
   ⟨.face 43,[⟨645,6610,2,false,false,261⟩]⟩,
   ⟨.face 44,[⟨646,6613,6,true,true,61385⟩]⟩]

theorem match139 : passed cols frame133 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 641 6) :=
  (batch columns_checked frame133_checked match139).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61401,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61406,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62343,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62407,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61402,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61405,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 13,[⟨647,6616,6,false,false,61406⟩]⟩,
   ⟨.face 40,[⟨648,6619,0,true,true,241⟩]⟩,
   ⟨.face 41,[⟨649,6622,0,false,true,625⟩,⟨650,6623,6,false,false,61406⟩]⟩,
   ⟨.face 46,[⟨651,6626,6,false,false,61406⟩]⟩,
   ⟨.face 47,[⟨652,6629,6,false,false,61406⟩]⟩]

theorem match140 : passed cols frame134 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 647 6) :=
  (batch columns_checked frame134_checked match140).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61418,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,3,4,5]⟩,⟨61417,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 38,[⟨653,6631,5,true,false,332098⟩]⟩,
   ⟨.face 46,[⟨654,6634,4,true,true,281⟩]⟩]

theorem match141 : passed cols frame135 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 653 2) :=
  (batch columns_checked frame135_checked match141).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,5,6,8,10],
   fun i b => (if b then ![⟨62158,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62389,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61420,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62414,![0,1,2,3,4,5]⟩,⟨61419,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 17,[⟨655,6635,6,true,true,61419⟩]⟩]

theorem match142 : passed cols frame136 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 655 1) :=
  (batch columns_checked frame136_checked match142).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61352,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61442,![0,1,2,3,4,5]⟩,⟨61444,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,2,3,4,5,1]⟩,⟨61351,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61441,![0,1,2,3,4,5]⟩,⟨61443,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 31,[⟨656,6638,6,true,true,61443⟩]⟩]

theorem match143 : passed cols frame137 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 656 1) :=
  (batch columns_checked frame137_checked match143).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62357,![0,2,3,4,5,1]⟩,⟨62383,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61464,![0,1,2,3,4,5]⟩]
        else ![⟨62167,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62404,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61463,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 28,[⟨657,6641,6,true,true,61463⟩]⟩,
   ⟨.face 45,[⟨658,6644,6,false,false,61464⟩]⟩,
   ⟨.face 60,[⟨659,6647,6,true,true,61463⟩]⟩]

theorem match144 : passed cols frame138 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 657 3) :=
  (batch columns_checked frame138_checked match144).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨62168,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61466,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62358,![0,2,3,4,5,1]⟩,⟨62384,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62413,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61465,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 13,[⟨660,6650,6,true,true,61465⟩]⟩,
   ⟨.face 36,[⟨661,6655,4,false,false,221⟩]⟩,
   ⟨.face 37,[⟨662,6659,3,false,false,345441⟩,⟨663,6660,4,false,false,227⟩]⟩,
   ⟨.face 47,[⟨664,6662,1,false,true,345512⟩]⟩]

theorem match145 : passed cols frame139 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 660 5) :=
  (batch columns_checked frame139_checked match145).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62415,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61470,![0,1,2,3,4,5]⟩]
        else ![⟨62170,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62405,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62423,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61469,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 41,[⟨665,6665,6,true,true,61469⟩]⟩,
   ⟨.face 56,[⟨666,6668,6,true,true,61469⟩]⟩,
   ⟨.face 63,[⟨667,6671,2,false,false,357⟩]⟩]

theorem match146 : passed cols frame140 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 665 3) :=
  (batch columns_checked frame140_checked match146).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![2,3,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62304,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,3,4,5]⟩,⟨62440,![0,1,2,3,4,5]⟩,⟨61503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 58,[⟨668,6678,6,false,false,61504⟩]⟩]

theorem match147 : passed cols frame141 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 668 1) :=
  (batch columns_checked frame141_checked match147).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61546,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62449,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62451,![0,1,2,3,4,5]⟩,⟨61545,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 16,[⟨669,6679,1,false,false,98⟩]⟩]

theorem match148 : passed cols frame142 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 669 1) :=
  (batch columns_checked frame142_checked match148).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62430,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61552,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62452,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62454,![0,1,2,3,4,5]⟩,⟨61551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 22,[⟨670,6680,6,false,false,61552⟩]⟩,
   ⟨.face 24,[⟨671,6683,6,false,false,61552⟩]⟩,
   ⟨.face 30,[⟨672,6686,6,false,false,61552⟩]⟩]

theorem match149 : passed cols frame143 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 670 3) :=
  (batch columns_checked frame143_checked match149).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,2,3,5,4]⟩,⟨62460,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 16,[⟨673,6687,5,false,false,102⟩]⟩,
   ⟨.face 17,[⟨674,6688,5,false,false,108⟩]⟩,
   ⟨.face 18,[⟨675,6689,5,false,false,114⟩]⟩,
   ⟨.face 50,[⟨676,6690,6,true,true,61573⟩]⟩]

theorem match150 : passed cols frame144 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 673 4) :=
  (batch columns_checked frame144_checked match150).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame145 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62446,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62459,![0,1,2,3,5,4]⟩,⟨62461,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 0,[⟨677,6693,6,false,false,61576⟩]⟩,
   ⟨.face 2,[⟨678,6696,6,false,false,61576⟩]⟩,
   ⟨.face 4,[⟨679,6701,6,false,false,61576⟩]⟩,
   ⟨.face 6,[⟨680,6706,6,false,false,61576⟩]⟩,
   ⟨.face 9,[⟨681,6711,6,false,false,61576⟩]⟩,
   ⟨.face 32,[⟨682,6712,4,true,true,197⟩,⟨683,6713,6,false,false,61576⟩]⟩,
   ⟨.face 33,[⟨684,6714,4,true,true,203⟩]⟩,
   ⟨.face 34,[⟨685,6715,4,true,true,209⟩,⟨686,6716,6,false,false,61576⟩]⟩,
   ⟨.face 38,[⟨687,6719,4,true,true,233⟩]⟩,
   ⟨.face 41,[⟨688,6722,6,false,false,61576⟩]⟩,
   ⟨.face 52,[⟨689,6725,6,false,false,61576⟩]⟩,
   ⟨.face 54,[⟨690,6728,6,false,false,61576⟩]⟩,
   ⟨.face 58,[⟨691,6731,4,true,true,257⟩]⟩]

theorem match151 : passed cols frame145 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 677 15) :=
  (batch columns_checked frame145_checked match151).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![2,3,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62444,![0,1,3,4,5,2]⟩,⟨62453,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62468,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61600,![0,1,2,3,4,5]⟩]
        else ![⟨62194,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62461,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62466,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 32,[⟨692,6736,6,true,true,61599⟩]⟩,
   ⟨.face 35,[⟨693,6741,6,true,true,61599⟩]⟩]

theorem match152 : passed cols frame146 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 692 2) :=
  (batch columns_checked frame146_checked match152).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62445,![0,1,3,4,5,2]⟩,⟨62454,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61602,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62467,![0,1,2,4,5,3]⟩,⟨62468,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61601,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 48,[⟨694,6742,0,true,true,289⟩]⟩,
   ⟨.face 54,[⟨695,6745,6,false,false,61602⟩]⟩,
   ⟨.face 56,[⟨696,6748,6,false,false,61602⟩]⟩]

theorem match153 : passed cols frame147 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 694 3) :=
  (batch columns_checked frame147_checked match153).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![2,4,5,6,7],
   fun i b => (if b then ![⟨62198,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61614,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62323,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62470,![0,1,2,3,4,5]⟩,⟨62471,![0,1,2,3,4,5]⟩,⟨61613,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 19,[⟨697,6751,6,true,true,61613⟩]⟩,
   ⟨.face 41,[⟨698,6756,3,false,false,202⟩]⟩,
   ⟨.face 57,[⟨699,6763,3,false,false,298⟩]⟩]

theorem match154 : passed cols frame148 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 697 3) :=
  (batch columns_checked frame148_checked match154).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![2,4,5,6,9],
   fun i b => (if b then ![⟨62200,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61618,![0,1,2,3,4,5]⟩,⟨61620,![0,1,2,3,4,5]⟩,⟨61622,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61617,![0,1,2,3,4,5]⟩,⟨61619,![0,1,2,3,4,5]⟩,⟨61621,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 13,[⟨700,6766,6,false,false,61622⟩]⟩]

theorem match155 : passed cols frame149 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 700 1) :=
  (batch columns_checked frame149_checked match155).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61632,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61634,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62326,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62429,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61631,![0,1,2,3,4,5]⟩,⟨62477,![0,1,2,3,4,5]⟩,⟨61633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 9,[⟨701,6769,0,false,false,49⟩]⟩,
   ⟨.face 14,[⟨702,6772,6,true,true,61633⟩]⟩,
   ⟨.face 41,[⟨703,6777,0,false,false,241⟩]⟩,
   ⟨.face 42,[⟨704,6780,0,false,false,253⟩]⟩]

theorem match156 : passed cols frame150 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 701 4) :=
  (batch columns_checked frame150_checked match156).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62331,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62436,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62482,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61662,![0,1,2,3,4,5]⟩]
        else ![⟨62210,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62481,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 9,[⟨705,6783,6,false,false,61662⟩]⟩,
   ⟨.face 10,[⟨706,6786,6,false,false,61662⟩]⟩,
   ⟨.face 27,[⟨707,6789,6,false,false,61662⟩]⟩,
   ⟨.face 33,[⟨708,6794,5,true,true,12⟩]⟩,
   ⟨.face 57,[⟨709,6799,5,true,true,156⟩]⟩]

theorem match157 : passed cols frame151 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 705 5) :=
  (batch columns_checked frame151_checked match157).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨62215,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61619,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61672,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61681,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61686,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61620,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61671,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61682,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61685,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 32,[⟨710,6804,6,false,false,61686⟩]⟩,
   ⟨.face 40,[⟨711,6807,1,true,true,242⟩]⟩,
   ⟨.face 42,[⟨712,6810,6,true,true,61685⟩]⟩,
   ⟨.face 57,[⟨713,6813,1,true,true,344⟩]⟩,
   ⟨.face 58,[⟨714,6817,4,true,true,403451⟩]⟩]

theorem match158 : passed cols frame152 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 710 5) :=
  (batch columns_checked frame152_checked match158).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61692,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61701,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61706,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62341,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62444,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61691,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61702,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 10,[⟨715,6820,6,true,true,61705⟩]⟩,
   ⟨.face 34,[⟨716,6823,6,true,true,61705⟩]⟩,
   ⟨.face 41,[⟨717,6826,0,false,false,241⟩]⟩]

theorem match159 : passed cols frame153 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 715 3) :=
  (batch columns_checked frame153_checked match159).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![2,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62485,![0,1,2,3,4,5]⟩,⟨61722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 12,[⟨718,6827,4,false,false,77⟩]⟩,
   ⟨.face 15,[⟨719,6828,4,false,false,95⟩]⟩]

theorem match160 : passed cols frame154 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 718 2) :=
  (batch columns_checked frame154_checked match160).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![2,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62345,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62486,![0,1,2,3,4,5]⟩,⟨61724,![0,1,2,3,4,5]⟩]
        else ![⟨62218,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62470,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62483,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 57,[⟨720,6833,3,true,true,298⟩]⟩]

theorem match161 : passed cols frame155 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 720 1) :=
  (batch columns_checked frame155_checked match161).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,2,3,4,5,1]⟩,⟨61618,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62487,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61734,![0,1,2,3,4,5]⟩,⟨61736,![0,1,2,3,4,5]⟩]
        else ![⟨62222,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61617,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩,⟨61735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 29,[⟨721,6836,6,true,true,61735⟩]⟩,
   ⟨.face 58,[⟨722,6840,5,false,false,417273⟩]⟩]

theorem match162 : passed cols frame156 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 721 2) :=
  (batch columns_checked frame156_checked match162).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨62349,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62452,![0,2,3,4,5,1]⟩,⟨61632,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61748,![0,1,2,3,4,5]⟩,⟨61750,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61631,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62490,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61747,![0,1,2,3,4,5]⟩,⟨61749,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 25,[⟨723,6843,0,true,true,145⟩]⟩,
   ⟨.face 30,[⟨724,6846,6,false,false,61750⟩]⟩]

theorem match163 : passed cols frame157 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 723 2) :=
  (batch columns_checked frame157_checked match163).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62355,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62461,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62485,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61776,![0,1,2,3,4,5]⟩]
        else ![⟨62235,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62494,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61775,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 11,[⟨725,6849,6,false,false,61776⟩]⟩,
   ⟨.face 34,[⟨726,6854,4,true,true,209⟩]⟩,
   ⟨.face 46,[⟨727,6859,4,true,true,281⟩]⟩]

theorem match164 : passed cols frame158 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 725 3) :=
  (batch columns_checked frame158_checked match164).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨62239,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61682,![0,2,3,4,5,1]⟩,⟨61734,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61779,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61788,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62464,![0,2,3,4,5,1]⟩,⟨61681,![0,2,3,4,5,1]⟩,⟨61733,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61780,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61787,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 25,[⟨728,6862,6,false,false,61788⟩]⟩,
   ⟨.face 56,[⟨729,6865,1,true,true,338⟩,⟨730,6866,6,true,true,61787⟩]⟩,
   ⟨.face 58,[⟨731,6869,1,true,true,338⟩]⟩,
   ⟨.face 59,[⟨732,6870,6,false,false,61788⟩]⟩]

theorem match165 : passed cols frame159 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 728 5) :=
  (batch columns_checked frame159_checked match165).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62510,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62530,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 35,[⟨733,6873,6,false,false,61930⟩]⟩]

theorem match166 : passed cols frame160 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 733 1) :=
  (batch columns_checked frame160_checked match166).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![3,7,8,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62467,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62516,![0,2,3,4,5,1]⟩,⟨62526,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 52,[⟨734,6874,0,true,true,313⟩,⟨735,6875,6,false,false,61944⟩]⟩]

theorem match167 : passed cols frame161 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 734 2) :=
  (batch columns_checked frame161_checked match167).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![4,5,6,7,8],
   fun i b => (if b then ![⟨62265,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61950,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62387,![1,2,3,4,5,0]⟩,⟨62469,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62533,![0,1,2,3,4,5]⟩,⟨62534,![0,1,2,3,4,5]⟩,⟨61949,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 63,[⟨736,6880,3,false,false,334⟩]⟩]

theorem match168 : passed cols frame162 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 736 1) :=
  (batch columns_checked frame162_checked match168).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![4,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62496,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61958,![0,1,2,3,4,5]⟩,⟨61960,![0,1,2,3,4,5]⟩,⟨61962,![0,1,2,3,4,5]⟩]
        else ![⟨62267,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62472,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61957,![0,1,2,3,4,5]⟩,⟨61959,![0,1,2,3,4,5]⟩,⟨61961,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 9,[⟨737,6883,1,false,false,56⟩]⟩,
   ⟨.face 12,[⟨738,6886,6,true,true,61961⟩]⟩]

theorem match169 : passed cols frame163 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 737 2) :=
  (batch columns_checked frame163_checked match169).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![4,5,7,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨62393,![1,2,3,4,5,0]⟩,⟨62475,![1,2,3,4,5,0]⟩,⟨62501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61978,![0,1,2,3,4,5]⟩,⟨62537,![0,1,2,3,4,5]⟩,⟨61980,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61977,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61979,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 10,[⟨739,6889,0,true,true,61⟩]⟩]

theorem match170 : passed cols frame164 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 739 1) :=
  (batch columns_checked frame164_checked match170).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![4,6,7,8,9],
   fun i b => (if b then ![⟨62276,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62004,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62399,![1,2,3,4,5,0]⟩,⟨62481,![1,2,3,4,5,0]⟩,⟨62507,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62003,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 13,[⟨740,6892,6,true,true,62003⟩]⟩,
   ⟨.face 63,[⟨741,6895,5,false,false,192⟩]⟩]

theorem match171 : passed cols frame165 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 740 2) :=
  (batch columns_checked frame165_checked match171).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62401,![1,2,3,4,5,0]⟩,⟨61657,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62005,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62010,![0,1,2,3,4,5]⟩]
        else ![⟨62278,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61658,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62534,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62006,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62009,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 37,[⟨742,6898,6,false,false,62010⟩]⟩,
   ⟨.face 45,[⟨743,6901,3,true,true,226⟩]⟩]

theorem match172 : passed cols frame166 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 742 2) :=
  (batch columns_checked frame166_checked match172).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62402,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62509,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62535,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62540,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62014,![0,1,2,3,4,5]⟩]
        else ![⟨62279,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 41,[⟨744,6904,6,true,true,62013⟩]⟩,
   ⟨.face 59,[⟨745,6907,2,false,false,357⟩]⟩]

theorem match173 : passed cols frame167 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 744 2) :=
  (batch columns_checked frame167_checked match173).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61691,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62537,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62027,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62032,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62407,![1,2,3,4,5,0]⟩,⟨61692,![1,2,3,4,5,0]⟩,⟨62515,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62028,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62031,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 14,[⟨746,6910,6,true,true,62031⟩]⟩,
   ⟨.face 44,[⟨747,6913,6,true,true,62031⟩]⟩]

theorem match174 : passed cols frame168 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 746 2) :=
  (batch columns_checked frame168_checked match174).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![5,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62040,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62541,![0,1,2,3,4,5]⟩,⟨62039,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 35,[⟨748,6916,4,true,true,215⟩]⟩,
   ⟨.face 46,[⟨749,6919,4,true,true,281⟩]⟩]

theorem match175 : passed cols frame169 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 748 2) :=
  (batch columns_checked frame169_checked match175).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![5,6,7,8,10],
   fun i b => (if b then ![⟨62286,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62042,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62410,![1,2,3,4,5,0]⟩,⟨62483,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62542,![0,1,2,3,4,5]⟩,⟨62041,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 63,[⟨750,6922,3,false,false,334⟩]⟩]

theorem match176 : passed cols frame170 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 750 1) :=
  (batch columns_checked frame170_checked match176).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![5,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62048,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62485,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62535,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62541,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62543,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62047,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 56,[⟨751,6927,6,true,true,62047⟩]⟩,
   ⟨.face 63,[⟨752,6931,2,false,false,506913⟩]⟩]

theorem match177 : passed cols frame171 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 751 2) :=
  (batch columns_checked frame171_checked match177).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![5,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62520,![1,2,3,4,5,0]⟩,⟨61957,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩,⟨62054,![0,1,2,3,4,5]⟩]
        else ![⟨62289,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62487,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61958,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62051,![0,1,2,3,4,5]⟩,⟨62053,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 25,[⟨753,6934,1,false,false,152⟩]⟩,
   ⟨.face 28,[⟨754,6937,6,true,true,62053⟩]⟩]

theorem match178 : passed cols frame172 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 753 2) :=
  (batch columns_checked frame172_checked match178).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨62296,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62420,![1,2,3,4,5,0]⟩,⟨62493,![1,2,3,4,5,0]⟩,⟨62528,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 29,[⟨755,6942,1,true,false,515682⟩,⟨756,6943,5,true,false,564⟩,⟨757,6944,6,true,true,62073⟩]⟩]

theorem match179 : passed cols frame173 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 755 3) :=
  (batch columns_checked frame173_checked match179).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62421,![1,2,3,4,5,0]⟩,⟨62494,![1,2,3,4,5,0]⟩,⟨62529,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62541,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62076,![0,1,2,3,4,5]⟩]
        else ![⟨62297,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62075,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 39,[⟨758,6947,6,false,false,62076⟩]⟩,
   ⟨.face 45,[⟨759,6951,6,false,false,62076⟩]⟩]

theorem match180 : passed cols frame174 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 758 2) :=
  (batch columns_checked frame174_checked match180).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62299,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62540,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62423,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62530,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62543,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62079,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 43,[⟨760,6954,6,false,false,62080⟩]⟩,
   ⟨.face 58,[⟨761,6957,6,false,false,62080⟩]⟩]

theorem match181 : passed cols frame175 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 760 2) :=
  (batch columns_checked frame175_checked match181).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61779,![1,2,3,4,5,0]⟩,⟨62531,![1,2,3,4,5,0]⟩,⟨62017,![1,2,3,4,5,0]⟩,⟨62051,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62082,![0,1,2,3,4,5]⟩]
        else ![⟨62300,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61780,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62018,![1,2,3,4,5,0]⟩,⟨62052,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 60,[⟨762,6960,6,true,true,62081⟩]⟩]

theorem match182 : passed cols frame176 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 762 1) :=
  (batch columns_checked frame176_checked match182).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section SumComplete1909
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1909_00
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1909_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1909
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

theorem complete : Covers (List.range 764) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1909

-- cert35 section MultiArith1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1909

/-! Interpret the four determinant blocks of the point 1909 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1909 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1909.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1909.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1909.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1909.bindings base B r
  have low' : Trace414.Low (MinorProducts1909.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1909.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1909.truth base B r,MinorProducts1909.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1909.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1909.sound prod
    (SumBatch1909.all SumBatch1909.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section MultiEnd1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1909

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1909
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x7ab8e2208,0x3aa080008) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1909

-- cert35 section Point1909Section
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1909Keys
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1909

/-! Qualitative permanence for all 5 signed applications of point 1909.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1909Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1909Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1909.required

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

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1909Section

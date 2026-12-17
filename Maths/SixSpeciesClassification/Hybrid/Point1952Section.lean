import Maths.SixSpeciesClassification.Hybrid.FrontierRefute1952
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

-- cert31 section MultiRefute1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1952 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section MultiPrefix1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4568
def cramer : Clauses := (raw.drop 4568).take 229
def walls : Clauses := (raw.drop 4797).take 144
def columns : Clauses := (raw.drop 4941).take 157
def incidence : Clauses := (raw.drop 5098).take 2112
def gains : Clauses := (raw.drop 7210).take 785
def ordered : Clauses := (raw.drop 7995).take 232
def connected : Clauses := (raw.drop 8227).take 1609
def saturation : Clauses := (raw.drop 9836).take 103
def portfolios : Clauses := raw.drop 9939
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 9940 ∧
    weak.length = 4568 ∧
    cramer.length = 229 ∧
    walls.length = 144 ∧
    columns.length = 157 ∧
    incidence.length = 2112 ∧
    gains.length = 785 ∧
    ordered.length = 232 ∧
    connected.length = 1609 ∧
    saturation.length = 103 ∧
    portfolios.length = 1 := by
  have total : raw.length = 9940 := by decide +kernel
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
  refine join 4568 h0 ?_
  refine join 229 h1 ?_
  rw [List.drop_drop]
  refine join 144 h2 ?_
  rw [List.drop_drop]
  refine join 157 h3 ?_
  rw [List.drop_drop]
  refine join 2112 h4 ?_
  rw [List.drop_drop]
  refine join 785 h5 ?_
  rw [List.drop_drop]
  refine join 232 h6 ?_
  rw [List.drop_drop]
  refine join 1609 h7 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section MultiGraph1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1952.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section MultiPortfolio1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioFrontierResident
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 1952 excludes subsets of the given
11-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1952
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioFrontierResident.group .p1952))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioFrontierResident.key .p1952) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioFrontierResident.not_saturated .p1952 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioFrontierResident.key .p1952) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioFrontierResident.key .p1952) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1952

-- cert31 section MultiTrace1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1952

/-! One group of 11 faces at point 1952. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62503,504092,551975,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1382,5162,6422,1402,5182,6442,7882,9142,7962,9222,1702,5482,6742,20602,25642,8282,9542,28442,8302,9562,28462,2022,
    5802,7062,20922,25962,41082,42342,46122,47382,2042,5822,7082,20942,25982,41102,42362,46142,47402,2142,5922,7182,21042,26082,
    41202,42462,46242,47502,2162,5942,7202,21062,26102,41222,42482,46262,47522,8522,9782,28682,48842,50102,56402,57662,2242,6022,
    7282,21142,26182,41302,42562,46342,47602,61462,2342,6122,7382,21242,26282,41402,42662,46442,47702,61562,2382,6162,7422,21282,
    26322,41442,42702,46482,47742,61602,123,1383,2643,3903,5163,6423,8943,326464,326465,326466,247084,247085,247086,167704,167705,167706,
    88324,88326,8944,8946,8948,10203,11463,12723,13983,15243,16503,17763,19023,20283,21543,22803,24063,25323,26583,345364,345365,345366,
    265984,265985,265986,186604,186605,186606,107224,29103,30363,31623,32883,34143,35403,36663,37923,39183,40443,41703,42963,44223,45483,46743,
    48003,49263,50523,51783,53043,54303,55563,56823,58083,59343,60603,61863,63123,64383,65643,66903,68163,69423,70683,71943,73203,74463,
    75723,76983,78243,129,143,1403,2663,3923,5183,6443,7703,10223,11483,12743,14003,15263,16523,17783,19043,20303,21563,22823,
    24083,25343,26603,345384,345385,345386,266004,266005,266006,186624,186625,186626,107244,107246,27864,27866,27867,29123,30383,31643,32903,34163,
    35423,36683,37943,39203,40463,41723,42983,44243,45503,46763,48023,49283,50543,51803,53063,54323,55583,56843,58103,59363,60623,61883,
    63143,64403,65663,66923,68183,69443,70703,71963,73223,74483,75743,77003,78263,149,443,1703,2963,4223,5483,6743,8003,9263,
    10523,11783,13043,14303,15563,16823,18083,19343,20603,21863,23123,24383,25643,26903,29423,30683,31943,33203,34463,35723,36983,38243,
    39503,40763,42023,43283,44543,45803,47063,48323,49583,50843,52103,53363,54623,55883,57143,58403,59663,60923,62183,63443,64703,65963,
    67223,386004,386005,386006,306624,306625,306626,227244,227245,227246,147864,69743,71003,72263,73523,74783,76043,77303,78563,449,763,2023,
    3283,4543,5803,7063,8323,9583,10843,12103,13363,14623,15883,17143,18403,19663,20923,22183,23443,24703,25963,27223,28483,29743,
    31003,32263,33523,34783,36043,37303,38563,39823,41083,42343,43603,44863,46123,47383,49903,367424,367425,367426,288044,288045,288046,208664,
    208665,208666,129284,129285,129286,49904,49906,49907,51163,52423,53683,54943,56203,57463,58723,59983,61243,380024,380025,380026,300644,300645,
    300646,221264,221265,221266,141884,141885,141886,62504,62506,62507,63763,65023,66283,67543,68803,386324,386325,386326,306944,306945,306946,227564,
    227565,227566,148184,148185,148186,68804,68806,68808,70063,71323,72583,73843,75103,76363,77623,78883,769,783,2043,3303,4563,5823,
    7083,8343,9603,10863,12123,13383,14643,15903,17163,18423,19683,20943,22203,23463,24723,25983,27243,28503,29763,31023,32283,33543,
    34803,36063,37323,38583,39843,41103,42363,43623,44883,46143,47403,48663,51183,52443,53703,54963,56223,57483,58743,60003,61263,380044,
    380045,380046,300664,300665,300666,221284,221285,221286,141904,141905,141906,62524,62526,62527,63783,65043,66303,67563,68823,70083,71343,72603,
    73863,75123,76383,77643,78903,789,883,2143,3403,4663,5923,7183,8443,325964,325965,325966,246584,246585,246586,167204,167205,167206,
    87824,87825,87826,8444,8446,8447,9703,327224,327225,327226,247844,247845,247846,168464,168465,168466,89084,89085,89086,9704,9706,9707,
    10963,12223,13483,14743,16003,17263,18523,19783,21043,22303,23563,24823,26083,27343,28603,29863,31123,32383,33643,34903,36163,37423,
    38683,39943,41203,42463,43723,44983,46243,47503,48763,366284,366285,366286,286904,286905,286906,207524,207525,207526,128144,128145,128146,48764,
    48766,48768,50023,367544,367545,367546,288164,288165,288166,208784,208785,208786,129404,129405,129406,50024,50026,50028,51283,52543,53803,55063,
    57583,375104,375105,375106,295724,295725,295726,216344,216345,216346,136964,136965,136966,57584,57586,57587,57588,58843,60103,61363,62623,63883,
    65143,66403,67663,68923,70183,71443,72703,73963,75223,76483,77743,79003,889,903,2163,3423,4683,5943,7203,8463,9723,327244,
    327245,327246,247864,247865,247866,168484,168485,168486,89104,89106,9724,9726,9727,10983,12243,13503,14763,16023,17283,18543,19803,21063,
    22323,23583,24843,26103,27363,28623,29883,31143,32403,33663,34923,36183,37443,38703,39963,41223,42483,43743,45003,46263,47523,48783,
    50043,367564,367565,367566,288184,288185,288186,208804,208805,208806,129424,129425,129426,50044,51303,52563,53823,55083,56343,58863,60123,61383,
    62643,63903,65163,66423,67683,68943,70203,71463,72723,73983,75243,76503,77763,79023,909,983,2243,3503,4763,6023,7283,8543,
    9803,11063,12323,13583,14843,16103,17363,18623,19883,21143,22403,23663,24923,26183,27443,28703,29963,31223,32483,33743,35003,36263,
    37523,38783,40043,41303,42563,43823,45083,46343,47603,48863,50123,51383,52643,53903,55163,56423,57683,58943,60203,61463,63983,65243,
    66503,67763,69023,70283,71543,389064,389065,389066,309684,309685,309686,230304,230305,230306,150924,150925,150926,71544,71545,71547,71548,72803,
    74063,75323,76583,77843,79103,989,1083,2343,3603,4863,6123,7383,8643,9903,11163,12423,13683,14943,16203,17463,18723,19983,
    21243,22503,23763,25023,26283,27543,28803,30063,31323,32583,33843,35103,36363,37623,38883,40143,41403,42663,43923,45183,46443,47703,
    48963,50223,51483,52743,54003,55263,56523,57783,59043,60303,61563,380344,380345,380346,300964,300965,300966,221584,221585,221586,142204,142205,
    142206,62824,62825,62826,62827,62828,64083,65343,66603,67863,70383,71643,72903,74163,75423,76683,77943,79203,1089,1123,2383,3643,
    4903,6163,7423,8683,9943,11203,12463,13723,14983,16243,17503,18763,20023,21283,22543,23803,25063,26323,27583,28843,30103,31363,
    32623,33883,35143,36403,37663,38923,40183,41443,42703,43963,45223,46483,47743,49003,50263,51523,52783,54043,55303,56563,374084,374085,
    374086,294704,294705,294706,215324,215325,215326,135944,135945,135946,56564,56565,56566,56567,56568,57823,59083,60343,61603,62863,64123,65383,
    66643,67903,69163,70423,72943,74203,75463,76723,77983,79243,1129,33,2553,3813,5073,6333,7593,8853,10113,11373,12633,13893,
    15153,16413,17673,18933,20193,21453,22713,23973,25233,26493,27753,29013,30273,31533,32793,34053,35313,36573,37833,39093,40353,41613,
    42873,44133,45393,46653,47913,49173,50433,51693,52953,54213,55473,56733,57993,59253,60513,61773,63033,64293,65553,66813,68073,69333,
    70593,71853,73113,74373,75633,76893,78153,39,93,1353,2613,3873,6393,7653,8913,10173,11433,12693,13953,15213,16473,17733,
    18993,20253,21513,22773,24033,25293,26553,27813,29073,30333,31593,32853,34113,35373,36633,37893,39153,40413,41673,42933,44193,45453,
    46713,47973,49233,50493,51753,53013,54273,55533,56793,58053,59313,60573,61833,63093,64353,65613,66873,68133,69393,70653,71913,73173,
    74433,75693,76953,78213,99,113,1373,2633,3893,5153,7673,8933,10193,11453,12713,13973,15233,16493,17753,19013,20273,21533,
    22793,24053,25313,26573,27833,29093,30353,31613,32873,34133,35393,36653,37913,39173,40433,41693,42953,44213,45473,46733,47993,49253,
    50513,51773,53033,54293,55553,56813,58073,59333,60593,61853,63113,64373,65633,66893,68153,69413,70673,71933,73193,74453,75713,76973,
    78233,119,333,1593,2853,4113,5373,6633,7893,9153,10413,11673,12933,14193,15453,16713,17973,19233,21753,23013,24273,25533,
    26793,28053,29313,30573,31833,33093,34353,35613,36873,38133,39393,40653,41913,43173,44433,45693,46953,48213,49473,50733,51993,53253,
    54513,55773,57033,58293,59553,60813,62073,63333,64593,65853,67113,68373,69633,70893,72153,73413,74673,75933,77193,78453,339,413,
    1673,2933,4193,5453,6713,7973,9233,10493,11753,13013,14273,15533,16793,18053,19313,20573,21833,23093,24353,26873,28133,29393,
    30653,31913,33173,34433,35693,36953,38213,39473,40733,41993,43253,44513,45773,47033,48293,49553,50813,52073,53333,54593,55853,57113,
    58373,59633,60893,62153,63413,64673,65933,67193,68453,69713,70973,72233,73493,74753,76013,77273,78533,419,653,1913,3173,4433,
    5693,6953,8213,9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,
    33413,34673,35933,37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,
    62393,63653,64913,66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,78773,659,673,1933,3193,4453,5713,6973,8233,
    9493,10753,12013,13273,14533,15793,17053,18313,19573,20833,22093,23353,24613,25873,27133,28393,29653,30913,32173,33433,34693,35953,
    37213,38473,39733,40993,43513,44773,46033,47293,48553,49813,51073,52333,53593,54853,56113,57373,58633,59893,61153,62413,63673,64933,
    66193,67453,68713,69973,71233,72493,73753,75013,76273,77533,78793,679,733,1993,3253,4513,5773,7033,8293,9553,10813,12073,
    13333,14593,15853,17113,18373,19633,20893,22153,23413,24673,25933,27193,28453,29713,30973,32233,33493,34753,36013,37273,38533,39793,
    41053,42313,43573,44833,47353,48613,49873,51133,52393,53653,54913,56173,57433,58693,59953,61213,62473,63733,64993,66253,67513,68773,
    70033,71293,72553,73813,75073,76333,77593,78853,739,753,2013,3273,4533,5793,7053,8313,9573,10833,12093,13353,14613,15873,
    17133,18393,19653,20913,22173,23433,24693,25953,27213,28473,29733,30993,32253,33513,34773,36033,37293,38553,39813,41073,42333,43593,
    44853,46113,48633,49893,51153,52413,53673,54933,56193,57453,58713,59973,61233,62493,63753,65013,66273,67533,68793,70053,71313,72573,
    73833,75093,76353,77613,78873,759,973,2233,3493,4753,6013,7273,8533,9793,11053,12313,13573,14833,16093,17353,18613,19873,
    21133,22393,23653,24913,26173,27433,28693,29953,31213,32473,33733,34993,36253,37513,38773,40033,41293,42553,43813,45073,46333,47593,
    48853,50113,51373,52633,53893,55153,56413,57673,58933,60193,62713,63973,65233,66493,67753,69013,70273,71533,72793,74053,75313,76573,
    77833,79093,979 ]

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

theorem portfolio_checked : MultiPortfolio1952.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x7659a2110,0x541900100) t arithmetic) :
    WallInput.Required (0x7659a2110,0x541900100) :=
  MultiPortfolio1952.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section MultiCramer1952
-- Generated by generate.py from the portfolio core at 1952 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1952
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x7659a2110,0x541900100)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x91b38a480cd18c092d426274865ed03cb8179143f9479d4090d468472daf8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92a32d48fc7492339c488ce391c40b481d5291547a47adc1929a9848f3df922b0748844e91bb764814bd906cc346c60a92920348eb4a922272487bb991b2e1480c28914350479c978ff49d464de492896e48e2b59219dd48732491aa4c480393913abb479402905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x922c594885a091bcc848160f914d3747a67e90dda64736ed92c62a491f7192bd954916dc924e0448a74b8ca3a742fcee92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda48962191cd49482690915db847b6ff92a3d648fd1d923445488d8c8c89e842e32f91c4b4481dfb8c1a5742739e866ffa3cc94191552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd473644906d6c46c6b39292ac48ebf392231b487c628c78be42d205
        else
          if p < 3 then
            0x92476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e292a52848fe6f923597488ede91c606481f4d91567547afbc90e6e447402b92c6d349201a92be3e491785924ead48a7f48ca45042fd9792b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a8929bea48f531
          else
            0x92a3e348fd2a923452488d9991c4c1481e0891553047ae7790e59f473ee6929b4e48f495922bbd48850491bc2c481573914c9b47a5e290dd0a473651906d7946c6c09292b948ec00922328487c6f91b397480cde914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a91d8824831c992c82549216c92bf904918d7924fff48a9468ca5a242fee992b6fb491042
      else
        if p < 6 then
          if p < 5 then
            0x91d73d48308492adca490711923e3948978091cea84827ef92a53548fe7c91c613481f5a91568247afc990e6f147403892c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b5929bf748f53e91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec391d5eb482f3292ac784905bf923ce748962e91cd5648269d915dc547b70c
          else
            0x915e7b47b7c2929c0448f54b922c734885ba91bce2481629914d5147a698804e3a36a78190ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa592c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d692c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be91d7e648312d92ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa92b65f490fa69246ce48a015
        else
          if p < 7 then
            0x924f7048a8b792b66c490fb39246db48a02291d74a4830918c2ced4286348682903cdbd792add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe899235b1488ef891c620481f6791568f47afd680577836b0bf90e6fe47404592c6ed49203492be5849179f924ec748a80e8ca46a42fdb192b5c3490f0a924632489f798c9bd542f51c91d6a1482fe88c2c4442858b8681e73cdb2e92ad2e490675923d9d4896e48c934042ec8791ce0c4827538c23af427cf68679523cd299
          else
            0x915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be49110592482d48a17491d89c4831e392c83f49218692bfaa4918f192501948a9608ca5bc42ff0392b71549105c92478448a0cb8c9d2742f66e91d7f348313a8c2d964286dd8683393cdc8092ae804907c7923eef4898368c949242edd991cf5e4828a58c2501427e48867aa43cd3eb915fcd47b91492c7964920dd92bf01491848
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92bfc449190b92503348a97a92b72f49107692479e48a0e591d80d4831548c2db04286f792ae9a4907e1923f0948985091cf784828bf915fe747b92e92ca4749238e92c99e4922e592c109491a5092517848aabf8ca71b43006292c8f549223c92c0604919a79250cf48aa168ca67242ffb992b7cb49111292483a48a18191d8a94831f092c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e8c2cfa42864192ade449072b923e5348979a91cec2482809
          else
            0x914407479d4e9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa308ca68c42ffd392b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc8ca72843006f92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92c8594921a0
        else
          if p < 11 then
            0x92c6e149202892be4c491793924ebb48a80292b5b7490efe924626489f6d91d695482fdc92a48d48fdd49234fc488e4391c56b481eb29155da47af21929bf848f53f922c674885ae91bcd648161d906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec48c9b2042f46792a3e448fd2b923453488d9a91c4c2481e0991553147ae78929b4f48f496922bbe4885058c816142daa8906d7a46c6c19292ba48ec01922329487c7091b398480cdf
          else
            0x92a49a48fde1923509488e508c8aac42e3f391c578481ebf8c1b1b4274628670be3cca059155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92c78a4920d192bef549183c924f6448a8ab8ca50742fe4e92a53648fe7d9235a5488eec91c614481f5b
      else
        if p < 14 then
          if p < 13 then
            0x92478548a0cc91d7f448313b92ae814907c8923ef048983791cf5f4828a6915fce47b91592c7974920de92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a0238c9c7f42f5c692add849071f923e4748978e8c93ea42ed3192a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f8ca46b42fdb292b5c4490f0b924633489f7a91d6a2482fe992ad2f490676923d9e4896e591ce0d482754915e7c47b7c3
          else
            0x915fdb47b92292c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a03091d75848309f92ade549072c923e5448979b91cec348280a92a55048fe979235bf488f0691c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71892c84049218792bfab4918f292501a48a9618ca5bd42ff0492b71649105d
        else
          if p < 15 then
            0x92c06e4919b59250dd48aa248ca68042ffc792c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c092ca4849238f92c99f4922e692c10a491a5192517948aac092c8f649223d92c0614919a89250d048aa1792b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e8ca5ca42ff1192b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3
          else
            0x92350a488e5191c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc91bce448162b914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa3192b7e649112d92485548a19c91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd8ca72943007092c90349224a
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92478648a0cd91d7f548313c92ae824907c9923ef148983891cf604828a7915fcf47b91692c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a0248c9c8042f5c792add9490720923e4848978f8c93eb42ed3292a54448fe8b9235b3488efa91c622481f6991569147afd890e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b91d6a3482fea92ad30490677923d9f4896e691ce0e482755915e7d47b7c492a49b48fde2
          else
            0x923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b92a55148fe9891c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a1768c9dd242f71992c84149218892bfac4918f392501b48a96292b71749105e
        else
          if p < 19 then
            0x92518748aace8ca72a43007192c90449224b92c06f4919b69250de48aa258ca68142ffc892c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c192ca4949239092c9a04922e792c10b491a5292517a48aac192c8f749223e92c0624919a99250d148aa1892b7cd49111492483c48a18391d8ab4831f292c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6
          else
            0x91d75a4830a18c2cfd4286448682a03cdbe792ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe999235c1488f0891c630481f7791569f47afe680578836b0cf90e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c92ca5649239d92c9ad4922f492c118491a5f
      else
        if p < 22 then
          if p < 21 then
            0x92c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a18491d8ac4831f392c84f49219692bfba49190192502948a9708ca5cc42ff1392b72549106c92479448a0db8c9d3742f67e91d80348314a8c2da64286ed8683493cdc9092ae904907d7923eff4898468c94a242ede991cf6e4828b58c2511427e58867ab43cd3fb915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a032
          else
            0x92c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d92ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a1918c9ded42f73492c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e891d8104831578c2db34286fa8683563cdc9d92ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e8
        else
          if p < 23 then
            0x92c11a491a6192518948aad08ca72c43007392c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d8114831588c2db44286fb92ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c912492259
          else
            0x9251a448aaeb8ca74743008e92ca664923ad92c9bd49230492c128491a6f92519748aade8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea92ca654923ac92c9bc49230392c127491a6e92519648aadd8ca73943008092c91349225a92c07e4919c59250ed48aa348ca69042ffd792b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f6
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x3b71f97f6e5579c3f874199b85ef3f369e29418352857fae362e987a2af48a4ae93af9d37ef62f73a1758c9a698c2ad886807b8c893f4272f5866f518baa1d36aeaa42d9f1426a608ac26635c6f342d15c3cb76e41f23a8044398a4a408bffef86559241e9a53c3f488ab13c3b60267f5c82300b6c8a41ab2447218427bd34d6a778d30392ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c
          else
            0x3bd9027fd55e3084487ef63c794bdf42ff928c9db68c2e258683c842f6548c2d7c3cdc6642edbf8c24e73cd3d1420e9d80609c8ca4f98c9c648c2cd38c93cf8c243e8679e142e4818c1ba93cca938bac1836b0a58b3c873641148c9bbb8681cd8c9326427cdc8679388bb40436b89142db438c126b3cc1558ba2da8b33493637d64284c83cda6b8c927d427c333cd1d68bb35b8608fe8baac63c59b080560c8b3b353bea1f7fe67b30956542da9a8c11c28667658ba2318b32a08588438ac30f
        else
          if p < 27 then
            0x4287793cdd1c42fef642f6618c2d893cdc738c9485427e3b867a978bb56336b9f08ca5068c9c718c2ce086828342ed23427d928c1bb68bac2536b0b24195db7fe7da8ca45d8c9bc842857e8681da42ec7a3cd28c420d58805f578c12788ba2e736a774418c9d8ca3b48c9b1f4284d53cda788c22f986789c420caf3c62528c1a643cc94e8baad33c59bd8056194194898590e5363fcf7a3c2b8c11cf8667728ba23e85f7e1418bf47f6e6279c4052a72ef426281865edd41f2f085ef4c369e36
          else
            0x8ac31d42d2138c093b865ede41f2f13c489485102b35bf1579bb718a4af784a09a8c9df74287ad86840942ffc642f7314287a08ca5d68c9d4186835342edf38c251b3cd4058bb58a36ba1742f7243cdd368ca5208c9c8b86829d42ed3d8c24653cd34f8bb4d48c2e3f8683e28bb5703c645a8060b68ca5138c9c7e42ed308c24588679fb8bb4c78c1bc33ccaad8bac323c5b1c4195e885924436412e3096d18609c136b8ab8c12853cc16f8ba2f43c51de418caa8589063637f043004842f70a
      else
        if p < 30 then
          if p < 29 then
            0x4275188671744205874195f67fe7f54286de3cdc818c9493427e493cd3ec8bb571860b148c8b5542750b3ccaae42057a4195e93beb8c42f51d8c2c458681e842ec888c23b0867953420d663c63093c5a748056d08b3bf93beae37fe73f3096298c8217426bcd3cc17041fc3c3c51df418cab3be24e8ac3d33b72bd7f6f19741a5f8c9d1b8c2d8a86832d8c8b488c1bb78ca45e42f51042857f3cdb228c8a9f8670b18bab7d36b00a8c820a8c127986681c8ac3c64273ac3cc94f8baad4860077
          else
            0x8c2503867aa6420eb93c645c42750c3ccaaf42057b3c5b1e8b3ca342fdb342f51e8c2c468681e98c9342427cf83cd29b8bb4208609c38c1b1c3cca068bab8b3c5a758056d185919d3640877a3ce3426bce3cc17141fc3d3c51e08b33658589087f6f1a79c4bd8ca68d42f73f4287ae3cdd518ca5d78c9d428c2db18c94ad8c251c867abf43006342ffba8c9dde8c2e4d8683f08c9d358683478c94a0427e56867ab28bb57e36ba0b8ca5218c9c8c8c2cfb86829e8c93f78c2466867a098c8b62
        else
          if p < 31 then
            0x3cdd538ca5d98c9d4442edf68c251e867ac18bb58d42f7278c2e4f8683f2860b2336ba0d8ca5238c9c8e42ed408c2468867a0b8bb4d7860a7a42751a8671764205898601e58b3cb13beb9b7fe7f78ca7378c9df98c2e6886840b8ca5d88c9d438c2db286835542edf5427e644300648ca67442f7264287953cdd388ca5cb8c9d364286ec86834842ede83cd3fa420ec68060c58ca5228c9c8d8c2cfc86829f42ed3f427dae3cd3514275194205888057878b3cb08ca5be8c9d294286df3cdc82
          else
            0x8ca6918c9dfc8c2e6b8ca7468c9dfb86840d8ca6838c9dee8c2e5d8684008ca5da8c9d4586835742edf78c251f3cd4098bb58e4287b0

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62502 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62502 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1952

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1952 (table)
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

theorem cramer_checked : cramer.length = 229 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section WallGroup1952
-- Generated by generate.py from 1952 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1952

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1952
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1952 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4798 through 4799.
def bundle0 : Bundle :=
  ⟨(![0,1,2,3,5],true,4), ⟨60504,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,3,4,5]⟩]⟩

def rows0 : List Row :=
  [⟨44,[(877,false),(60504,false),(62061,true)]⟩,
   ⟨45,[(878,false),(60504,false),(62061,true)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4800 through 4830.
def bundle1 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60515,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨1,[(834,false),(60515,false)]⟩,
   ⟨2,[(835,false),(60515,false)]⟩,
   ⟨3,[(836,false),(60515,false)]⟩,
   ⟨4,[(837,false),(60515,false)]⟩,
   ⟨5,[(838,false),(60515,false)]⟩,
   ⟨6,[(839,false),(60515,false)]⟩,
   ⟨7,[(840,false),(60515,false)]⟩,
   ⟨16,[(849,false),(60515,false)]⟩,
   ⟨17,[(850,false),(60515,false)]⟩,
   ⟨18,[(851,false),(60515,false)]⟩,
   ⟨19,[(852,false),(60515,false)]⟩,
   ⟨20,[(853,false),(60515,false)]⟩,
   ⟨21,[(854,false),(60515,false)]⟩,
   ⟨22,[(855,false),(60515,false)]⟩,
   ⟨23,[(856,false),(60515,false)]⟩,
   ⟨32,[(865,false),(60515,false)]⟩,
   ⟨33,[(866,false),(60515,false)]⟩,
   ⟨34,[(867,false),(60515,false)]⟩,
   ⟨35,[(868,false),(60515,false)]⟩,
   ⟨36,[(869,false),(60515,false)]⟩,
   ⟨37,[(870,false),(60515,false)]⟩,
   ⟨38,[(871,false),(60515,false)]⟩,
   ⟨39,[(872,false),(60515,false)]⟩,
   ⟨48,[(881,false),(60515,false)]⟩,
   ⟨49,[(882,false),(60515,false)]⟩,
   ⟨50,[(883,false),(60515,false)]⟩,
   ⟨51,[(884,false),(60515,false)]⟩,
   ⟨52,[(885,false),(60515,false)]⟩,
   ⟨53,[(886,false),(60515,false)]⟩,
   ⟨54,[(887,false),(60515,false)]⟩,
   ⟨55,[(888,false),(60515,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4831 through 4844.
def bundle2 : Bundle :=
  ⟨(![0,1,2,4,9],true,5), ⟨60520,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨8,[(841,false),(60520,false)]⟩,
   ⟨9,[(842,false),(60520,false)]⟩,
   ⟨10,[(843,false),(60520,false)]⟩,
   ⟨11,[(844,false),(60520,false)]⟩,
   ⟨12,[(845,false),(60520,false)]⟩,
   ⟨13,[(846,false),(60520,false)]⟩,
   ⟨14,[(847,false),(60520,false)]⟩,
   ⟨15,[(848,false),(60520,false)]⟩,
   ⟨24,[(857,false),(60520,false)]⟩,
   ⟨26,[(859,false),(60520,false)]⟩,
   ⟨27,[(860,false),(60520,false)]⟩,
   ⟨28,[(861,false),(60520,false)]⟩,
   ⟨29,[(862,false),(60520,false)]⟩,
   ⟨30,[(863,false),(60520,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4845 through 4852.
def bundle3 : Bundle :=
  ⟨(![0,1,3,8,11],false,4), ⟨60611,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨36,[(869,false),(60611,false)]⟩,
   ⟨37,[(870,false),(60611,false)]⟩,
   ⟨38,[(871,false),(60611,false)]⟩,
   ⟨39,[(872,false),(60611,false)]⟩,
   ⟨44,[(877,false),(60611,false)]⟩,
   ⟨45,[(878,false),(60611,false)]⟩,
   ⟨46,[(879,false),(60611,false)]⟩,
   ⟨47,[(880,false),(60611,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4853 through 4882.
def bundle4 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60723,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨1,[(834,false),(60723,false)]⟩,
   ⟨4,[(837,false),(60723,false)]⟩,
   ⟨5,[(838,false),(60723,false)]⟩,
   ⟨8,[(841,false),(60723,false)]⟩,
   ⟨9,[(842,false),(60723,false)]⟩,
   ⟨12,[(845,false),(60723,false)]⟩,
   ⟨13,[(846,false),(60723,false)]⟩,
   ⟨16,[(849,false),(60723,false)]⟩,
   ⟨17,[(850,false),(60723,false)]⟩,
   ⟨20,[(853,false),(60723,false)]⟩,
   ⟨21,[(854,false),(60723,false)]⟩,
   ⟨24,[(857,false),(60723,false)]⟩,
   ⟨25,[(858,false),(60723,false)]⟩,
   ⟨28,[(861,false),(60723,false)]⟩,
   ⟨32,[(865,false),(60723,false)]⟩,
   ⟨33,[(866,false),(60723,false)]⟩,
   ⟨36,[(869,false),(60723,false)]⟩,
   ⟨37,[(870,false),(60723,false)]⟩,
   ⟨40,[(873,false),(60723,false)]⟩,
   ⟨41,[(874,false),(60723,false)]⟩,
   ⟨44,[(877,false),(60723,false)]⟩,
   ⟨45,[(878,false),(60723,false)]⟩,
   ⟨48,[(881,false),(60723,false)]⟩,
   ⟨49,[(882,false),(60723,false)]⟩,
   ⟨52,[(885,false),(60723,false)]⟩,
   ⟨53,[(886,false),(60723,false)]⟩,
   ⟨56,[(889,false),(60723,false)]⟩,
   ⟨57,[(890,false),(60723,false)]⟩,
   ⟨60,[(893,false),(60723,false)]⟩,
   ⟨61,[(894,false),(60723,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4883 through 4883.
def bundle5 : Bundle :=
  ⟨(![0,2,3,5,10],true,1), ⟨60744,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨60,[(893,false),(60744,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4884 through 4887.
def bundle6 : Bundle :=
  ⟨(![0,2,4,7,9],true,5), ⟨60788,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨9,[(842,false),(60788,false)]⟩,
   ⟨14,[(847,false),(60788,false)]⟩,
   ⟨25,[(858,false),(60788,false)]⟩,
   ⟨27,[(860,false),(60788,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4888 through 4889.
def bundle7 : Bundle :=
  ⟨(![0,2,5,7,10],true,3), ⟨60816,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨39,[(872,false),(60816,false)]⟩,
   ⟨48,[(881,false),(60816,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4890 through 4890.
def bundle8 : Bundle :=
  ⟨(![0,2,8,10,11],true,1), ⟨60868,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62086,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62193,![0,1,3,4,5,2]⟩,⟨62205,![0,1,3,4,5,2]⟩,⟨62216,![0,1,3,4,5,2]⟩],
   ![⟨62225,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨60,[(893,false),(60868,false),(62086,false),(62225,true)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4891 through 4913.
def bundle9 : Bundle :=
  ⟨(![0,5,7,8,10],true,3), ⟨61082,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨1,[(834,false),(61082,false)]⟩,
   ⟨5,[(838,false),(61082,false)]⟩,
   ⟨6,[(839,false),(61082,false)]⟩,
   ⟨7,[(840,false),(61082,false)]⟩,
   ⟨17,[(850,false),(61082,false)]⟩,
   ⟨20,[(853,false),(61082,false)]⟩,
   ⟨21,[(854,false),(61082,false)]⟩,
   ⟨23,[(856,false),(61082,false)]⟩,
   ⟨32,[(865,false),(61082,false)]⟩,
   ⟨33,[(866,false),(61082,false)]⟩,
   ⟨34,[(867,false),(61082,false)]⟩,
   ⟨35,[(868,false),(61082,false)]⟩,
   ⟨36,[(869,false),(61082,false)]⟩,
   ⟨37,[(870,false),(61082,false)]⟩,
   ⟨38,[(871,false),(61082,false)]⟩,
   ⟨39,[(872,false),(61082,false)]⟩,
   ⟨48,[(881,false),(61082,false)]⟩,
   ⟨49,[(882,false),(61082,false)]⟩,
   ⟨50,[(883,false),(61082,false)]⟩,
   ⟨51,[(884,false),(61082,false)]⟩,
   ⟨52,[(885,false),(61082,false)]⟩,
   ⟨53,[(886,false),(61082,false)]⟩,
   ⟨54,[(887,false),(61082,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4914 through 4914.
def bundle10 : Bundle :=
  ⟨(![1,2,3,5,10],false,0), ⟨61151,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62282,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩]⟩

def rows10 : List Row :=
  [⟨56,[(889,false),(61151,false),(61149,true)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4915 through 4915.
def bundle11 : Bundle :=
  ⟨(![1,2,3,5,11],false,0), ⟨61153,![0,1,2,3,4,5]⟩,
   ![⟨62061,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨56,[(889,false),(61153,false),(62061,false),(61150,true)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4916 through 4916.
def bundle12 : Bundle :=
  ⟨(![1,2,3,8,10],true,0), ⟨61166,![0,1,2,3,4,5]⟩,
   ![⟨62066,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,2,3,4,5]⟩]⟩

def rows12 : List Row :=
  [⟨60,[(893,false),(61166,false),(62066,false),(61164,true)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4917 through 4920.
def bundle13 : Bundle :=
  ⟨(![1,2,4,6,9],false,5), ⟨61187,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨11,[(844,false),(61187,false)]⟩,
   ⟨25,[(858,false),(61187,false)]⟩,
   ⟨26,[(859,false),(61187,false)]⟩,
   ⟨27,[(860,false),(61187,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4921 through 4921.
def bundle14 : Bundle :=
  ⟨(![1,2,5,9,10],true,0), ⟨61214,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61212,![0,1,2,3,4,5]⟩]⟩

def rows14 : List Row :=
  [⟨56,[(889,false),(61214,false),(61212,true)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4922 through 4922.
def bundle15 : Bundle :=
  ⟨(![1,2,8,9,10],false,0), ⟨61233,![0,1,2,3,4,5]⟩,
   ![⟨62084,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61231,![0,1,2,3,4,5]⟩]⟩

def rows15 : List Row :=
  [⟨56,[(889,false),(61233,false),(62084,false),(61231,true)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4923 through 4923.
def bundle16 : Bundle :=
  ⟨(![1,3,5,8,10],false,0), ⟨61309,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61307,![0,1,2,3,4,5]⟩]⟩

def rows16 : List Row :=
  [⟨60,[(893,false),(61309,false),(61307,true)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4924 through 4924.
def bundle17 : Bundle :=
  ⟨(![1,3,7,8,10],false,0), ⟨61345,![0,1,2,3,4,5]⟩,
   ![⟨62115,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61343,![0,1,2,3,4,5]⟩]⟩

def rows17 : List Row :=
  [⟨60,[(893,false),(61345,false),(62115,false),(61343,true)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4925 through 4925.
def bundle18 : Bundle :=
  ⟨(![1,3,8,10,11],false,0), ⟨61363,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨61163,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61308,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨61164,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62338,![0,1,3,4,5,2]⟩,⟨61307,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨61344,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨60,[(893,false),(61363,false),(61163,true),(61308,true),(61344,true),(61357,true)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4926 through 4931.
def bundle19 : Bundle :=
  ⟨(![2,3,6,10,11],false,1), ⟨61595,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨12,[(845,false),(61595,false)]⟩,
   ⟨24,[(857,false),(61595,false)]⟩,
   ⟨28,[(861,false),(61595,false)]⟩,
   ⟨44,[(877,false),(61595,false)]⟩,
   ⟨45,[(878,false),(61595,false)]⟩,
   ⟨57,[(890,false),(61595,false)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4932 through 4940.
def bundle20 : Bundle :=
  ⟨(![2,4,6,7,9],true,5), ⟨61650,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨13,[(846,false),(61650,false)]⟩,
   ⟨14,[(847,false),(61650,false)]⟩,
   ⟨15,[(848,false),(61650,false)]⟩,
   ⟨24,[(857,false),(61650,false)]⟩,
   ⟨25,[(858,false),(61650,false)]⟩,
   ⟨26,[(859,false),(61650,false)]⟩,
   ⟨27,[(860,false),(61650,false)]⟩,
   ⟨28,[(861,false),(61650,false)]⟩,
   ⟨30,[(863,false),(61650,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4941 through 4941.
def bundle21 : Bundle :=
  ⟨(![3,5,7,8,10],false,0), ⟨61875,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62466,![0,2,3,4,5,1]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61873,![0,1,2,3,4,5]⟩]⟩

def rows21 : List Row :=
  [⟨60,[(893,false),(61875,false),(61873,true)]⟩]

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1952

-- cert31 section WallGroups1952
-- Generated by generate.py from 1952 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1952

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1952
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1952 (key table)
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
  rw [MinorLinks.extend,MinorDictionary1952.free] at h
  exact active s h

theorem rows_length : rows.length = 144 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1952

-- cert31 section MinorProducts1952
-- Generated by generate.py from 1952 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,396 product atoms used by the optional
point-1952 core. A second packed table selects 1,403 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1952
open Maths.Counterexample
open MinorDictionary1952 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 96548 then
    if x < 91869 then
      if x < 72298 then
        if x < 65058 then
          0xf269ed060fe210000ed010fdcaf26bed020fdc90000ec810fdc6f289ec820fdc5000000000fd6bf287f2860fd68000000000fcbef269f2c00fcbd000000000fc56f276f2a30fc55f26beca60f85b0000eca50f858f289ec610f8570000ec620f8540000eca60f84af269eca50f8490000ec8e0f79bf26dec8d0f7980000ec5b0f797f28aec5c0f794f289ec570f64f0000ec580f64c0000ec630f48bf26aec640f4880000ec550f46bf26dec550f46a0000ec560f469f26dec560f468f26bec570f467f26bec580f4650000ec580f464
        else
          0xedc311a690000ee9c1191ef26bee9b1191d0000edb81191af289edb711919f26aee88116820000ee8711681f288eda61167e0000eda51167d0000ed101167af2d1ed0f116790000ed9a114c3f287ed99114c0f287ed8c112ce0000ed8b112cd0000ed7e110fbf287ed7d110f80000ed6e10ea3f287ed6d10ea00000ed6010cdff287ed5f10cdcf287ed48108860000ed47108850000ed34104fff287ed33104fcf2d0f283102bf00000000102bc0000000010262f26bf302102610000ec641006af2d1ec63100690000ed050fe22
      else
        if x < 76587 then
          0xf26aefcc12b280000ef0e12b27f288ef0d12b240000ef8712742f26bef88127410000eef81273ef289eef71273df34aeccb1273a0000eccc127390000ef6912726f26cef6a127250000ef81126aaf269ef82126a90000ef7b12637f26aef7c126340000eeec12633f288eeeb12630f288eede122fe0000eedd122fdf26bef2111f83f34aec8711f7e0000ec8811f7df26cef1311f73f269ef1b11f1ff269ef1c11f1d0000ef1c11f1cf269ef0011d1f0000eeff11d1cf26aeede11c020000eedd11c01f269eedd11bfdf287edc411a6a
        else
          0x1a9f26b16683002900001668001eff2691667f006f00001667c0197f26b1666b0017000016668018bf26b16663000b0000166600185f26b1665f0005f26b1665e000500001665c019600001663b0016f26a166380195f2691662b0015000016628018ff26916627000ff26916626000f0000166240189f2691662300090000166200183f2691661f000300001661c0000f23516576f26cf23616575f287f04f1458e0000f0501458d0000f0d613f6ef26cf0d513f6df269f01f132d90000ef2212e5ff288ef2112e5c0000efcb12b2b
    else
      if x < 94187 then
        if x < 92220 then
          0x1cef26d16827004ef26d1682601ce000016825004e000016824002af26d1680201aa00001680102050000167cb0085f26c167c801e10000167bf0061f26c167bc00ddf26b16732025d0000167310123f2691672e02a300001672d0245f26b1671f00c500001671c00ee00001671a026ef26a167190105f26916716028500001671500dc000016702025cf26a1670100f3f269166fe02730000166fd00d00000166f60250f26a166f5024ff269166e700cf0000166e400c9f269166e202490000166e100c3f269166de02430000166dd
        else
          0x70f27416fe801eff27216fd3006f000016fd001e3f27216fc70063000016fc40011f26b16f280005000016f1e0185f26b16f1d0011000016b2a0191f26916b29022ef26d1688700aef26d16886022e00001688500ae0000168840222f26d1687b00a20000168780216f26d1686f009600001686c020af26d16863008af26d16862020a000016861008a00001686001fef26d16857007ef26d1685601fe000016855007e00001685401f2f26d1684b007200001684801e6f26d1683f0066f26d1683e01e600001683d006600001683c
      else
        if x < 94931 then
          0x12f0000172d00129f273172ce02a90000172cd01390000172ca02b9f271172c90123f273172c602a30000172c5012d0000172c202adf271172c102a10000172bf0121f271172bc00d000001728a0250f27517289024400001727f00c400001727e0244f2751727d00c4f2751727c024ff2731727300cf00001727001300000170ea02b0f274170e901240000170de02a4f274170dd02aff272170d3012f0000170d002a3f272170c701230000170c402adf270170c3012d0000170c002a1f270170bf01210000170bc01f0000016feb
        else
          0x249f2781792300c90000179200243f2781791f00c300001791c02810000176770101f2791767400d60000175ea0256f26a175e901c10000175b70041f279175b4003b0000175b201bbf279175b101b90000175530039f277175500216f2761737f009600001737c0090f2761737a0210000017379008af27617376020a00001737501ecf27617363005af2761735601da000017355004ef2761734e01ce00001734d0042f2761734601c20000173450030f2761733a01b0000017339001ef2761732e019e00001732d02aff273172d3
  else
    if x < 104379 then
      if x < 102639 then
        if x < 98016 then
          0xe9f27617e1e0269000017e1d00e8f26d17e1a0268000017e1900ddf27617e0a025d000017e0900dcf26d17e06025c000017e0501b6000017b8f0036f27d17b8c00a9f27b17b560229000017b55027bf27a1797300fb0000179700275f27a1796f00f500001796c00ddf27a17952025d0000179510123f2781794e02a300001794d0251f27a1794700d100001794400fff27817936027f0000179350273f2781792f00f3f2781792e027300001792d00f300001792c0255f2781792b00d5000017928024ff2781792700cf000017924
        else
          0x1480000190ec02aff285190eb012f0000190e80273f285190a700f3f285190a602730000190a500f30000190a402dff28418f13015f000018f1002d3f28418f070153000018f0402ddf28118f03015d000018f0002d1f28118eff0151000018efc02a4f27418ebf0124000018ebc021ff28418e13009ff28418e12021f000018e11009f000018e100211f28118dff0091000018dfc0035000018d7e01b5f27918d7d00f5000018cd20275f28618cd10124000018cce02a4f28518ccd0101f27e17ee602b0f27d17ee30130000017ee0
      else
        if x < 103415 then
          0x1e0000193f4001d000019376019df28919375000500001935e0185f2891935d0008f2871932201880000193210002f2871931e018200001931d02dff28619313015f00001931002d3f2861930701530000193040151f283192fe02d10000192fd02aff286192f3012f0000192f002a3f286192e701230000192e402a1f283192df01210000192dc01010000192aa0281f27a192a9026900001928f00e9f27a1928c024ff2861928b00cf00001928802d3f285191070153f2851910602d3000019105015300001910402c8f275190ef
        else
          0x20f28b197b8018300001979f0003f2691979c01fef28a1948b007e000019488025d00001948700ddf2891948401daf28a1944f005a00001944c0268f2881944b00e8000019448028af28719447010a00001944401d4f28a1944300540000194400262f2881943f00e200001943c01cef28a1943b004e000019438025cf2881943700dc00001943401b0f28a1940b00300000194080260f2871940700e000001940401aaf28a19403002a000019400025af287193ff00da0000193fc01a4f28a193fb00240000193f8019ef28a193f7
    else
      if x < 109482 then
        if x < 106722 then
          0x24800001a0e100c2f28e1a0de024200001a0dd0024000019fba01a4f28a19fb9001e000019fb6019ef28a19fb500e80000198f20268f28f198f1010a0000198ee028af28b198ed00e20000198ea0262f28f198e900dc0000198e6025cf28f198e500ca0000198ca024af28f198c900f90000198c60279f269198c502600000198bb00e00000198ba0260f28b198b900e0f28b198b8025a0000198b700da0000198b6025af28b198b500daf28b198b401a20000197eb0022f28f197e8019c0000197e7001cf28f197e401a00000197bb
        else
          0x2baf2961aba9005a00001ab6601daf29b1ab65011900001ab620299f2891ab6100e800001ab5e0268f2991ab5d010a00001ab5a028af2961ab59004e00001ab4601cef29b1ab45010d00001ab42028df2891ab4100dc00001ab3e025cf2991ab3d002a00001aaea01aaf29b1aae900e900001aae60269f2891aae500da00001aae2025af2961aae101f000001aa6f0070f2991aa6c021200001aa6b0092f2961aa6801e200001aa430062f2961aa400006f2981a6de018600001a6dd025af28e1a0e700da00001a0e400c8f28e1a0e2
      else
        if x < 117859 then
          0x15200001cc6002a4f2a81cc53012400001cc5002d3f2721cc4f015300001cc4c0299f2901cc0b011900001cc080268f2a81cc0700e800001cc04028af2a31cc03010a00001cc000269f2901cb9f00e900001cb9c025af2a31cb9b00da00001cb98007cf2a81cb3e01fc00001cb3d00ddf28a1ae12025d00001ae1100c300001ae0e0243f2981ae0d00ae00001abf2022ef29b1abf1013c00001abee02bcf2991abed009600001abc20216f29b1abc1012400001abbe02a4f2991abbd008a00001abae020af29b1abad013a00001abaa
        else
          0x13a00001d8500122f2a71d84202a200001d841007e00001d71e01fef29b1d71d013af2a41cec202ba00001cec1012ff2731ceae02af00001cead0122f2a41ceaa02a200001cea902a3f2731ce9f0123f2731ce9e02a300001ce9d012300001ce9c025cf2a91ce7f00dc00001ce7c00daf2a41ce42025a00001ce4100d9f2a21ce3e025900001ce3d00c3f2731ce1e024300001ce1d007ef2981cd8e01fe00001cd8d001ef2981ccce019e00001cccd02b0f2a81cc6b013000001cc6802dff2721cc67015f00001cc6402d2f2a31cc63

private def productPage1 (x : Nat) : Nat :=
  if x < 185842 then
    if x < 148701 then
      if x < 134527 then
        if x < 126535 then
          0xddf2b61ee440110f2b11ee1a029000001ee19028af2b11ee17010af2b11ee16028a00001ee15010a00001ee140279f2781ee0300f900001ee0000daf2b11edf6025a00001edf50024f2ac1ecca01a400001ecc9010a00001ea76028af2b01ea7501ca00001e977004af2b01e97401daf2ae1dbd3005a00001dbd0028af2aa1dbcf010a00001dbcc01d4f2ae1dbcb005400001dbc801cef2ae1dbc7004e00001dbc40036f2ae1dbae01b600001dbad003500001db2e01b5f2ad1db2d01d0f2aa1dadb005000001dad802baf2a71d853
        else
          0xae000020d7c01daf2c320ceb005a000020ce80299f2ad20ce70119000020ce4028af2be20ce3010a000020ce001d9f2ad20baf0059000020bac01caf2be20bab004a000020ba800f5000020ad20275f2c220ad10124000020ace02a4f2c120acd00dc00002001a025cf2bc2001900f30000200160273f2ba2001500dc00001ffca025cf2951ffc900c300001ffc60243f2ba1ffc5010a00001f316028af2b31f31500f800001f3120278f2b31f31101d4f2ae1f20b005400001f208026300001ee4b00e3f2b61ee48025d00001ee47
      else
        if x < 147454 then
          0x22ef2c123ffd00aef2c123ffc02ea000023e93016af2cc23e90015f000023e7e02dff28423e7d0152000023e7a02d2f2cc23e7902bcf2a823e4f013c000023e4c022a000023d5300aaf2cc23d5000f5ed18229d00153f282229ce02d30000229cd0279f2822293300f90000229300273f2822292f00f300002292c0256000021bab00d6f29f21ba801b0000021a6b0030f2b821a6801ae000021a67002ef29f21a640195f2c521a630015000021a600186000021a230006f2b821a200184000021a1f0004f29f21a1c022ef2c320d7f
        else
          0x15f00002437e02dff2862437d015200002437a02d2f2ce24379015300002436e02d3f2862436d02ba000024363013af2ce24360012300002433e02a3f2862433d025d0000242cf00dd0000242ce025df2b6242cd00ddf2b6242cc016a00002411202eaf2cd24111016900002410e02e9f2ca2410d01530000240ee02d3f285240ed02bcf2a9240cf013c0000240cc010a000024092028af2cd24091010900002408e0289f2ca2408d027300002406f00f3f2852406c00dcf2a92404e025c00002404d022e000023fff00ae000023ffe
    else
      if x < 164755 then
        if x < 149262 then
          0x2df00002470d012ff2d0246e602af0000246e50129f2d0246e202a90000246e10123f2d0246de02a30000246dd00eef2d1246da026e0000246d90105f2d0246d602850000246d500e8f2d1246d202680000246d100fff2d0246ce027f0000246cd00c4f2d1246ae02440000246ad00c9f2d0246a202490000246a100c3f2d02469e024300002469d02f0f2cf2461b017000002461802f5ed17246170175ed17246160175ed182461402d1ed17245ff0151ed18245fc00ae0000244fe022ef2c3244fd00960000244de0216f2c3244dd
        else
          0x990000283900213f2f42838f009300002838c01c5f2f42835b004500002835801bff2f428357003f000028354000400002831e0184f2d12831d01e6f2de27323006600002732001e200002731f0062f2722731c0124000026fde02a4f2ee26fdd00c1000026f5e0241f2e526f5d00470000247aa01c7f2d4247a90076f2d3247a601f60000247a5003b00002479a01bbf2d424799006af2d32479601ea000024795001700002476a0197f2d424769000b000024762018bf2d4247610148f2d12471202c8000024711015ff2d02470e
      else
        if x < 172687 then
          0x36f3042a28c0002f27c2a01e018200002a01d00fb000029872027bf2fe2987100f500002986e0275f2fe2986d027f00002981700fff2fc2981400f300002980e0273f2fc2980d00caf2d9297e2024a0000297e10256f2d7292fb00d60000292f802480000292f700c8f2f8292f4027bf2fa28c7300fb000028c700285f2f828c3b0105000028c38024ff2f828c2700cf000028c240198000028b2b0018f2f328b280228f2f62847b00a80000284780222f2f62847700a2000028474021cf2f628473009c0000284700219f2f428393
        else
          0x2aff3152d5f1012d00002d5e202adf30e2d5e100ddf2fa2d57a025d00002d57900c300002d5760243f3152d575027f00002d3b300fff3142d3b0028df3152cffb010d00002cff802bcf3142cff7013c00002cff40030f3002b8ea01b000002b8e9002ef2e52b8e601ae00002b8e5001500002b8e20195f30b2b8e10006f3002b8a2018600002b8a10004f2e52b89e018400002b89d01cef3092ad03004e00002ad000273f3062acff00f300002acfc0219f3062ac93009900002ac9001c200002a29b0042f3042a29801b600002a28f
  else
    if x < 223824 then
      if x < 196163 then
        if x < 189955 then
          0x2400002e600019ef31b2e5ff001e00002e5fc002300002e58201a3f31a2e581001d00002e57e019df31a2e57d005a00002e45201daf3192e45100e800002e44e0268f3172e44d003000002e40a01b0f3192e40901aa00002e407002a00002e40601aaf3192e405002af3192e4040191f3182e36f001100002e36c02d3f3162e307015300002e30402ddf3122e303015d00002e300028d00002e29b010df2fe2e2980273f3162e29700f300002e294012400002e00202a4f2f12e0010122f2862dffe02a200002dffd012f00002d5f2
        else
          0x2400002fe4000da00002f766025af28e2f7650269f31f2efb700e9f31f2efb6026900002efb500e900002efb400e800002ef760268f31e2ef750260f28b2ef3b00e000002ef38025af28b2ef3700daf28b2ef36025a00002ef3500da00002ef3400d500002ef320255f2d22ef3101a9f31f2eeb7002900002eeb401ae00002ee7b002ef31e2ee7801a800002ee770028f31e2ee7401fef31b2e693007e00002e690025d00002e68f00ddf31a2e68c01b0f31b2e60b003000002e60801aaf31b2e607002a00002e60401a4f31b2e603
      else
        if x < 217101 then
          0xe800003500a0268f331350090208000034f530088f33134f500205f32f34f0b01faf2a334eff007a000034efc0029000034e6201a9f31f34e6100cf0000339ee024ff2e5339ed00c30000339e20243f2e5339e100c2f29f339de02420000339dd002af3233386201aa000033861000f00003385e018ff3303385d00850000320da0205f324320d902080000319130088f3293191001f00000318f30070f329318f00042f3283159a01c2000031599024900002ff6300c9f2d72ff6001b0f31b2fe4b003000002fe4801a4f31b2fe43
        else
          0x8a0000364b2020af32c364b102baf2a735c4f013a000035c4c02c8000035313014800003531202c8f332353110148f3323531001450000352ca02c5f330352c900dc000035282025cf33235281010af2a43527e028a00003527d00e500003524a0265f33035249008a0000351a2020af328351a102c80000350930148f33135090013000003506e02b0f3313506d015f00003506a02dff2eb3506902baf2a33503f013a00003503c012300003502202a3f2eb350210122f2a33501e02a200003501d011900003500e0299f31f3500d
    else
      if x < 241548 then
        if x < 230249 then
          0xc8f2b138366024800003836500c30000383620243f2f83836100c2f2b13835e024200003835d01b000003825b0030f3333825801aa000038257002af3333825402990000380970119f33a380940105f2f737ff20285000037ff101d0000037efb0050f2b037ef801ca000037ef7004af2b037ef40045f2f737ef201c5000037ef101d3f33737153005300003715001cdf3373714f004d00003714c01daf33536b57005a000036b540048f33536b4201c8000036b410041000036abe01c1f33436abd01b8000036a530038f2aa36a50
        else
          0x27800003889300f8f2b338890027200003888f00f2f2b33888c0119f33b38416029900003841500eff33b383da026f0000383d90269f33b383d700e9f33b383d602690000383d500e90000383d4028af2b138397010af2b138396028a000038395010a00003839400ff00003838e027ff2f83838d0260f2b13837b00e0f2b13837a026000003837900e0000038378025af2b13837700daf2b138376025a00003837500da00003837400d50000383720255f2f83837100cf00003836e024ff2f83836d00c900003836a0249f2f838369
      else
        if x < 257362 then
          0x2aff3153ed51012300003ed4202a3f3153ed410122f2ce3ed3e02a200003ed3d026900003ece300e9f33b3ece0020a00003ec43008af3453ec4002df00003eb03015ff3143eb00010af2cd3ea8e028a00003ea8d023a00003ea1300baf3443ea100101eeb33d6ea02df00003d6e7015ff30d3d6e4010500003d6420285f30d3d64100ff00003d63e027ff30d3d63d00b500003bd9a0235f3413bd99023a00003b59300baf3463b590028df3453b2fb010d00003b2f802bcf3443b2f7013c00003b2f401b600003af8f0036f3443af8c
        else
          0x240f34b3f39b00c000003f398029ff34a3f397011f00003f39401d4f34b3f3130054f34b3f31201d400003f311004ef34b3f30e01ce00003f30d0030f34b3f2fa01b000003f2f9002af34b3f2f601aa00003f2f5000cf34b3f2e2018c00003f2e10029f34a3f2b601a900003f2b50005f34a3f29e018500003f29d00a200003eef20222f3463eef1016af2ce3ed8e02ea00003ed8d016500003ed8a02e5f3153ed89015df3493ed8602dd00003ed8502baf2ce3ed5f013af2ce3ed5e02ba00003ed5d013a00003ed5c012f00003ed52

private def productPage2 (x : Nat) : Nat :=
  if x < 349278 then
    if x < 281187 then
      if x < 264282 then
        0x1b000004085900150000408560195f3564085502b0f357407ef01300000407ec02ddf270407eb015d0000407e802a4f357407e301240000407e002d1f270407df01510000407dc02a90000407cf0129f355407cc0061f270406be01e10000406bd018bf34e40627000b00004062400ddf34b40142025d00004014100d9f26d4013c0234eede4001300b4eedd400100059f34a3ff5601d900003ff550029f34a3ff3601a900003ff350240f3543ff1b00c000003ff18000cf3543fe66018c00003fe650255f3503fd6b00d500003fd68
      else
        if x < 273045 then
          0x275000042a6f00f5f36442a6c0279000042a1300f9f36242a1000c5000041f3e0245f36041f3d011f00004199a029ff35c41999014e00004199602cef35b41995017500004199202f5f359419910123eeec413de02a3eeeb413dd00cb000041362024bf353413610085f27240ab6012f0000409d602aff356409d501450000409d202c5f271409d102a90000409cf0129f356409cc01230000409ca02a3f356409c901390000409c602b9f271409c502a10000409bf0121f271409bc00d500004097a0255f356409790030f3544085a
        else
          0x66ef1c44a6001e4eef144a5f0064eef244a5c00a2ef30444f202dd0000444ef015df284444ec009d0000443c6021df284443c50085f284443b400790000443ae01f9f284443ad0061f2844439c015d00004430202ddf2834430102d10000442ff0151f283442fc0129f369442ee02a90000442ed02e5f3684411b016500004411800d6f35844072025600004407100caf35844066024a000044065015d000043f0202ddf28143f010151000043efe02d1f28143efd011f000042a9a029ff36442a990165000042a9602e5f36242a95
    else
      if x < 305406 then
        0x1f900004a8fd0240f38848a1b00c0000048a1802cef38648a17014e000048a1402f0f38348a130170000048a100061f2944883e01e100004883d024bf3824778b00cb00004778802a90000477870129f3504778400dc000047766025cf3814776500da000047736025af37c47735025d000045da700ddf37a45da4024af37945d4b00ca000045d480279f34c45d4700f9000045d440022f37945c6a01a2000045c6902e5ef2f44b9b0165ef2f44b9a0165ef3044b9802dfef2f44b97015fef3044b940124eef144b5e01e6ef1b44a63
      else
        if x < 325251 then
          0xf900004f68000c9f35e4f662024900004f6610243f35e4f65f00c300004f65c01cdf3a24f287004d00004f2840140ef9f4c7da02c0efa04c7d90129eeec4c7c202a9eeeb4c7c1025df3824c74700dd00004c74400c0efae4c39a02f5f38e4c397017500004c3940061f2a84c21e01e100004c21d0085f2a34b73402c2f38f4ad07014200004ad040140f38a4acca02c000004acc90129f3564aca602a900004aca5025900004ac3f00d9f2a24ac3c02cef38e4aa9b014e00004aa9802f0f3894aa97017000004aa940079f2a14a8fe
        else
          0x2b900005545d0129f3695544602a900005544500e3f3a3553d602630000553d500ddf3a3553d2025d0000553d100d9f2cb553ce02590000553cd01420000551d602c2f38f551d502f0f3af54f9b0170000054f9800a9f2c954e4e0229000054e4d0240f3ae5279b00c000005279802f0f3a95279701700000527940091f2bb525fe02110000525fd028df3a851407010d0000514040263f3a8513c300e30000513c002c2f381513bf01420000513bc025d00004f6c700ddf3a34f6c4028af39e4f697010a00004f6940279f35e4f683
  else
    if x < 428795 then
      if x < 356003 then
        0x6000056ea00182000056e9f0002f34c56e9c0197f3bd56d6b0017000056d68018bf3bd56d63000b000056d600005f3bd56d5e0185000056d5d02f0f0365631b0170f035563180153ef30562fe02d3ef2f562fd02bcefae562e7013cefae562e602bcefad562e5013cefad562e40165f0355609a02f5f3b25609701750000560940151f2cf5606e02d100005606d00c0f03555918017500005591602f5f3af5591501e100005579f0061f2cc5579c017000005571a02f0f3b25571902f0f3b15549b01700000554980139f2cb5545e
      else
        if x < 390139 then
          0x10700005f3f8027bf3e75f3f300fb00005f3f00275f3e75f3ef00f500005f3ec00e9f3e75f3e2026900005f3e1012ff3e55f3de02af00005f3dd0251f3e75f3c700d100005f3c400c5f3e75f3be024500005f3bd00f3f3e55f3ae027300005f3ad0255f3e55f3ab00d500005f3a8024ff3e55f3a700cf00005f3a40249f3e55f3a300c900005f3a00243f3e55f39f00c300005f39c01ec00005f30b006cf3d95f308018bf3e75f307000b00005f304009900005d8120219f3da5d811024900005772300c9f3c0577200186f3b356ea3
        else
          0x2ef40968af80009000068aaa0189f3bb68aa90008f37568aa60188000068aa50003000068aa20183f3bb68aa10002f37568a9e0182000068a9d01a3f3fe66603002300006660002df000065797015ff3fa6579402f5f31265793017500006579002a1000064a5f0121f30e64a5c0107000064a320287f3e764a3100fb000064a26027bf3e764a2500d6f3d4647f202560000647f100caf3d4647e6024a0000647e50219f3f362893009900006289000fb00005fff2027bf3eb5fff10036f3dc5fe6e01b600005fe6d0287f3e75f3fb
    else
      if x < 457415 then
        0xe0f38a6fac402cef4146f91b014e00006f9180145f32f6f8ca02c500006f8c90085f32f6f78a020500006f78901e6f1b16dfdd0079f3246d0d601f900006d0d501a3f3fe6d04f002300006d04c00c000006ca9a0240f4116ca99014e00006ca9602cef40f6ca9501ed00006c8cb006df3226c8c80243000069bdf0243f3c069bdd00c3f3c069bdc01a4f3ff69ac30024000069ac00119f40a68c920299000068c910148000068c8e02c8f40968c8d00daf37568bb6025a000068bb501a9f40a68b370029000068b3401ae000068afb
      else
        if x < 491928 then
          0x9df33e7800a021d000078009011f00007709a029ff423770990290000076ffb0110f3a576ff8028a000076ff7010af3a576ff40268000076fd700e8f40c76fd40105f3e97641a02850000764190279f3e97641300f900007641000d5f3e5756f202550000756f101d3f41a727530053000072750023af4187221300ba000072210029900007220f0119f4177220c0066f41671fde01e6000071fdd00baf1e171410017500007140e02f5f3317140d01e100007129f0061f3317129c00eef4156fb1a026e00006fb19026000006fac7
        else
          0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff0170f0357b11a02f0f0367b119014ef1e17b0fa02cef1e27b0f90175eeb37ac1a02f5eeb47ac1902c500007a96b0145f3497a968026f00007a8eb00eff4227a8e80110f3b07a696029000007a695023500007a35b00b5f3477a358022900007899700a9f34178994005300007892e01d3f41a7892d0240f4267819b00c0000078198

private def productPage (x : Nat) : Nat :=
  if x < 120915 then
    productPage0 x
  else
    if x < 261480 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1d5f999740eae4cafa8756c657c03ab03269e1d569934a0ea9cc66487548633203a9e30efe1d4d9877a0ea54c20f47524610683a8c307261d44983920ea0cc04fc7500602763a7a2fa671d3b97d320e9c4be57c74dc5f2b63a6b2f9531d3417ca78e988be10474be5f0703a592f63a1d2b17b1c0e940bd408749a5e9fe3a472e9111d22174848e904ba414747c5d1fa3a382e8df1d1a9746e0e8bcb9b4874585cd903a292e6c61d131735e0e880b8bb4743a5c5ca3a112dda21d0716ecc0e814b750874045ba7c39ff2dd3c1cfe16e9c0e7ccb74d473e05ba6239ed2dd2d
        else
          0x1dc59c0bc0ee20e05d8770a702d83b7c375c71dbc9bae18edd8dd6ec76e66eb6e3b70375ae1db69bad60ed9cdd5cc76c86eade3b5e373ff1dad9b9fd8ed54dca9876a46e5383b4f3729a1da61b9480ed18da3e876866d1f03b3d35e8b1d9d1af3d0ecdcd79e076626bcb63b2835d5e1d929aeac8ec88d755476326aeba3b16357551d881aa030ec34d5010760e6a7f23b0134f3e1d7f1a79e0ebe0d2d6c75ea696ae3af234b4f1d779a5a58eba4d0e1875cc687083ae33437a1d701a1bc0eb74d0dbc75b4686d63ad433e4a1d6899f200eb2cce1a87590670d03ac2332f2
      else
        if x < 3 then
          0x1e3aa1aa18f1c90d4fc78d886a0c3c69435041e3321a7d8f18d0d3dc78ba869c43c5a434e01e2a21a5b0f1450d2d4789c869583c48434a71e22a1a518f0fd0d26c78788692e3c364338a1e19a19c00f0c10cdf8785a866e83c27433421e122199c0f0790cca87836866403c124331e1e07a198e8f0310cc707812866283c03432b11e00219548efe90ca0877ee864f03bee432761df5a193a0efa10c9b077c4864d43bdf432601deca192f0ef590c9507776860c63bb8430601dd91e8550eebcf42a0774c77c963ba33be471dce9cc468ee5ce2c787728716283b8e38182
        else
          0x1ec9227b80f63113d587b1289e983d7d44d7a1ebba26ad0f5d1135607adc882fc3d6b4417c1eafa1ccb0f5710e64c7ab28731e3d564398c1ea821cb90f5350e5a07a888729c3d41439441e9aa1c950f4c90e49c7a5e872463d2c439201e91a1c830f4810e40c7a3a871fe3d1a438fc1e8a21c710f4450e3607a108717c3d05438bb1e8121c5b8f3fd0e2d079ec870ec3cf3438731e7821c378f3b50e1b079ce8700e3ce4438031e6f21bb08f36d0dd6479aa86e7a3cd2437351e49a1acb8f2410d64c791a86b163c8a435871e4221aaf0f2050d55078f686a9c3c784354c
    else
      if x < 6 then
        if x < 5 then
          0x1f5f22d318faed1697c7d6a8b4563eaf45a031f5622cff8fa99167ac7d468b3ce3e9d459d31f4d22ce78fa51166bc7d228b3563e8b4598b1f4422cc38f8dd161e87c688b0e03e2e4586b1f15a2c338f8a1161787c4a8b0b83e1f458531f0e22c278f859161187c268b0883e0d4583d1f0522c1a8f81115e787c028af383df84577d1efaa2bbd0f7c915de07bde8aeea3de64575a1ef1a2ba80f75114af87ba28a5783dcb4529a1ee42294c0f709149e87b7e8a4e03db9452561edb229260f6c1149287b5a8a4803da74523e1ed22291a0f67913f047b3689f723d9544f7a
        else
          0x1fd5a3d278fea11e92c7f448f43e3f9f47a1b1fce23d098fe651e83c7f268e55a3f90472a51fc5239018fe1d1c7fc7ef08d8b43f7546c501fb7a36270fdb11b1107ecc8d7ee3f6346bf31fb0235f58fd751af9c7eae8d7ac3f5446bcc1fa7235d18fd2d1ae7c7e848d71c3f3f46b8b1f9e235c38fce51ae107e668d7043f3046b781f95235bb0fc9d1adb07e428d6d43f1e46b601f8c235af0fc551ad507e0c8c6ca3f034635d1f7ea30df0fbe9186f07de88c24a3ef14611d1f75a308b0fba1184507dc48bff23edf45ff11f6822d3f0fb35169d07d8e8b4dc3ec445a6b
      else
        if x < 7 then
          0x2047a5c561020d2e278810097128407a4b7fe203ba5bfe101c52deb480dc96f4a406b4b7a2203425bcc1017d2cc5880b89662640594b30f202b25986101412cb38809a96588404a4b2c22023a595c100f92c7d88076963e640384b1ef201aa58f6100a52b4e8804c95a6040204ad16200ea56861005d2b428802895a00400e4acfe2005a567a100092b0f87ffe958683ff64aa3a1ff9a551b8ffc12a8cc7fda954603fde4a9fe1feda54fa0ff552a1e87fa4950f03fcc4a6761fe4a533a0ff19299a87f8694cd03fbd47cb41fdd23e550fedd1f2807f628f4b63fae47a57
        else
          0x20b22636a105792f68882b697b3041584bd9520aaa5ec69053d2f3b88298979c841494bce220a325e6c1050d2f35882809799841374bcca209a25e60104c52f2f8825c9796841254bcb2209125e541047d2f29882389793841164bc222089a5e0c104412f058821a9781841074bc0a208225e00104052eff881fc977e840f54bbf2207925df4103b12ef9881d2977b840e34ba62207025d30103692e86881ae9743040d14b967206725cb1903212e56c818a972ae40b64b93a2059a5c98102b52e45881549721840a44b8fb2050a5c7b9026d2e3688130971a040924b8b6
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x212ba8058109514029884a2a0148424b4ff4d212427fa2909153fd0484849fe72423c4fec9211ca7f60908cd3d26c84609e92e42184e2b6210aa71561083d38a9c84189c54642064e29b2101a714b907d137cb883e29be5841eb4df2220f426f901078932b5883be995a841dc4caca20eca65641074d32af883a09957841ca4cab220e3a65581070532978837c994b841bb4ca5220dc26528106bd328c483589945c41a94ca2c20d3265149066932894832e9944441944ca2020c8a650e9062d31f04831098f7241824c7b520bfa63d6905e531cc482ec98e5241674c6dd
        else
          0x21842b27810c15593b88604ac9c842fc56422217cab20c10bd95905885e6ac81842f05640a2176ab20010b9d58b7885c8ac5a842e1562d2216f2b16410b61586ec85aaac36e42cf50a3721662851990b25428a8858ca145042bd503d6215d281ea10add40f288568a079042ae503462155a81a210aa140ce8854aa0670429f5030a214e2818410a6540bf8852ca05f84290502322146a811810a2940898850ea044842845021a2140a810c109f94083884f6a04184275501d22139280e8109bd4071884d8a03884269501ba2133280dc10981402f884baa0178425a500b2
      else
        if x < 11 then
          0x21ebac9b810f5164db887a2b26c843cb5936221e42c9ac10f0964d58877eb269843b95930b21db2c98390ec164628875ab231043a75909221d22c84410e6d623e88730b11e04392588c721c7ac46190e2561568870cb0ab0438056c4721beab62190ddd5b02c86e8ad80e437156bff21b72b5fd90d955af7886c4ad7b6435f56bd721ae2b5ea10d595adf886a6ad6e8434d56ac721a52b56190d115aaec8682ad56e433b56a5b219c2b52b90cc95a2ac865ead14e43295666b21932b33390c8159508863aaca70431a56536218bab29610c51594a88622aca40430b564fa
        else
          0x22593135c112bd89ad88958c4d5844a9626aa2253313501128188c38893ac4608449a62302224bb117c11245881d8891cc40e8448b6206a224431034111f18013888f2c00984476600422239b0020111b57fd7888d4bfeb844675ff5222322ffa8111797650888b6bb28044555d93622292ec9a11119758888886bac30443d5cae1221d2e56c910d172b548862b959a442b5ca4f22142e5259107d729188838b948644195ca3f220b2e51e1104172828881ab940044075c9e322022e4ef90fe17197c87eab8cb643ef5bf6221f62dfb010f996f19487c6b78ba43da5937a
    else
      if x < 14 then
        if x < 13 then
          0x22bf36164115e1b09b88aead84c8456f6c1b622b6360da115a5b06cc8ac6d835445606c1a822ad360a69155db05148aa2d81d6454e6c0e722a2b5ffe91509affe88a7ed7ff0453c6bff5229b35ddc914cdaeec48a5ad76f4452a6bb782293b5db711491aedb08a36d75dc45186bae4228935bfc9143dadfc48a12cfae4450667d6b2281b3eb3913f59ee6889f4cf72044f467b8e2278b3dc2113ad94c0489d0ca5f244e264f41226fb279c9137193cd489b2c9e5a44d664f2a2269b279011335939a48994c9cc244c764e5d22623272a912f98a1f88976c50e844b5626c2
        else
          0x232fb6a5191965b526c8cacda92e464a6d48f2323b6a4591911b520c8c82da8fe463b6d477231c36a39918d5b51ac8c64da8ce462c6d40b2314b6a039188db4f9c8c40da7c6461a6d3db230bb69eb917fdb49488bf8da49045f96d24622fb36922117cdb48f08bdada3fa45ea6d1f522f23677d11785b3be08bb6d9d3445d86ce9822e93653d1173db29e08b98d94dc45c96ca6c22e1b652511701b29208b74d945245b76ca2122da36510116b9b26e88b56d937045a26c86d22cfb643511671b21a08b32d90ca45936c33622c83619a11629b0ca88b0ed865045816c2ca
      else
        if x < 15 then
          0x23adbd25411d55e91d88ea4f48d847407a181239ebd0bc91cc5e35c88e5cf1ad0472878d662392bc6ae11c7de35688e38f1aa0471678aba2389bc55811c35e2ab88e14f154846f878a12237abc50411bbde28188dd8f13f846e37895a23703c4ac11b69d65a88daeeb2c046d47595d2368bacaa91b2dd3e688d90e9f3046c274e1a235fba70c11ac1b5bf88d5adadf846aa6d6f32353b6b7791a85b5b388d3cdad98469b6d6c3234c36b5f91a49b58f88d1edac7846896d626234336b12119e9b54dc8ceedaa6646746d52b2338b6a93919adb52cc8cd0da95e46626d4a7
        else
          0x241e44035920e620188906d100c0483087b192416c3d889206e1bfc890310dfd0481586fe62409437ee120320aafc901305576480682ab32401c1557920020aa988ffb0554847f7829e723fa414f191fc60a76c8fdd053ae47e88070a23f2c038011f8a01bf88fbf00de847d9805ba23eb402d811f29f9f448f8efcf9247c17e7ad23df3f3d291ec9f816c8f5efc0ae47a97c95623d33e4aa11e81f25288f3af929047977c84523ca3e41e91e39f20a88f16f9050477f7c7a723be3e3d191dd9ee3c88ee6f71d047707b8e523b6bdc6e91d9de95688ec8f4aa0475e7a4b2

private def refPage1 (x : Nat) : Nat :=
  if x < 23 then
    if x < 19 then
      if x < 17 then
        0x2490465b49246a32d94922f196ba49088b3ba2482c59d81240a2ceb491ff1674a48f98b222247b4590c123c22c85891db1641848e78b20a2472459001237a2c7f891b7163e848d58b086246945842123322c1e89193160f048bd8acf6245d4567a122de2b3a89169159d048ae8ac1e2455c560e1228a2b054913f15824489c8ac10244cc56069224e2a93891211548848878a916244245486121fa2a42890f71520048758a7d12439453e4921be29f1890d914f7848668a0062431c50021218227fec90bb13fee4857881d6242a440ea1213a20698909710348483f8806f
      else
        if x < 18 then
          0x2506cf6919281e7b3f894093d9e849fe9eb2624fdcf592127d66b72893e535b9049ec9ada624f4cd6d21279a6b66c93c735b2e49dd9a92724ed4d4919275e6a46893a93523049ce9628e24e5cb1461271652ce493852966249bc94ad924dcca568926ce5033c936128196499b8fe2924cc47f109264a3eb88931f1f5b049898faca24c347d6012602398c892fb1cc60496e8cf2624b5c6791925a233c7c92cb19e38495f8ce6224ae467301255a336c892a719b5049478cda624a2466d1925063367c927d19b3849388cd96249ac66ca124b23309892531983849238cb71
        else
          0x256fd29fd12b7294fc095ad4a7dc4ad3a53e42566d210312b2a907f095894838e4ac1a41c3255dd201d12ae2900e0955947df24aa9a3ef12551d170b12a828b8509535429dc4a97a14e425474fc9c92a2e7e4d895113f2684a859f931253fcfc2f129f27e17094ed3ef0c4a739f78425384fbbd929b67dddc94cf3edbc4a649f6dc252f4fa731296e7d39094ab3e3724a529f1b125264f8a5129267c520948d3e27c4a439f13c251ecf85f128ea7c2d094693e0cc4a319f06425174f82d928ae7c15c944b3e0544a229f028250fcf80f128727c070942d3dbf24a139edf1
    else
      if x < 21 then
        if x < 20 then
          0x25dd5462192edea30fc97635171e4baea8b8b25d2d45c312e8aa2e0c973f516fe4b9ca8b7c25c9d456312e42a2b0c971b5157e4b8aa8abc25c25455512e06a2aa096e5514e44b6fa8a6f25b65453592da6a29a096c1514cc4b5da8a6325ad5452f92d5ea297096a3514ac4b4ea8a5425a45452512d16a2920967f5147c4b3ca8a3c259cd451992cdaa28bc96615144c4b2da8a2425955450d92c9ea285c964350e224b1ea8709258c5438292c56a1bf4961f5038a4b0ca81bd258353feb92c0e9ff4c95f54f9e24af7a7ce92578d3e7292bba9f37495d14f9ae4ae5a7cd3
        else
          0x26555e4559329ef229c99437913c4c9ebc89c264dde44993262f223c991f7903c4c8cbc81b2644de40b9321af2050990178fec4c7dbc7f4263bde3e3131d2f1f1098e378f764c6ebc7b726345e35493196f1a8498bf789924c5cbc4c1262b5e0849314ef0404989577f584c47bbfab26225dfd3930faef8e4987777c624c35b84c026195c25a930bee12b498537058c4c26b82c426105c15d13076e0ae0982f6719c4c14b38cc26075905c9302ec82c4980b631e44c02b18e825ffd8c7312ff2c637097db61d5a4beab0ea525e654cdc92f26a66c497875335a4bc0a99a5
      else
        if x < 22 then
          0x26ece0be11375b05ee09ba182f544dcdc17a026e560bcf1371f05e509b8382eda4dbec176526dae0a1d936cb050dc9b59824ec4da9c126c26d1e01e39368300f0c9b3b8076c4d97c003a26ca60018135c2ff80c9adb7fbfe4d67bfda326b25fecf9357aff5489ab77fa904d55bfb3326a95fd97934a2fe1089a4b7f0704d1cbdad2268cded641345af6b189a277b5784d0abd93b2683dec9b93412f64cc99fd7b2544cfbbd927267adec77933caf63ac99d97b1c64ce9bd8df2671dec5393382f628c99b57b0464cd7bd81f2668debed9333af5f5c9967799ac4cb0bccd4
        else
          0x275d660a993ac7304cc9d5d9825e4ea8cbd062752e5e8213a7f2f3e89d39979f04e90c7fce2746e3fe613a2b1ff089d0f8ff804e81c7f4d273f63fa2939e31f8e49ceb8fc624e6cc5dba2734e2edc1396b133389caf899984e54c4cc22728e26601393b132d89c97899684e45c3b9a272161dcc138e70e8989c6d874484e30c2024271560ec11389f076009c4983aec4e21c1d74270de0eb693863075949c2583abc4e0fc1d5c270660ea913827075409c0783a7a4e00c1d3526fd60e37137df071b09bdd8321e4debc190b26f460c8113797064009bbf82f9c4ddcc17c4
  else
    if x < 26 then
      if x < 24 then
        0x27d56cf1813e93662ec9f43b316e4f9bd66a227cc6b34c13e5759a549f25acd1a4f8cd663227c4eb31813e0f596889f01acb404f77d18f527ba68c7693dbb45f889ed7a2fb04f68d17d627b2e8be613d7f454fc9eb9a2a764f50ce2d227a6e716813d2b38b209e899c58a4f41ce2bd27996710e13cb337ca89e539be404f26cdf1d2791e6f8a93c7733b609e3599d9a4f17ccec52788e65a913c3b32d409e119963c4f02ccb0a277fe658413be732b589de19920c4eedcc90527756648213b93323f49dc3991ea4ed8cc8cb276ae646393b3330d489d93986904ebdcc157
      else
        if x < 25 then
          0x284479e061420bced28a0ffe7680507cf3b3e283cf9d9a141c3b9154a0dbdc89a5067ee3c62832771de1417bb8e28a0b7dc700504cee3272824f71919410fb8c78a081dc628503aed796281bf6bc6140bb95e3ca057caf165025e5747281172ba19407395758a033cab985013e4ad02808725631403792af0a00fc8cb65004e465727ff712cf13fe381c589febc0e184fefe065f27f67032d93f9b817cc9fc7c0bde4fdde04bd27ed7025a93f537ff489fa3bff904fcedffc627e5effde13f177ebec9f85bf5ee4fb9d9e5227db6cf2413ecf679189f61b3c784fadd9e3a
        else
          0x28b502410145901206ca2c20902e51490295228a3014a4145000a3eca27a051ee5134028b6289881459144b80a2c0a256051585125021d02891010e31447c086f0a232042965116021472888005a51443402d08a214016805104006dd28808036a943ec01538a1f000a9850f1ffdd228777fee4143a3ff46ca1cbffa2e50dfffcd3286e7fe679435bfee0ca1a7ff6fe50cdffb7728657fdb99431ffedaca189ff6ce50beff582285dffac0142d7fbb48a165fdd9050acfeaeb2854ff5739428fddb48a141eed90509df76c6284d7bb5e14253dc7eca123ee3ee508bf3c16
    else
      if x < 28 then
        if x < 27 then
          0x293316be994980b5ecca4ba5af5e5251279ba292713cd8149207ff58a48a3ffa8523f1fb4b291e0fda3948d876fc8a4663b7d0522d1dbda29150ede81489076f38a4423b788521b1dba7290c0edd19485476e6ca4243b72e520c1db5629048eda61480c76ceca4003b66e51fa1db0b28fb8ed83947c476c08a3dc3b5f051e81daf628f28ed761477c76ba8a3b83b5c051d61dade28e98ed6a146c876484a35e3b23251ac1d91628d48ec8614674620d8a33431068518e0656928c5832b01461412fa8a304097c0517f04bdd28be025ea945d812108a2e609070516d0482a
        else
          0x29afa734d94d6527e64a6708e50653354727f2997a387714cb11c390a64c8bf9c532345fcc299022fe114c7517f00a62e8b4c2531445a5929829e9ce94c08f4e64a5fe7a72a52f93d04a297b1e82014bb4e96dca5d474b6652e73a5aa29721d2d414b78e8c8ca5b67463e52d53a1a629691d0ce14b30e83c4a592741d252ba39ffe295b9cffe14ad0e7fcca56273fde52ab39fe629541cff214a94e7f6ca54473fae529c3320a294c9990014a4cc1b14a52060d7a528d306ba29451835814a10b7c74a5025be2a527b2de96293c16f4a149c8b79c8a4de5bce052692d7d7
      else
        if x < 29 then
          0x2a26379df9510dba844a880dd412543769cc52a1a34e5e950b9a6e28a856d37105425684d22a113426415071a007ca832d00365413651ce2a08328e61502993fc4a80ec9fd2540164fe529ff327ee94fe193e14a7eac9efa53e962c4f29f33162594f818b0e8a7bac586053d1604d729e73026994f215d7e8a78aaebe053bf5663a29de2b31814ee5598b4a76cacc4a53aa55f9b29d3aafcb94e794f0c8a736a7854539853c2829c929bee94e3d4df54a7129e29e53864f14b29c02782a94df53c134a6ee9d6a453744eb4829b72752f94dad3a96ca6ca9cd3e53624e69e
        else
          0x151f1c4d38a8f2e26985473712ee2a3838976151a9c1138a8cee089854616fc412a2f37e1c95161beb04a8aadf572544f6f3c3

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

def db : Database := MinorProducts.database 62504 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1403).map item

theorem count : rows.length = 1403 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 2,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4943,[(62564,false)]) ∧
    item 1 = (4944,[(62565,true),(60504,false),(62059,false)]) ∧
    item 2 = (4945,[(62567,false),(60503,true)]) ∧
    item 15 = (4967,[(63561,false),(62057,true)]) ∧
    item 346 = (5528,[(103198,false),(2,true)]) ∧
    item 1402 = (7209,[(504090,false),(61493,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62504 by omega),
    MinorLinks.extend,MinorDictionary1952.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62504 := by
    by_contra! h
    rw [MinorDictionary1952.outside _ (Or.inr (show 62502 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1952

-- cert31 section ProductTrace1952
-- Generated by generate.py from 1952 and model.py.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1952

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4942. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1952
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1952 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x158055168c054014c5a20148051014004f168404e01345a0013004b012859f012459e1674048011c046167059b0114044166804301085990104598010003f165c03e00f403c00ec59600e803900e003700d8035165403400cc59400c8031164c03000bc59200b802d164402c00ac59000a8029163c028009c58e00980251634024008c58c0088021162c020007c58a007801d007001b162401a00645880060017161c0160054586005001300480111614010003c584003800d003000b160c00a00245821604580002000715fc57e0018005001000315f457c0008001000057b
        else
          0x27409c177009b02685db026409817685d917605d717585d517505d317485d117405cf17385cd17305cb17285c917205c7025c0960254094171809302485c50244090023c08e171008d023008b02285c30224088170808702180851704084020c5c0020808116fc08001fc07e01f45be01f007b16f407a01e45bc16ec07801dc07601d45ba01d007316e407201c45b816dc07001bc06e16d806d01b05b501ac06a16d05b316c85b116c05af16b85ad01a406816b006701985ab16a806501905a9018c5a80188061169c060017c05e01745a6169405c016c05a0164058015c5a4
      else
        if x < 3 then
          0x185c6161854614184c6121844610183c60e183460c182c60a182460803880e1181c0e0037c0de037460603700db18140da036460403600d7180c0d6035460218040d4034c0d2034460017fc0d0033c5fe17f45fc17ec0ce03345fa03300cb17e40ca03245f803200c717dc0c603145f603100c317d40c203045f403000bf17cc0be02f45f217c45f002f05ef02ec0ba17b80b902e05ed17b05eb02dc0b602d40b417a80b302c85e917a00b102c05e717985e502bc0ae02b40ac17905e302ac0aa02a40a817880a702985e117800a502900a302885df17780a1028009f02785dd
        else
          0x193464c192c12c04ac64a04a81291924128049c1260494648049012304886470484120047c11e191811d047011b046864504641181910117045864319086411900115045063f044c11218f8111044010f043863d043410c18f010b042863b18e810904201070418639041410418e01030408637040410018d80ff03f863518d063318c80fd03f063103ec0fa18c00f903e062f03dc0f618b80f503d062d18b062b18a80f303c862903c40f018a00ef03b862703b462603b00eb18940ea03a462403a00e7188c0e6039462203900e31884620187c61e187461c186c61a1864618
    else
      if x < 6 then
        if x < 5 then
          0x60017f19e417e05f417c05ec67805e817905e017705d817519dc67605d017305c817119d467405c016f05b816d19cc16c05ac16a05a467205a0167059816519c4670059016319bc162058466e058015f19b415e057466c057015b19ac15a056466a19a4668199c158055c66605581551994154054c6640548151198c150053c6621984660053814d197c14c052c65e05281490520147197465c05181450510143196c142050414004fc65a196413e04f413c04ec658195c65604e8139195413804dc65404d8135194c13404cc652194413204c4650193c13004bc12e04b464e
        else
          0x7581d507501d31a8c1d207446a207401cf07381cd1a846a007301cb07281c91a7c1c8071c1c6071469e07101c307081c11a741c006fc1be06f41bc06ec1ba06e469c06e01b706d81b506d01b31a6c1b206c41b006bc1ae06b469a06b01ab06a81a91a641a8069c69806981a51a5c6961a546941a4c6921a441a4068c69006881a11a3c1a0067c68e1a3468c1a2c19e067468a067019b1a2419a0664198065c68806581951a1c194064c6860648191064018f1a14684063818d063018b1a0c6821a0418a0624188061c680061818519fc184060c67e060818119f467c19ec67a
      else
        if x < 7 then
          0x8b022b1b3422a08a46cc08a02271b2c6ca1b2422608946c808902231b1c22208846c6088021f1b146c4087821d087021b1b0c21a08646c208602171b046c01afc21608546be08502131af421208446bc1aec210083c20e08346ba083020b1ae420a08246b808202071adc20608146b608102031ad46b408082011acc20007fc6b207f81fd1ac41fc07ec6b007e81f907e01f71abc6ae07d81f507d01f31ab41f207c46ac07c01ef1aac1ee07b46aa07b01eb1aa41ea07a46a807a01e71a9c1e607941e4078c1e207846a607801df07781dd1a941dc076c1da07641d8075c6a4
        else
          0x1bc82870a186f10a142841bc02830a082810a006ef09fc27e1bb827d09f027b1bb427a09e46ec1bac27809dc27609d46ea09d02731ba427209c46e809c026f1b9c26e09b46e609b026b09a86e509a42681b9026709986e309942641b886e1098c26209842601b8025f09786df097425c096c25a1b786dd09642581b7025709586db0954254094c6da09482511b64250093c6d8093824d1b5c24c092c24a0924248091c6d6091824509102431b5424209046d4090023f08f823d08f023b1b4c23a08e423808dc6d208d823508d02331b446d01b3c23208c423008bc6ce08b822d
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb482d11c9c2d00b3c7260b382cd1c947241c8c7221c842cc0b2c7201c7c71e0b282c91c742c80b1c71c0b182c51c6c2c40b0c71a0b082c11c647181c5c7161c542c00afc7140af82bd1c4c7120af02bb1c442ba0ae42b80adc7100ad82b51c3c2b40acc70e1c3470c1c2c2b20ac42b00abc70a0ab82ad0ab02ab1c242aa0aa47080aa02a71c1c7061c142a60a942a40a8c7040a882a11c0c2a00a7c7020a7829d1c047001bfc29c0a6c29a0a646fe0a602970a582951bf42940a4c6fc0a482911bec2900a3c6fa1be46f81bdc6f61bd46f40a3828d0a3028b0a286f30a24288
        else
          0xc903231d543220c847540c8031f1d4c31e0c747521d447500c7031b0c683191d3c3180c5c74e1d343160c543140c4c74c0c483111d2c74a0c4030f1d2430e0c347480c3030b0c283091d1c3080c1c3060c147460c103031d143020c047441d0c7420c002ff0bf82fd1d042fc0bec7401cfc73e1cf473c0be82f90be02f71cec2f60bd42f40bcc2f20bc473a0bc02ef0bb82ed1ce42ec0bac2ea0ba47380ba02e71cdc7361cd42e60b947340b902e31ccc7321cc42e20b847300b802df1cbc2de0b7472e0b702db1cb42da0b6472c1cac72a0b602d71ca42d60b542d40b4c728
      else
        if x < 11 then
          0xdd43741e103730dc87830dc43701e0836f0db836d0db07810dac36a1e003690da03670d9877f0d943640d8c3621df83610d8077d0d7c77c0d7835d1dec35c0d6c77a0d683591de43580d5c3560d547780d503530d483511ddc3500d3c7760d3834d1dd434c0d2c7740d283491dcc7721dc47701dbc76e0d203471db43460d1476c0d103431dac3420d0476a1da47681d9c3400cfc33e0cf47660cf033b1d9433a0ce47641d8c7620ce03370cd83351d843340ccc7601d7c3320cc475e0cc032f1d7432e0cb475c1d6c75a1d6432c0cac32a0ca47580ca03271d5c3260c94756
        else
          0x1ed87b51ed07b31ec87b11ec07af1eb83c30f087ad0f043c01eb03bf0ef87ab0ef43bc1ea87a90eec3ba0ee43b81ea07a70edc3b60ed43b41e983b30ec87a51e907a31e883b10ec03af0eb87a11e803ad0eb03ab0ea879f0ea43a81e783a70e9879d0e943a40e8c3a21e703a10e8039f0e7879b0e7439c1e6839b0e687990e643981e603970e587971e583950e507950e4c3921e503910e407930e3c38e1e4838d0e307910e2c38a1e403890e2078f0e1c3861e3878d1e303850e1078b0e0c3821e283810e007891e2037f0df837d0df07870dec37a1e183790de03770dd8785
    else
      if x < 14 then
        if x < 13 then
          0x103040b1fb440a10247ec10204071fac7ea1fa47e81f9c7e61f947e41f8c7e21f847e01f7c40610147de1f74404100c40210047dc1f6c4000ffc3fe1f683fd0ff07d90fec3fa1f603f90fe07d70fdc3f61f583f50fd07d50fcc3f21f507d31f487d11f407cf1f387cd0fc43f01f303ef0fb87cb0fb43ec0fac3ea1f287c90fa43e80f9c3e61f203e50f907c70f8c3e20f843e01f183df0f787c50f743dc1f103db0f687c31f083d90f603d71f043d60f547c00f503d30f487bf0f443d01ef83cf0f387bd0f343cc1ef03cb0f287bb0f243c80f1c3c61ee87b91ee07b70f143c4
        else
          0x208c45611548222084454114c820207c452114481e207481c114044f206c81a113844d206444c112c8181128449205c8162054448111c44611148141110443204c4421104812204444010fc810203c80e203443e10f443c10ec43a10e480c10e0437202c80a10d84352024434202043310c843110c080710bc42e201842d10b042b10a880510a4428201042710988032008425109042310888011084420107c41e200041d107041b10687ff10644181ff87fd105c4161ff041510507fb104c41210447fa104040f1fe47f81fdc7f61fd47f41fcc7f21fc47f01fbc40e10347ee
      else
        if x < 15 then
          0x12a04a721444a61294850213c84e21344a4128c84c12884a1212c4a0127c84a212449e1274848127049b211c49a12648461260497125884512544942110493210c4921244842124048f210448e1234840123048b20fc48a1224488121c83e121848520f483c12104831208481120047f20ec47e11f483a11f047b11e847920e447811dc83811d847520dc83611d047320d447211c447011bc83411b846d20cc83220c446c11ac46a20c046911a082f20b882d20b046720ac4661194464118c82a11884611180829117c45e20a045d209c45c116c826116882520904591160457
        else
          0x13d04f322144f213c488413c04ef220c882220488021fc87e21f487c21ec87a13b84ed13b04eb21e487821dc4ea13a487621d487413a04e721cc4e613944e4138c87213884e121c44e0137c87013784dd21bc86e21b486c21ac86a21a44dc136c86813684d9219c86613604d713584d521944d4134c4d221904d11340863133c4ce133486213304cb21844ca132486013204c7217c4c6131485e13104c321744c2130485c13004bf12f84bd216c4bc12ec85a12e84b921644b812dc85812d84b512d04b3215c4b212c485612c04af21544ae12b44ac12ac854214c4aa12a4852

private def selectorPage1 (x : Nat) : Nat :=
  if x < 17 then
    0x22e0541150053f22dc53e22d88b522d08b322c88b122c08af22b88ad14f453c22b053b14e88ab14e453814dc53622a853514d08a922a08a7229853314c8531229453014bc8a4228c52e14b452c14ac8a214a85292284528149c8a01498525227c89e227489c14905231488521226c520147c51e147489a147051b226451a1464518145c8981458515225c514144c89614485112254510143c894143850d224c892224450c142c8901428509223c508141c88e14185052234504140c88c1408501222c50013fc4fe13f488a13f04fb22244fa13e488813e04f7221c4f613d4886
  else
    0x8dc15e8579236c57815dc8da15d8575236457415cc8d815c8571235c57015bc8d6235456e15b48d4234c56c15ac8d215a85692344568159c8d01598565233c564158c8ce15885612334560157c8cc157855d232c8ca232455c156c8c81568559231c8c62314558155c8c41558555230c554154c55215448c223048c0154054f22fc8be153854d15308bd152c54a22f054915208bb151c54622e854515108b9150c542

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 5 then
    if x < 2 then
      if x < 1 then
        0x514814320504813f204f4813b204e48137204d48133204c4812f204b4812b204a4812720494812320484811b6045d01116042d81074040d00ff403ed00f5603c500ed403a500e63038900de4036900d73034d00cf4033480cb2032480c72031480c32030480bd402e500b7202d0c0b1302b500a760294809e70269009640245408e30229008730210c08220200807d301e8c078201d1006e6019a006240179005a40159005240139004a4011cc04430101003c400d98033300c0c02d3009d80234007580194005c801520045000d4002500063000900002
      else
        0x9e90276409c9026e409a9026820998826420981025c40961025440941024e20930824a209190242408f9023b308dd0233408bd022b4089d02252088c82212087c821d2086c82192085c82152084c82112083c820d2082c82092081c82052080c8201207fc81fd207ec81f9207dc81f5207c501eb6079d01e34077d01db4075d01d34073d01cb4072481c72071481c1406f501b9406d501b1406b501a94069501a14067c819d20668c1964064cc18f4062d01874060d017f405ed0177405cd016f405ad01674058d015f4056d01574054d014f4052d01474
    else
      if x < 3 then
        0xfa583e540f8503df20f7483db20f6483d720f4d03cf40f2d03c740f1483c320f0483bd40ee503b360ebd03ab40e9583a140e75039940e55039140e35038940e15038320e04837f20ded037560db6036760d85835b60d55834f60d25834540d05033d40ce5033540cc5032d40cac832920c9c832340c7d031b40c5d031340c44830f20c2d030740c0582fd40be502f360bbd02eb40ba482e720b8d02df40b6d02d740b4d02cf40b2d02c740b1482c320b0482bd40ae502b450ac102ab50a9942a240a79029c20a68829820a51029040a29828640a09027e4
      else
        if x < 4 then
          0x162c85892161c85852160c857d615e14574415c1056c41599856241579055a41559055241539054a415190542414f9053a414d90532414b9052a41499052061471051841451051041434c50a3141cc500713ed44f7413be04e96139144e22138084db5135944d24133904cc2132884c64130904be412e904b6412c904ae412a904a82129884a241279049a41260849261239048a412190482411f9047c211e10474411c1046c41199846241179045a41159045241139044a41119043e810e18430810a9842641085441b61055840f6102583ffa0fde03ef8
        else
          0x1b8886dc61b6106d441b4106cc41b2106c441b0886c021ae986b641ac906ae41aa906a821a9106a041a69869551a45068d41a2c868921a0d867f419f4867b219e48677219c9466b71999466061971065a21960865441941064e219308649319150641418f50639418dc8635218c5062c518a1062441881061e21870861a218608614418488610218310608418110600417f105fa217e085f6217d085f0417b105ea2179905e15177505d94175c85d52174c85cd6171d85c3416fd05bd216ec85b5616c505ad416a505a721694859f61665859541645058d4
  else
    if x < 7 then
      if x < 6 then
        0x20f0883a220e08834420c88830220b8882c220a8882822098882422081081c42061081442041080c4202108044200107fe21ff087f841fd107f041fb107e841f9107de61f6187d441f4107cc41f2107c621f0907be41ee907b641ec907ae41ea907a641e9087a221e79079a41e59079241e39078a41e11878041df1077841dc9876e41da1876261d79075b31d5d075341d40c74b51d19474241cf9073a41cd9073421cc8873021cb8872c21ca1072441c81071c41c68871821c51071041c31070841c11070041bf106f841bd106f041bb106e841b9886e42
      else
        0x25f10978425d10972225c0896a62599096242580895c42568895822558894f7252d0949225150943224f58939424cd892f424ad09292248d891d6245d891342444890d4242509054240508ff223f488fb223e488f7223d488f3223c488ef223b488e94239508e14237508db2236488d72235488d32234488cf2233488cb2232488c72231488c1422fc88b9622d508b2322b908aa4229908a242279089a42260889622250889222240888e22230888842211087e621e90876421c9086c621a1086442181085c42164c85542145084e3212cc8474210d083e5
    else
      if x < 8 then
        0x2b4d8ad122b3c8acb42b248ac722b0d0abe52ae90ab642ac90ab022ab88aac22aa88aa822a910aa042a710a9842a510a9042a34ca8942a18ca82429f90a7a429d90a72429b18a68429910a60429698a56429490a4c629288a46429090a3e428f08a3a228e08a34428c10a2c428a88a26428890a1e428690a17328548a11428350a094281509ff627ed09f9227c609ed4279d89e34277d09dd2276509d36273d09cd22728c9c64270909c0226f889bc226e4c9b3626bd09ac326a889a73269489a142678c99a42659099242640898c4262889882261109804
      else
        if x < 9 then
          0x30710c18430510c10430310c08430188c0242ff90bfa42fd90bf242fb90bea42f990be422f888bde42f690bd822f588bd242f390bc862f188bc422f010bbe22ee90bb732ecd0baf42ead0ba742e8d0ba032e788b9c22e688b9822e588b9422e488b9022e388b8a42e190b8062df10b7a22de08b7442dc4cb6d42dac8b6562d850b5d42d650b5722d548b5322d358b4762d0d0b3d62ce50b3542cc50b2d42ca50b2722c948b2142c750b1942c550b1142c350b0762c0d0aff42bed0af742bcd0aef42bad0ae922b9c8ae522b8c8ae122b7c8add22b6c8ad92
        else
          0x30910c204

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x108858765183b71e209ff104fc87645040afe205790f311081314409861e6220ed33880354401a61dada0ed2e87f1143f8861d90c0ed2f87ee543f7261fb8d0fdc58767203f5ae1fad10f2ce07e5f43f2f61e59c0fc5687e2ac3cb381d9990f85b87c2c43e15e1f0a90ec9a07661c3e12a1f0930ec6207661c3de6e1ef310f79787bca43b2801d9470f64f87b2643b2281e5090f2690793f43c9d81e9170f4888762ac3b1a01d8b10f46b87a3443b1881d8c50f46a87a34c3b1601d8bf0ec5687a3283b17e1e8cf0f4648762a83c9ca1e4d2
        else
          0x12739877b503be7a24e4d1272587666049aaa24d530eef2877d68498de24c69126338931843beb4245fd122fd877c103bc4e23efd11f7d88fc183bcba1d90f11f7308f8fc47c721de600ef2f88f8e83bcbe1ddd811d1f88e8e43bc342380511c018777903bbb2237fa0eec988d354469a61da5e0eec988c8f446476232351191987736845a0a22d030ee2688b3f4459f622cf5116798775c03ba7622987114c087682044b3a2259b0ecf68774403b9b6221f7110f88767203b95a21d4710ea08766903b8f6219bf10cdc8766103b8162110d
      else
        if x < 3 then
          0x166638b33043b154000cd1665f8b32e43b1541d8ad000668b32f0001222cc77166388762a8000c22cc57166288762a8000aa2cc4f166248762a83b15a00055166260001245988e2cc410ec550000f45987e2cc390ec550000c43b154003310ec560762ac00060000250ec550762ac00048000190ec550762ac000302caed1657587764c3c9841e2bf1458e8a2c6c3bd201e2490ef2c09fb744fdb61db4c0f0408779bc4cb641e03f12e5f8972e43be201dff112b2b8959444ac9e256490ef620778043bf3024e85127418939f449cf624e75
        else
          0xec580762c4001041d8af001c10001ac3b1601d8b1000350762bc006d4003530ec5700014c3b1601d8b1000290762bc006a40033b0ec570000ec3b1601d8b10001d0762bc00674000230ec580762bc006441d8ab167328b398c59cba2ce5b0007e00033459c7e2ce390ec550762ac59c6a2ce33167168b38ac001801d8ab167028b380c59bfa2cdfb0004e0762ac59bda2cdeb0004200015459b9e2cdc90ec550762ac59b8a2cdc3000240762ac59b7a2cdbb0001e00045459a0e2cd011667f8b33e43b154000f11666b8b33443b154000d9
    else
      if x < 6 then
        if x < 5 then
          0xec570b44345a2160021b0ec580762c45a21e2d1090010d0762c45a1ee2d0f1001010b437c5a1b2004eb0ec570762c45a1be2d0d9000f50b431c5a182004d30ec570b43145a186001d30ec580762c45a18e2d0c1000e90b42b45a156001bb0ec580762c45a15e2d0a9000dd0762c45a12e2d091000d10b41f45a0f60018b0ec580762c45a0fe2d079000c50b41345a0960021b0ec580762c45a09e2d0490010d0b40145a006001d30ec580762c459f2e2cf910002f0762c459efe2cf790000b0002cc3b1600009b0ec580762bc0073400083
        else
          0xcb00080c5ca2a2e5130ec620007ac5c9fa2e4fb0ec620763145c9fe2e4f9000f500134c5c9ce2e4e10ec610763145c9ce2e4e1000e900068c3b1881d8c5000d107630c009441d8bf170ea8b874c002881d8bf170de8b86ec0025800115170d38b86843b17c000fd170c78b86243b17c000f1170c38b86043b17c000d9170bf8b85e43b17c0014516feb8b7f443b17c0011516fd38b7e843b17c000fd16fc78b7e243b17c000e50ec5f0762fc001c81d8bf001928b79403b17e2de3d16f1d8000305acaa2d6530ec5c0b443c5a2120051b
      else
        if x < 7 then
          0xd007631c5ccea2e673000ee07631c5ccba2e65b000dc0004743b18c1d8c70008e0004443b18c1d8c7000880004143b18c1d8c7000820003e43b18c1d8c70007c07631c001d81d8c7000700003543b18c1d8c70006a07631c001900005d0ec6307631c000b8000510ec6307631c000a0000450ec6307631c00088000390ec6307631c000701d8c70001607631c00040000150ec6307631c000281d8c5172d38b9684003a4001c7172ce8b966c5cb2a2e5930ec620006ec5cb1a2e58b0ec620006bc5cb0a2e5830ec620763145cafe2e579
        else
          0x1792c8763583b1ae2f25d1792d8006e0003ba2f25717928876358003a22f24f179248763580038a2f24717920876358003722f23f1791c8763583b1ae001ac0ec6b8006800032a1d8d60ec688bb3bc5d9d200144000188baf545d7a61d8d00ec688badbc5d6d2001440009c8bad945d6c61d8d00ec688baa9c5d542000a80ec688002403b1a2000840ec688001e05cdfe2e6f9001248763183b18e2e6f517379800a703b18e2e6ed17375800a403b18e005551736307631c5cd5a2e6ab000e807631c5cd3a2e69b000dc07631c5cd1a2e68b
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1e60005d46384e31c210ec8307641c6384a31c23000ba0005143b20c1d9090022207641c002880013918dff8c6fe43b20c1d90718d7e8c6bec000d8319a518cd18c6674633361d9040ec748bf71c5fb822fdcc17e1e8bf0ec5f86a2fc330ec740bf0545f8262fc0d17e058763a05ee3e2f719000f58763783b1be2f6ad17b55800298001661d8de0ec6f800148000761d8de179738bcb84004aa1d8d61796f8bcb64004921d8d60ec6b8bca945e5462f29d1794d8009e05e51e2f289001308763583b1ae2f26d17935800740003722f25f
        else
          0xec8707643c64bfa325fb0012a000a4464bce325e10ec870009e464b9e325c90ec870009843b21c1d90f0013000095464b7e325b90ec8707643c64aaa32553000d00c947c64a32001d11928b8c94443b21c0021b191068c882c3b2181d90d191078c8824004341d90d190ef8c8764643ae321d1000e900086c6429a3214b0ec860764346429e321490010d00080c3b2181d90d001010005d463c4e31e210ec8300057463c1e31e090ec8300054463c0e31e010ec830004e463bfe31df90ec8300033463afe31d790ec8307642463afe31d79
      else
        if x < 11 then
          0x194478ca224003fc32887194408ca1fc650f2004f30ec890764546510e328811943f8ca1e4003e432877194388ca1bc650d2004e70ec89076454650ee32871194378ca1a4003cc1d9151940b8ca0446501e32809000d50764546500e32801193ff8c9fe40033c327f7193f880124c3b2241d915193fb8c9fc4003241d915193f78c9fa40030c326ed1937580031c3b228326bd1935d80031c3b2281d913193228c990c006541d9131931e8c98ec0063c000130ec8a076454000241d91300189000a4464c4e326210ec870009e464c1e32609
        else
          0x19fb980004c3b2681d93319fb68cfdac0060c1d91b198f28cc78c663ba331db0005a07646c663aa331d30005407646c6639a331cb0004e07646c6632a33193198c68cc62c000f000061198bb8cc5c43b2341d91b198ba8cc5cc000c000055198b78cc5a43b23400355198b68cc5ac3b2381d91b198b68cc5ac000a8000a9197eb8cbf443b2340009d197e78cbf243b23400061197bb8cbdc43b234000490ec8d076474006901d91b0002400003465e7e32f390ec8d0764546522e32911194878ca4240048c1d9151944f8ca2646512e32891
    else
      if x < 14 then
        if x < 13 then
          0x15307651c6aeba3575b1abaa8d5d4c004bc1d9471ab668d5b2c6ad8a356c31ab5e8d5aec6ad6a356b3000ff07651c6ad1a3568b1ab428d5a0c6acfa3567b000f307651c6abaa355d31aae68d572c6ab8a355c3000cf0d537c6a9b20013f1aa6b8d53443b28c1d9491aa438d5204007bc34dbd1a6dd80062c3b280000530eca0076504000a4003230ec9f076504000141d93f0018500127c6839e341c90ec990764d46839e341c9000cf0764cc6838a341c3002550764cc6837a341bb0024f00064c3b2681d935000c90764cc0092433f75
        else
          0x1ce9d8006280043639cff1ce7c8766183b30e39c851ce418007483b30e39c7d1ce3d8007183b30e39c3d1ce1d8006283b30e39b1d1cd8d8000e83b30e3999d1cccd8000e83b30a398d71cc688e633c73192398c71cc608005103b30a398a71cc508e627c731320012c0ecc28e605c730223980f1cc048e601c73002000b40ecc28e5cfc72e72397371cb98800150002ba3967d1cb3d8766106b84a35c231ae0e8d706c3b298357e51abf18d5f746afb6005a70eca407651c6afca357e31abee8d5f6c0054c1d9471abc28d5e0c6aefa3577b
      else
        if x < 15 then
          0x1ee00800650003a23dbed1edf58767200038a1d9c80ece48007107b32a3d993000228767203b37e3d4ed1ea758002d00016a3d2ef1e9748766f8001521d9be0ecd28ede9c76f423b79f1dbcc8007f83b34a3b7971dbc88007c83b34a3b78f1dbc48007983b3463b75d1dbad80139876cba3b65b00093876690007163b5b71dad8876688000e61d9a40eccc8ec29c761420025e0eccb8ec214761060055e1d71e8eb8ec0018e1d9980ecc38e761473b06001d20ecc38e757473ab639d551cea98006880031639d3f1ce9c8766183b30e39d3d
        else
          0x21a2390d1048687e434390ed0f076824835fe41af900153076824833ae419d120ce79067248338e419c1000ff07682482ebe4175920bab905d44000fc415a520ad190567482b361da04000598767f0000a61d9fc2001a9000cc8005a4002b0ecf60ffe547ff263ff8d1ffc58767b03b3a63e62d1f3158007f83b3a63e6251f311800828003e61d9d20ece98007c87c82e3e411000398767483b3923dc971ee48800a103b3923dc8f1ee448009e0003ba3dc351ee19876720003a23dc2d1ee158767203b3923dc2f1ee148007403b3923dc07

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x241118769700044e4821d2410d876970003d6481dd240ed8769703b4ba4819f240cc8006e80046648125240918769700044e4811d2408d8769703b4ba480df2406c8007a8003764809d2404d8769708fffa47ffb0004d8769703b4ba47fff23ffc800268002ea47d2723e908769583b4ae47cfd23e7d91f3d48f9e6001440007e91f27c8f9321da560ed2c91f27c8f932003fc000ba91ea9c8f5421da560ed1b914e748a736453a0229339149843b46c4525f2292c8768d886eae437510ed0f10d35c869a2434cf21a6490d31c869821da1e
        else
          0x11007699c91b4a48da3246ce92366c004281da67246ae92356c003c81da67246a292350c003801da672469e9234ec003681da67000c807699c003081da670006807699c001881da67000080769949186e48c31246179230a4005941da65002e59230dc9186248c2c0ed32922ffc917f2002b2244fe9227ec0024e1da64244de9226ec0024e1da640ed2f921bf490df6486f5243798009803b4be486dd2436d80092000522486c7243608769783b4be4867d2433d80092090b3e48599000dc8769783b4be4859d242cd8006e00046648225
      else
        if x < 19 then
          0x28357941aa40012a1dada0ed6d8001c03b5b65063d2831d8000109cc8e4e6412731f9398e43b57c001eb26fde937eec3b5700019726f5e937aec3b5701dab9000c500014c3b5040003b0ed4100054491eaa48f53247a6923d2c3b4d8001392479a923ccc91e5a48f2b0ed360003c491daa48ed30ed3600036491d8a48ec30ed360000c43b4d8000190ed3607699c91c4a48e232470e92386c005a81da67246e692372c004e81da67246e292370c005001da67246de9236ec004e81da670012807699c004881da67246da9236cc91b5a48dab
        else
          0x2981794c0a4004285301d2980d8008543b608001f10ed82076c14003e052fc5297e18006443b608525f7292f89497bca4bd21dafa28c73946384004aa1daee000ee9461dca30e21daee000e894613ca30921daee000d6876bb83b5de001ac000ca876bb83b5de0019428b2b9459440005a1daee0ed748001e03b5d20006c2847b9423c4005621dada284779423a40054a1dada28473942384005621dada28393941c84002c21dada2838f941c64002aa1dada00098876b683b5b60013000092876b683b5b6001242835b941ac4001421dada
    else
      if x < 22 then
        if x < 21 then
          0x2d5e296af0c3b6f8002490edbe076df4004905aaf52d5798006e4b55da5aaeb0edbe0008ccb4ece5a7610edbb0007ac3b6ec0012d0edba076dd4002581db7300216167fdcb3fe259fef2cff4876db8ae3aa571d32b8e695c72cae38a571c30eda615c514ae2865713d2b89d876d30ab40e55a012acff9567e40042a1db322ac93956484002c21db3200098876cc8002221db202a29b9514c4004061db1a2a28f951464003d61db1a00059876c68001361db1a2a01e9500ec3b630530e529871800ac43b608530dd2986d800a943b6081db05
        else
          0x2e69097347cb9a32002740edcc97305cb9822001c00edcc97303cb9812001b40edcc97301cb9802001c00edcc972ffcb97f2001b42e582972c0c002021db982e57e972bec001ea1db9800020876e603b732000400edc7972294b91465c89d2e44d8007f83b71e5c8152e4098006a8b901e5c809000cf876e383b71e5c80d2e405800678b8dbe5c6d90006f876e38000561db8e2e307971824005aa1db8a0015897181cb8c021db8a2e29b9714c4b8a5e5c5290010a876e28b800a5c0032dffe96ffec3b710002912d5f296af8c3b6f80026d
      else
        if x < 23 then
          0xedec8013003b7ae001c02ff6397fb04003221dbd62fe4b97f244000821dbd62fe4397f204000821dbd60eddf97bb34bdd9600486000d5876f003b77e004aa0008a977dbcbbed21dba60edd3977db4bbed6001140edd3977bb4bbdd6000b4000249779dcbbce21dba60001e9779bcbbcd21dba60edd49779bcbbcd20033c0edd39779b4bbcd60003c0edd3977994bbcc6000300008a9775bcbbad21dba60edd49775bcbbad200414000609773dcbb9e21dba60005a9773bcbb9d21dba600030876e983b752003600edd38001803b7325cd27
        else
          0x351a29a8d0c000a61dc80000ba9a849cd42421dc7a0ee3d9a8374d41b66a0d535069800510001fa6a07f3503c8771e83b8f66a045350219a80f4d4076000cc0ee3d9a8074d40366a015350098002d0002ea69ea734f508771e83b8f60042134f0b0003f4d3bfe69df90ee3d0771ecd398a69cc30002a19cf74ce7b61dc4c339e299cf0cce77a673bb0ee2619c314ce186670bd3385d87713000202641b5320d9877080c644e632210009f877028c63ce631e10009f877028c566a62b33001018770103b80a000b20ee01800c28003821dbd6
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0xee6a9c04bce025200174000489bff94dffc61dcd4000608773503b9aa6fdf737ef88002a03b9aa6fdef37ef4800270001226fde537ef1877350dc54e6e2a1000b08772e8dc53e6e299000aa8772e83b95a6d6af36b548007f8dad0a6d683001058772b0daafa6d57b0009f8772b0001161dcac0ee568002283b95a6d4a736a508001c8d92ca6c9630007a8772803b9226b89f35c4c801518004666a625353118772003b9026a627353108008c8003be6a595352c9877200004366a505352819a93f4d49f61dc80000ef9a9254d49261dc80
        else
          0xee749c447ce2232001e60ee6d9c20b4e1056002900ee6d9c1ed4e0f660029c383d79c1ea4005221dcda0ee6d9c1eb4e0f5600290000dc9c1cbce0e521dcda0ee6d9c1cb4e0e56001b80ee6d9c1c74e0e36001a0000ee8773683b9b6001dc000e29c1bdce0de21dcda0ee6d9c1bd4e0de6001c4000dc9c1bbce0dd21dcda0ee6d9c1bb4e0dd6001b80ee6d9c1b94e0dc6001ac0ee6d9c1b74e0db6001a00ee6d9c1b54e0da6706cd383658006503b9b6706c5383619c1af4e0d76001883825b9c12c4000ba1dcda382579c12a4000a21dcda
      else
        if x < 27 then
          0x3ed419f69f4fb4f6002483ece39f6704003a21dd923ec439f6204002221dd920eec89f581cfac02002020010d9f5474faa361dd900eec880146cfaa381dd913ea139f5084001641dd713d6e79eb724f5ba87ac853d6418775c0f58fa7ac7b0eeb8000584ef66a77b330eea61dac9ced642002bf0ee9d1d97dcecbe2765ef3b2f48774d83ba6a0011c000648774d03ba6a000083af8f9d7c64003d61dd2e0004d8774b8001061dd2e000298774b83ba620039a001108773d83b9ee00220001058773a03b9d20020a0ee749c449ce2242001f2
        else
          0xeed1077684fce6e7e7313f3979f9ca4005d47e6253f31180084c3bb401dd9f001099f9898fcc3a7e61b00109877680fcbea7e5f3000e5877680fcbda7e5eb000e5877680fcb8a7e5c3000c1877680fcada7e56b00085877680fca7a7e53b00061877680001561dda000049877680000f61dda000031877680000961dda000019877680000361dda03eef29f778c0027e1dd980eec99f6c74fb636002780eec99f6c54fb6267db0d3ed858009b0004f27dabf3ed5c8776483bb267dabd3ed5d8009e03bb267daa53ed518009803bb267da85
    else
      if x < 30 then
        if x < 29 then
          0x406bea035ec3bba01ddd140627a03124000301ddc340142a00a0d004f08002740010800b4c3bb7c0016b0eedf0776fc002d41ddbf000a90004ec3bb7c1ddbf0009d0776fc002440010b0eedf0776fc00214000f30eedf0776fc001e41ddbf3ff569ffaac001541ddbf3ff369ff9ac000941ddb93ff1b9ff8c40047c7fccd3fe6580065c3bb70000bf0eedc00029c3bb701ddb7001d300023c3bb701ddb7001c70001dc3bb701ddb7001bb00017c3bb70000470eedc0776dc0068c0002f0eedc0776dc0065c7fad73fd6880132c3bb640000d
        else
          0x41f3ea0f9ec004921de10000d68778403bc22001ac0ef088006210666a8333341996a0ccad0664a833230ef000777bd04f7a827bb002b900096c3bbe0826c54136180060c3bbe01dddd40ab607774d0275a813ab409d2a04e8c003a4001c7409cfa04e643bba41ddd3409caa04e4d0271a8138b000dd00062d026fe813790eee907774d025ea812f3000ef0006bc3bba41ddd34085aa042cd0215a810ab0002f07774501fbe80fd9407eba03f44002881ddd1407e3a03f0501f7e80fb90009607774501f3e80f99000840003c43bba0000cd
      else
        if x < 31 then
          0x444f2221e3510f161de640ef31a21da110eba8875b0ef3207798d10e701de5b44302a2180c004c01de5d00130a2180800492885ff442fc87796800b0a885dd442ed8779703bcb6885dd442ed800a10004da1de5a0ef2ca208dd104620023e001078779603bcae0050e000d7a20395101c61de58000cba20335101961de580ef2ba2033510196004960ef29a1f8150fc06001440ef29a1f7f50fbf60012c000a88779483bc7a000f20ef11a154d50aa668552d42a95800ba90a9be854d9001518778890a84e8542100109877888003f61de22
        else
          0xc00003f52a3fa951fb0ef94077bec002141dee548a1ba450c52285e9142948a13a4508400594000c74883ea441ec3bdc81dec54778ba3bc451de1e8ef090012123bb351dd96002130ef6223b9b51dcd6001cb0ef6200061c3bd4c1de9145da7a2ed24001f81de9145d4ba2ea451751e8ba890003c0002a5171aa8b8d30ef480000f43bd201de71002f5a25cd03bce28973744b98800ba83bce28972f44b94800ba800b761de6e0015d8779c03bce2002ba0ef3880150d12d781de7144a63a253051297e894b900061077995113be889d9

private def payloadPage2 (x : Nat) : Nat :=
  if x < 35 then
    if x < 33 then
      0x513c0a89dfd44ef2002720efe68013983bf829ed8f4f6c48009e03bf829ed2f4f6948007403bf829ed074f680800650003721dfc00efe08006e03bf7e004b8000caa7b3153d9861dfc00efe0a7b2fd3d97200188000aea7943d3ca121dfb60efdc800e703bece98fb54c7d9800a283bece98f854c7c180090931d1e98e89000d9877d983bec29872f4c394a61cd13087a9843b0efb0077d0d2dcd0002274ad07a568243be541df2b4accaa5664c003bc1df2b4aca6a5652c0032c001bb4ac3fa561e43be541df294aa9ba554c52aa5e95529
    else
      if x < 34 then
        0x562feab17ec005461e0800f040ab173d58b92002720f03fab173558b96005720f03eab04bd58252ac1345606eab036c3c0f81e06f55916aac8ad56460aaf3f5579c8781b83c0ceaae3555719800b283c0caaa93755498800a70004f2aa8bd5545d878190004aaaa88d5544587819154f5aaa7ab000e287819154f4aaa7a3000dcaa9e7554f361e0640f02faa8eb554756001c60f02eaa7cdd53e6200180000aeaa7275539361e05c0f00aa93cdd49e62a4f2f52794800b280024ea4bfd525fd8780503bfe2a280f51404800b483bfe2a2787
      else
        0xf0d50006e57ce7ebe7390f0d50006843c3541e1ad002500786ac00340001950f0d50786b4009281e1ab000ca0006243c3541e1ad002440786ac00310be6175f308af983d7cc12000d50f0d5078694001081e1a50003c2ec09576046001610f0ba0004c43c2e8001250f0ba0782b55dc8eaee41000e02b751d5ba82add3f56e9c878278001e2adad756d68878268001b2adac756d608782683c136adabd56d5d8003300004a1e09a0f04e800c90000321e09a0f04d8000600001a1e09a5631bab18c400bd61e07e0f040ab18dd58c62002ea
  else
    if x < 37 then
      if x < 36 then
        0x65793b2bc84005a80024964a5fb252e43c4941e24b64a32b2518c003581e24b64a26b2512c00328001af647f2b23f8c3c49000197647e6b23f2c3c490001530f10c0003cc3c430c5127628908005843c40cbffe55fff1800ac43c380bfcdd5fe6d8001943c380be7f75f3f88009b43c354be7e75f3f08009543c354be7df5f3ec8009243c3541e1ab5f3e2af9f0d7cf7abe7bb001482f9e3d7cf12002610f0d50786ad7cefabe77b001240786ad7cebabe75b000dc0007757ceaebe7510f0d50007457ce9ebe7490f0d50007157ce8ebe741
      else
        0xf1b3800308001eada1ad6d0d5878d403c6a2da09f6d04c8001003c676d95356ca99b654b5b2a56002ca0006fb6465db23221e33a000da878bb83c5e2004b469bdfb4dee40030a1e2ee0f178800615a6f74d358769ac08001043c5dc1e2d70024f078afda324ad192368c8eb4646c002e81e2bf68bb6b45dac000780011568b37b459a43c57c000c168afbb457c43c57c000550f15f078b04006a81e2bf0002a078afda2aaad155368aa6b4552c000301e2bf68aa2b4550da2a7ad153b0000633301d99802001010f13f07897595e5ecaf29
    else
      if x < 38 then
        0xf88791603c8b2ec827764108007c0003a21e43c0f21e8007400035aeade5756f18790f1c9d4ee4ea1000b0878fb83c7c2e442772210b9107dc8832002be0003f878f803c7c20007e0f1edb8fef5c7f760024800004878f683c78ee281d7140db8a081c4a7ee25390f1e3078e6dbec6adf6330011f00071dbeb1edf5890f1cd078e65be46edf231000c0000455be32adf1930f1cc000455bde2adef130f1cc078da400486dbfba000b5878d98002a61e3660009d878d98002461e36600079878d983c6ce000f20006d878d98001861e366
      else
        0x7b11abd88cc005a61e4d07b0fabd87cc005161e4d00015fbd60d5eb0661e4c800148bd4b5dea5a21e4c27a8ebbd4744003ba1e4c200113bd34b5e9a561e4c0000babd1adde8d621e4ba0f25ebd1adde8d62004740f253801088002aaf132f789948792483c926f125d7892d8002803c90af033778198800b280027ef0015780098792103c8ceee13577099800ba9dbfeeedff100109879199dbfdeedfe900109879199dbf5eedfa9000e58791980042a1e4580f22c800851d906aec833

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

def leftover : Clauses := (List.range 866).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1403 then (item (selector i)).2
  else remaining ((selector i - 1403) % 866)

def suffix : Clauses := (List.range 2269).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 866 ∧ suffix.length = 2269 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1403) % 866,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 866)),rfl⟩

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
    [[(62057,false),(62066,true)],
     [(62564,false)],
     [(62565,true),(60504,false),(62059,false)],
     [(62567,false),(60503,true)],
     [(60501,false),(62564,true),(62567,true),(60511,true)],
     [(62565,false),(60502,true),(60511,true)],
     [(62568,false),(60502,true)],
     [(62569,false)],
     [(62570,false),(60501,true)],
     [(62571,false)],
     [(60504,false),(62569,true),(62570,true),(60514,true)],
     [(60514,false),(62568,true),(62571,true),(60504,true)],
     [(62600,false),(60516,true)],
     [(62603,false)],
     [(60520,false),(60501,true),(62600,true),(62603,true)],
     [(62070,false),(62078,true)],
     [(62057,false),(62084,true)],
     [(63052,false)],
     [(63055,false),(60503,true)],
     [(60554,false),(63052,true),(63055,true),(60579,true)],
     [(63380,false),(60508,true)],
     [(63383,false)],
     [(63384,false),(60557,true)],
     [(63387,false)],
     [(60576,false),(63380,true),(63383,true),(63384,true),(63387,true),(60611,true)],
     [(63561,false),(62057,true)],
     [(63562,false)],
     [(60514,false),(63561,true),(63562,true),(60611,true)],
     [(63572,false)],
     [(63575,false),(60513,true)],
     [(63576,false)],
     [(63579,false),(60582,true)],
     [(60570,false),(63572,true),(63575,true),(63576,true),(63579,true),(60620,true)],
     [(64597,false),(62115,true)],
     [(64598,false)],
     [(62158,false),(64597,true),(64598,true)],
     [(64701,false),(62057,true)],
     [(64702,false)],
     [(62158,false),(64701,true),(64702,true)],
     [(64872,false),(62086,true)],
     [(64875,false)],
     [(62158,false),(64872,true),(64875,true)],
     [(64965,false),(60546,true)],
     [(64966,false)],
     [(64969,false),(60674,true)],
     [(64970,false)],
     [(60644,false),(64965,true),(64966,true),(64969,true),(64970,true),(60719,true)],
     [(65057,false),(62057,true)],
     [(65058,false)],
     [(60550,false),(65057,true),(65058,true),(60718,true)],
     [(65641,false),(60515,true)],
     [(65642,false)],
     [(60781,false),(65641,true),(65642,true),(60723,true)],
     [(66145,false),(62059,true)],
     [(66146,false)],
     [(62225,false),(66145,true),(66146,true)],
     [(66236,false)],
     [(66239,false),(62083,true)],
     [(62225,false),(66236,true),(66239,true)],
     [(66812,false),(60723,true)],
     [(66815,false)],
     [(60554,false),(66812,true),(66815,true),(60871,true)],
     [(67717,false)],
     [(67718,false),(60744,true)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1952

-- cert31 section SumBatch1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1952 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
open Maths.Counterexample
open MinorDictionary1952 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1952 (db)
open ProductTrace1952 (selector remaining)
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
  4942 ≤ q.core ∧ q.core ≤ 7210 ∧ q.index < 866 ∧
    selector (q.core - 4942) = 1403 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4942 ≤ n ∧ n ≤ 7210 ∧ selector (n - 4942) = 1403 + k ∧
    ProductTrace1952.row (n - 4942) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1952.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 866))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1952.truth base B r) ProductTrace1952.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1952.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1952.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumOrder1952
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1952

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 4 ++ List.range' 5 1)) ++ (List.range' 6 1 ++ (List.range' 7 1 ++ List.range' 8 1))) ++ ((List.range' 9 1 ++ (List.range' 10 2 ++ List.range' 12 1)) ++ (List.range' 13 1 ++ (List.range' 14 1 ++ List.range' 15 1)))) ++ (((List.range' 16 1 ++ (List.range' 17 1 ++ List.range' 18 1)) ++ (List.range' 19 1 ++ (List.range' 20 1 ++ List.range' 21 1))) ++ ((List.range' 22 1 ++ (List.range' 23 1 ++ List.range' 24 1)) ++ (List.range' 25 1 ++ (List.range' 26 1 ++ List.range' 27 1)))))

def packet1 : List Nat :=
  ((((List.range' 28 1 ++ (List.range' 29 1 ++ List.range' 30 2)) ++ (List.range' 32 1 ++ (List.range' 33 1 ++ List.range' 34 2))) ++ ((List.range' 36 2 ++ (List.range' 38 1 ++ List.range' 39 1)) ++ (List.range' 40 1 ++ (List.range' 41 2 ++ List.range' 43 1)))) ++ (((List.range' 44 1 ++ (List.range' 45 1 ++ List.range' 46 1)) ++ (List.range' 47 1 ++ (List.range' 48 1 ++ List.range' 49 1))) ++ ((List.range' 50 1 ++ (List.range' 51 26 ++ List.range' 77 38)) ++ (List.range' 115 1 ++ (List.range' 116 13 ++ List.range' 129 13)))))

def packet2 : List Nat :=
  ((((List.range' 142 34 ++ (List.range' 176 8 ++ List.range' 184 14)) ++ (List.range' 198 5 ++ (List.range' 203 3 ++ List.range' 206 1))) ++ ((List.range' 207 13 ++ (List.range' 220 7 ++ List.range' 227 10)) ++ (List.range' 237 18 ++ (List.range' 255 16 ++ List.range' 271 9)))) ++ (((List.range' 280 6 ++ (List.range' 286 9 ++ List.range' 295 1)) ++ (List.range' 296 5 ++ (List.range' 301 10 ++ List.range' 311 3))) ++ ((List.range' 314 7 ++ (List.range' 321 3 ++ List.range' 324 10)) ++ (List.range' 334 5 ++ (List.range' 339 2 ++ List.range' 341 2)))))

def packet3 : List Nat :=
  ((((List.range' 343 1 ++ (List.range' 344 3 ++ List.range' 347 3)) ++ (List.range' 350 3 ++ (List.range' 353 5 ++ List.range' 358 10))) ++ ((List.range' 368 6 ++ (List.range' 374 5 ++ List.range' 379 16)) ++ (List.range' 395 6 ++ (List.range' 401 2 ++ List.range' 403 3)))) ++ (((List.range' 406 1 ++ (List.range' 407 13 ++ List.range' 420 2)) ++ (List.range' 422 8 ++ (List.range' 430 1 ++ List.range' 431 7))) ++ ((List.range' 438 1 ++ (List.range' 439 4 ++ List.range' 443 1)) ++ (List.range' 444 3 ++ (List.range' 447 2 ++ List.range' 449 1)))))

def packet4 : List Nat :=
  ((((List.range' 450 3 ++ (List.range' 453 2 ++ List.range' 455 5)) ++ (List.range' 460 1 ++ (List.range' 461 3 ++ List.range' 464 6))) ++ ((List.range' 470 9 ++ (List.range' 479 15 ++ List.range' 494 3)) ++ (List.range' 497 6 ++ (List.range' 503 3 ++ List.range' 506 2)))) ++ (((List.range' 508 1 ++ (List.range' 509 3 ++ List.range' 512 9)) ++ (List.range' 521 6 ++ (List.range' 527 1 ++ List.range' 528 1))) ++ ((List.range' 529 6 ++ (List.range' 535 2 ++ List.range' 537 6)) ++ (List.range' 543 19 ++ (List.range' 562 4 ++ List.range' 566 2)))))

def packet5 : List Nat :=
  ((((List.range' 568 5 ++ (List.range' 573 3 ++ List.range' 576 1)) ++ (List.range' 577 1 ++ (List.range' 578 1 ++ List.range' 579 3))) ++ ((List.range' 582 4 ++ (List.range' 586 8 ++ List.range' 594 1)) ++ (List.range' 595 16 ++ (List.range' 611 1 ++ List.range' 612 1)))) ++ (((List.range' 613 14 ++ (List.range' 627 13 ++ List.range' 640 1)) ++ (List.range' 641 6 ++ (List.range' 647 7 ++ List.range' 654 1))) ++ ((List.range' 655 3 ++ (List.range' 658 1 ++ List.range' 659 4)) ++ (List.range' 663 4 ++ (List.range' 667 1 ++ List.range' 668 3)))))

def packet6 : List Nat :=
  ((((List.range' 671 6 ++ (List.range' 677 6 ++ List.range' 683 5)) ++ (List.range' 688 8 ++ (List.range' 696 4 ++ List.range' 700 1))) ++ ((List.range' 701 3 ++ (List.range' 704 2 ++ List.range' 706 1)) ++ (List.range' 707 2 ++ (List.range' 709 4 ++ List.range' 713 1)))) ++ (((List.range' 714 2 ++ (List.range' 716 3 ++ List.range' 719 2)) ++ (List.range' 721 8 ++ (List.range' 729 1 ++ List.range' 730 2))) ++ ((List.range' 732 2 ++ (List.range' 734 2 ++ List.range' 736 1)) ++ (List.range' 737 5 ++ (List.range' 742 1 ++ List.range' 743 2)))))

def packet7 : List Nat :=
  ((((List.range' 745 2 ++ (List.range' 747 5 ++ List.range' 752 8)) ++ (List.range' 760 1 ++ (List.range' 761 1 ++ List.range' 762 3))) ++ ((List.range' 765 2 ++ (List.range' 767 21 ++ List.range' 788 2)) ++ (List.range' 790 1 ++ (List.range' 791 2 ++ List.range' 793 2)))) ++ (((List.range' 795 3 ++ (List.range' 798 1 ++ List.range' 799 1)) ++ (List.range' 800 9 ++ (List.range' 809 1 ++ List.range' 810 5))) ++ ((List.range' 815 2 ++ (List.range' 817 2 ++ List.range' 819 10)) ++ (List.range' 829 3 ++ (List.range' 832 2 ++ List.range' 834 2)))))

def packet8 : List Nat :=
  (((List.range' 836 2 ++ (List.range' 838 3 ++ List.range' 841 1)) ++ ((List.range' 842 3 ++ List.range' 845 4) ++ (List.range' 849 4 ++ List.range' 853 2))) ++ ((List.range' 855 2 ++ (List.range' 857 1 ++ List.range' 858 2)) ++ ((List.range' 860 1 ++ List.range' 861 2) ++ (List.range' 863 1 ++ List.range' 864 2))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ (packet7 ++ packet8))))

theorem partition : ordered = List.range 866 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumColumns1952
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1952

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62087,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62160,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62161,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,5,2,3,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62058,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩]
        else ![⟨62282,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62283,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨62090,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨62061,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumPilot1952
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1952

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,2,3,4,5]⟩,⟨62067,![0,1,2,3,4,5]⟩,⟨60507,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 4,[⟨0,4942,4,false,false,62057⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def groups45 : List Group :=
  [⟨.face 2,[⟨115,5243,6,false,false,60508⟩]⟩]

theorem match45 : passed cols frame0 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 115 1) :=
  (batch columns_checked frame0_checked match45).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 4,[⟨1,4946,4,true,true,60501⟩,⟨2,4947,5,true,false,62565⟩]⟩,
   ⟨.column 5,[⟨3,4952,5,false,false,60504⟩,⟨4,4953,6,true,true,60514⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 4) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60515,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60516,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 3,[⟨5,4956,6,true,true,60520⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 5 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,4,5]⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 5,[⟨6,4957,3,false,true,62070⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 6 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 1,[⟨51,5099,5,false,false,12⟩,⟨52,5100,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨53,5101,5,false,false,18⟩,⟨54,5102,6,true,true,60501⟩]⟩,
   ⟨.face 3,[⟨55,5103,5,false,false,24⟩,⟨56,5104,6,false,false,60502⟩,⟨57,5105,6,true,true,60501⟩]⟩,
   ⟨.face 4,[⟨58,5108,6,true,true,60501⟩]⟩,
   ⟨.face 5,[⟨59,5111,6,true,true,60501⟩]⟩,
   ⟨.face 6,[⟨60,5115,2,true,true,91686⟩,⟨61,5116,6,true,true,60501⟩]⟩,
   ⟨.face 7,[⟨62,5119,6,true,true,60501⟩]⟩,
   ⟨.face 11,[⟨63,5122,6,true,true,60501⟩]⟩,
   ⟨.face 16,[⟨64,5127,4,true,true,91742⟩,⟨65,5128,6,true,true,60501⟩]⟩,
   ⟨.face 17,[⟨66,5131,6,true,true,60501⟩]⟩,
   ⟨.face 19,[⟨67,5134,6,true,true,60501⟩]⟩,
   ⟨.face 22,[⟨68,5139,6,true,true,60501⟩]⟩,
   ⟨.face 36,[⟨69,5142,5,false,false,30⟩]⟩,
   ⟨.face 37,[⟨70,5145,5,false,false,36⟩]⟩,
   ⟨.face 38,[⟨71,5149,6,true,true,60501⟩]⟩,
   ⟨.face 42,[⟨72,5152,5,false,false,66⟩]⟩,
   ⟨.face 44,[⟨73,5157,5,false,false,78⟩]⟩,
   ⟨.face 47,[⟨74,5162,5,false,false,96⟩]⟩,
   ⟨.face 48,[⟨75,5165,6,true,true,60501⟩]⟩,
   ⟨.face 52,[⟨76,5170,5,false,false,126⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 51 26) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover45, ``cover1, ``cover2, ``cover3, ``cover43] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumStress1952
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1952

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame44 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62061,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 2,[⟨77,5171,4,false,true,401⟩,⟨78,5172,6,false,false,60504⟩]⟩,
   ⟨.face 4,[⟨79,5173,4,false,true,413⟩,⟨80,5174,4,true,true,29⟩,⟨81,5175,6,false,false,60504⟩,⟨82,5176,6,true,true,60503⟩]⟩,
   ⟨.face 6,[⟨83,5177,4,false,true,425⟩,⟨84,5178,4,true,true,41⟩,⟨85,5179,6,false,false,60504⟩,⟨86,5180,6,true,true,60503⟩]⟩,
   ⟨.face 8,[⟨87,5181,4,false,true,437⟩,⟨88,5182,4,true,true,53⟩,⟨89,5183,6,false,false,60504⟩]⟩,
   ⟨.face 10,[⟨90,5184,4,false,true,449⟩,⟨91,5185,4,true,true,65⟩,⟨92,5186,6,false,false,60504⟩]⟩,
   ⟨.face 12,[⟨93,5187,4,false,true,461⟩,⟨94,5188,6,false,false,60504⟩]⟩,
   ⟨.face 14,[⟨95,5189,6,false,false,60504⟩]⟩,
   ⟨.face 17,[⟨96,5192,4,true,true,11⟩]⟩,
   ⟨.face 23,[⟨97,5195,4,true,true,47⟩]⟩,
   ⟨.face 38,[⟨98,5198,6,false,false,60504⟩]⟩,
   ⟨.face 44,[⟨99,5203,4,true,true,269⟩,⟨100,5204,6,false,false,60504⟩]⟩,
   ⟨.face 48,[⟨101,5209,4,true,true,197⟩,⟨102,5210,6,false,false,60504⟩]⟩,
   ⟨.face 50,[⟨103,5213,4,true,true,209⟩]⟩,
   ⟨.face 52,[⟨104,5218,4,true,true,221⟩,⟨105,5219,6,false,false,60504⟩]⟩,
   ⟨.face 54,[⟨106,5224,4,true,true,233⟩,⟨107,5225,6,false,false,60504⟩,⟨108,5226,6,true,true,60503⟩]⟩,
   ⟨.face 56,[⟨109,5229,4,true,true,245⟩,⟨110,5230,6,true,true,60503⟩]⟩,
   ⟨.face 58,[⟨111,5233,4,true,true,257⟩]⟩,
   ⟨.face 60,[⟨112,5238,4,true,true,269⟩,⟨113,5239,6,false,false,60504⟩,⟨114,5240,6,true,true,60503⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 77 38) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame199 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61493,![1,2,3,4,5,0]⟩,⟨61743,![1,2,3,4,5,0]⟩,⟨61921,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62033,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62056,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61494,![1,2,3,4,5,0]⟩,⟨61744,![1,2,3,4,5,0]⟩,⟨61922,![1,2,3,4,5,0]⟩,⟨62499,![1,2,3,4,5,0]⟩,⟨62034,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62055,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame199_checked : validFrame frame199 = true := by decide +kernel

def groups205 : List Group :=
  [⟨.face 55,[⟨864,7207,6,false,false,62056⟩]⟩,
   ⟨.face 61,[⟨865,7210,6,false,false,62056⟩]⟩]

theorem match205 : passed cols frame199 groups205 = true := by decide +kernel

theorem cover205 : Covers (List.range' 864 2) :=
  (batch columns_checked frame199_checked match205).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover44, ``cover205] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumPacked1952_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1952

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62084,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60548,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60547,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 2,[⟨7,4958,5,true,false,62057⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 7 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def groups54 : List Group :=
  [⟨.face 8,[⟨207,5448,5,false,false,54⟩]⟩,
   ⟨.face 25,[⟨208,5451,6,true,true,60547⟩]⟩,
   ⟨.face 26,[⟨209,5452,5,false,false,162⟩,⟨210,5453,5,true,false,546⟩,⟨211,5454,6,true,true,60547⟩]⟩,
   ⟨.face 30,[⟨212,5459,5,false,false,186⟩,⟨213,5460,6,true,true,60547⟩]⟩,
   ⟨.face 48,[⟨214,5463,5,true,false,486⟩,⟨215,5464,6,true,true,60547⟩]⟩,
   ⟨.face 57,[⟨216,5467,6,true,true,60547⟩]⟩,
   ⟨.face 59,[⟨217,5470,6,true,true,60547⟩]⟩,
   ⟨.face 60,[⟨218,5473,6,true,true,60547⟩]⟩,
   ⟨.face 62,[⟨219,5476,6,true,true,60547⟩]⟩]

theorem match54 : passed cols frame4 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 207 13) :=
  (batch columns_checked frame4_checked match54).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60554,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60571,![0,1,2,3,5,4]⟩,⟨60573,![0,1,2,3,5,4]⟩,⟨60575,![0,1,2,3,5,4]⟩,⟨60577,![0,1,2,3,5,4]⟩,⟨60579,![0,1,2,3,5,4]⟩,⟨60581,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60553,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60572,![0,1,2,3,5,4]⟩,⟨60574,![0,1,2,3,5,4]⟩,⟨60576,![0,1,2,3,5,4]⟩,⟨60578,![0,1,2,3,5,4]⟩,⟨60580,![0,1,2,3,5,4]⟩,⟨60582,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 4,[⟨8,4961,4,true,true,60554⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 8 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,3,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60507,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60558,![0,1,2,4,5,3]⟩,⟨60576,![0,1,2,4,5,3]⟩,⟨60586,![0,1,2,4,5,3]⟩,⟨60600,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60607,![0,1,2,3,5,4]⟩,⟨60609,![0,1,2,3,5,4]⟩,⟨60611,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60508,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60557,![0,1,2,4,5,3]⟩,⟨60575,![0,1,2,4,5,3]⟩,⟨60585,![0,1,2,4,5,3]⟩,⟨60599,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60608,![0,1,2,3,5,4]⟩,⟨60610,![0,1,2,3,5,4]⟩,⟨60612,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 5,[⟨9,4966,5,true,true,60576⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 9 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60570,![0,1,2,4,5,3]⟩,⟨60582,![0,1,2,4,5,3]⟩,⟨60598,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨60612,![0,1,2,4,5,3]⟩,⟨60618,![0,1,2,4,5,3]⟩,⟨60620,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60569,![0,1,2,4,5,3]⟩,⟨60581,![0,1,2,4,5,3]⟩,⟨60597,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨60611,![0,1,2,4,5,3]⟩,⟨60617,![0,1,2,4,5,3]⟩,⟨60619,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 2,[⟨10,4969,2,false,false,60514⟩]⟩,
   ⟨.column 4,[⟨11,4974,4,true,true,60570⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 10 2) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,3,4,5]⟩,⟨60706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62115,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 5,[⟨12,4977,6,false,false,62158⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 12 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62158,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62119,![0,1,3,4,5,2]⟩,⟨62132,![0,1,3,4,5,2]⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62159,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 2,[⟨13,4980,6,false,false,62158⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 13 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60720,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62134,![0,1,3,4,5,2]⟩,⟨62146,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62158,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60719,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 1,[⟨14,4983,6,true,true,62158⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 14 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def groups78 : List Group :=
  [⟨.face 36,[⟨368,5943,3,false,false,220⟩,⟨369,5944,6,true,true,60719⟩]⟩,
   ⟨.face 48,[⟨370,5947,3,false,false,292⟩]⟩,
   ⟨.face 54,[⟨371,5951,6,true,true,60719⟩]⟩,
   ⟨.face 56,[⟨372,5954,3,false,false,292⟩]⟩,
   ⟨.face 58,[⟨373,5959,3,false,false,304⟩]⟩]

theorem match78 : passed cols frame10 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 368 6) :=
  (batch columns_checked frame10_checked match78).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60545,![0,1,3,4,5,2]⟩,⟨60611,![0,1,3,4,5,2]⟩,⟨60643,![0,1,3,4,5,2]⟩,⟨60673,![0,1,3,4,5,2]⟩,⟨60693,![0,1,3,4,5,2]⟩,⟨60707,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60718,![0,1,2,4,5,3]⟩,⟨60720,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60546,![0,1,3,4,5,2]⟩,⟨60612,![0,1,3,4,5,2]⟩,⟨60644,![0,1,3,4,5,2]⟩,⟨60674,![0,1,3,4,5,2]⟩,⟨60694,![0,1,3,4,5,2]⟩,⟨60708,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60717,![0,1,2,4,5,3]⟩,⟨60719,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 4,[⟨15,4988,4,false,false,60644⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 15 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,1,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60549,![0,1,3,4,5,2]⟩,⟨60617,![0,1,3,4,5,2]⟩,⟨60649,![0,1,3,4,5,2]⟩,⟨60677,![0,1,3,4,5,2]⟩,⟨60699,![0,1,3,4,5,2]⟩,⟨60711,![0,1,3,4,5,2]⟩,⟨60717,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60722,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60550,![0,1,3,4,5,2]⟩,⟨60618,![0,1,3,4,5,2]⟩,⟨60650,![0,1,3,4,5,2]⟩,⟨60678,![0,1,3,4,5,2]⟩,⟨60700,![0,1,3,4,5,2]⟩,⟨60712,![0,1,3,4,5,2]⟩,⟨60718,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60721,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 2,[⟨16,4991,2,false,false,60550⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 16 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,2,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60723,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,3,5,4]⟩,⟨60779,![0,1,2,3,5,4]⟩,⟨60781,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60783,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60724,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60778,![0,1,2,3,5,4]⟩,⟨60780,![0,1,2,3,5,4]⟩,⟨60782,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60784,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 3,[⟨17,4994,6,false,false,60781⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 17 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62080,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60844,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62184,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62210,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62224,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60843,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 4,[⟨18,4997,6,false,false,62225⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 18 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62083,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60850,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,2,4,5,3]⟩,⟨62226,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60849,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 2,[⟨19,5000,6,true,true,62225⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 19 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60554,![0,2,3,4,5,1]⟩,⟨60724,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,5,4]⟩,⟨60875,![0,1,2,3,5,4]⟩,⟨60877,![0,1,2,3,5,4]⟩,⟨60879,![0,1,2,3,5,4]⟩,⟨60881,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60553,![0,2,3,4,5,1]⟩,⟨60723,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60872,![0,1,2,3,5,4]⟩,⟨60876,![0,1,2,3,5,4]⟩,⟨60878,![0,1,2,3,5,4]⟩,⟨60880,![0,1,2,3,5,4]⟩,⟨60882,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 1,[⟨20,5003,1,true,true,60554⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 20 1) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,3,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60580,![0,2,3,4,5,1]⟩,⟨60744,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60879,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60926,![0,1,2,4,5,3]⟩,⟨60934,![0,1,2,4,5,3]⟩,⟨60944,![0,1,2,4,5,3]⟩,⟨60948,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60951,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60579,![0,2,3,4,5,1]⟩,⟨60743,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60880,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60925,![0,1,2,4,5,3]⟩,⟨60933,![0,1,2,4,5,3]⟩,⟨60943,![0,1,2,4,5,3]⟩,⟨60947,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60952,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 1,[⟨21,5006,1,false,false,60579⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 21 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,3,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60610,![0,2,3,4,5,1]⟩,⟨60768,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60905,![0,1,3,4,5,2]⟩,⟨60943,![0,1,3,4,5,2]⟩,⟨60975,![0,1,3,4,5,2]⟩,⟨60989,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61004,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61007,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60609,![0,2,3,4,5,1]⟩,⟨60767,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60906,![0,1,3,4,5,2]⟩,⟨60944,![0,1,3,4,5,2]⟩,⟨60976,![0,1,3,4,5,2]⟩,⟨60990,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61003,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61008,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 1,[⟨22,5009,1,true,true,60610⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 22 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,4,5,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60626,![0,2,3,4,5,1]⟩,⟨60782,![0,2,3,4,5,1]⟩,⟨60878,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61014,![0,1,2,4,5,3]⟩,⟨61022,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61027,![0,1,2,3,5,4]⟩,⟨61029,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60625,![0,2,3,4,5,1]⟩,⟨60781,![0,2,3,4,5,1]⟩,⟨60877,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61013,![0,1,2,4,5,3]⟩,⟨61021,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61028,![0,1,2,3,5,4]⟩,⟨61030,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 1,[⟨23,5012,1,true,true,60626⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 23 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,4,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60644,![0,2,3,4,5,1]⟩,⟨60798,![0,2,3,4,5,1]⟩,⟨60908,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61025,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61037,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61052,![0,1,2,4,5,3]⟩,⟨61054,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60643,![0,2,3,4,5,1]⟩,⟨60797,![0,2,3,4,5,1]⟩,⟨60907,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61026,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61038,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61051,![0,1,2,4,5,3]⟩,⟨61053,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 1,[⟨24,5015,1,true,true,60644⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 24 1) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,5,6,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60662,![0,2,3,4,5,1]⟩,⟨60812,![0,2,3,4,5,1]⟩,⟨60928,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61064,![0,1,2,4,5,3]⟩,⟨61072,![0,1,2,4,5,3]⟩,⟨61076,![0,1,2,4,5,3]⟩,⟨61078,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60661,![0,2,3,4,5,1]⟩,⟨60811,![0,2,3,4,5,1]⟩,⟨60927,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61063,![0,1,2,4,5,3]⟩,⟨61071,![0,1,2,4,5,3]⟩,⟨61075,![0,1,2,4,5,3]⟩,⟨61077,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 1,[⟨25,5018,6,false,false,61064⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 25 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,5,9,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60676,![0,2,3,4,5,1]⟩,⟨60826,![0,2,3,4,5,1]⟩,⟨60948,![0,2,3,4,5,1]⟩,⟨61028,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61073,![0,1,3,4,5,2]⟩,⟨61085,![0,1,3,4,5,2]⟩,⟨61093,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60675,![0,2,3,4,5,1]⟩,⟨60825,![0,2,3,4,5,1]⟩,⟨60947,![0,2,3,4,5,1]⟩,⟨61027,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61074,![0,1,3,4,5,2]⟩,⟨61086,![0,1,3,4,5,2]⟩,⟨61094,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61100,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 1,[⟨26,5021,1,true,true,60676⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 26 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,6,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60688,![0,2,3,4,5,1]⟩,⟨60838,![0,2,3,4,5,1]⟩,⟨60966,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61064,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,4,5,3]⟩,⟨61112,![0,1,2,4,5,3]⟩,⟨61114,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60687,![0,2,3,4,5,1]⟩,⟨60837,![0,2,3,4,5,1]⟩,⟨60965,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61063,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,2,4,5,3]⟩,⟨61111,![0,1,2,4,5,3]⟩,⟨61113,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 3,[⟨27,5028,6,false,false,61112⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 27 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,7,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60708,![0,2,3,4,5,1]⟩,⟨60856,![0,2,3,4,5,1]⟩,⟨60992,![0,2,3,4,5,1]⟩,⟨61038,![0,2,3,4,5,1]⟩,⟨61084,![0,2,3,4,5,1]⟩,⟨61106,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,2,4,5,3]⟩,⟨61130,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60707,![0,2,3,4,5,1]⟩,⟨60855,![0,2,3,4,5,1]⟩,⟨60991,![0,2,3,4,5,1]⟩,⟨61037,![0,2,3,4,5,1]⟩,⟨61083,![0,2,3,4,5,1]⟩,⟨61105,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,2,4,5,3]⟩,⟨61129,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 4,[⟨28,5033,4,false,false,61037⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 28 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![0,8,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60720,![0,2,3,4,5,1]⟩,⟨60868,![0,2,3,4,5,1]⟩,⟨61008,![0,2,3,4,5,1]⟩,⟨61054,![0,2,3,4,5,1]⟩,⟨61098,![0,2,3,4,5,1]⟩,⟨61122,![0,2,3,4,5,1]⟩,⟨61130,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61133,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60719,![0,2,3,4,5,1]⟩,⟨60867,![0,2,3,4,5,1]⟩,⟨61007,![0,2,3,4,5,1]⟩,⟨61053,![0,2,3,4,5,1]⟩,⟨61097,![0,2,3,4,5,1]⟩,⟨61121,![0,2,3,4,5,1]⟩,⟨61129,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61134,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 1,[⟨29,5036,1,false,false,60719⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 29 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨61164,![0,1,2,4,5,3]⟩,⟨61170,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61176,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62291,![0,1,2,4,5,3]⟩,⟨61149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,2,4,5,3]⟩,⟨61169,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61175,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 2,[⟨30,5038,5,true,false,72701⟩]⟩,
   ⟨.column 3,[⟨31,5041,6,false,false,61170⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 30 2) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def groups138 : List Group :=
  [⟨.face 33,[⟨655,6676,6,false,false,61176⟩]⟩,
   ⟨.face 50,[⟨656,6677,6,false,false,61176⟩]⟩,
   ⟨.face 52,[⟨657,6680,0,false,true,697⟩]⟩]

theorem match138 : passed cols frame26 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 655 3) :=
  (batch columns_checked frame26_checked match138).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,4,11,12],
   fun i b => (if b then ![⟨60523,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61145,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61184,![0,1,2,4,5,3]⟩,⟨61192,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61198,![0,1,2,4,5,3]⟩,⟨61202,![0,1,2,4,5,3]⟩,⟨61204,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60524,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61146,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61183,![0,1,2,4,5,3]⟩,⟨61191,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61197,![0,1,2,4,5,3]⟩,⟨61201,![0,1,2,4,5,3]⟩,⟨61203,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 2,[⟨32,5044,6,true,true,61197⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 32 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,2,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,3,4,5,2]⟩,⟨62307,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61232,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61238,![0,1,2,3,4,5]⟩]
        else ![⟨62086,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61231,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61237,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 3,[⟨33,5045,3,false,false,61164⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 33 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61169,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61211,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61231,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61240,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61170,![0,1,3,4,5,2]⟩,⟨62308,![0,1,3,4,5,2]⟩,⟨61212,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61232,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61239,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 2,[⟨34,5049,5,true,false,73501⟩,⟨35,5050,6,true,true,61232⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 34 2) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def groups147 : List Group :=
  [⟨.face 16,[⟨688,6757,0,true,true,97⟩]⟩,
   ⟨.face 48,[⟨689,6759,3,true,true,281438⟩]⟩,
   ⟨.face 58,[⟨690,6760,0,true,true,349⟩,⟨691,6761,6,false,false,61240⟩,⟨692,6762,6,true,true,61239⟩]⟩,
   ⟨.face 62,[⟨693,6765,0,true,true,373⟩]⟩,
   ⟨.face 63,[⟨694,6769,0,true,true,373⟩,⟨695,6770,2,true,true,281498⟩]⟩]

theorem match147 : passed cols frame29 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 688 8) :=
  (batch columns_checked frame29_checked match147).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,2,10,11,12],
   fun i b => (if b then ![⟨60551,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61175,![0,1,3,4,5,2]⟩,⟨61203,![0,1,3,4,5,2]⟩,⟨61217,![0,1,3,4,5,2]⟩,⟨61229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61237,![0,1,3,4,5,2]⟩,⟨61239,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60552,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61176,![0,1,3,4,5,2]⟩,⟨61204,![0,1,3,4,5,2]⟩,⟨61218,![0,1,3,4,5,2]⟩,⟨61230,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61238,![0,1,3,4,5,2]⟩,⟨61240,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨36,5052,4,false,true,73587⟩]⟩,
   ⟨.column 4,[⟨37,5056,5,false,true,73603⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 36 2) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,3,5,10,11],
   fun i b => (if b then ![⟨62107,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61150,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62344,![0,1,2,4,5,3]⟩,⟨61302,![0,1,2,4,5,3]⟩,⟨61308,![0,1,2,4,5,3]⟩,⟨61314,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61320,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62324,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61301,![0,1,2,4,5,3]⟩,⟨61307,![0,1,2,4,5,3]⟩,⟨61313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61319,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 3,[⟨38,5059,6,false,false,61314⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 38 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61164,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62338,![0,1,3,4,5,2]⟩,⟨61307,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61343,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61358,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61364,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61163,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61308,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨61344,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61363,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 3,[⟨39,5064,6,true,true,61357⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 39 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def groups157 : List Group :=
  [⟨.face 36,[⟨716,6837,6,true,true,61363⟩]⟩,
   ⟨.face 49,[⟨717,6840,0,false,false,289⟩]⟩,
   ⟨.face 55,[⟨718,6843,0,false,false,325⟩]⟩]

theorem match157 : passed cols frame32 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 716 3) :=
  (batch columns_checked frame32_checked match157).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,3,9,10,11],
   fun i b => (if b then ![⟨60613,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61170,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61283,![0,1,3,4,5,2]⟩,⟨61313,![0,1,3,4,5,2]⟩,⟨61335,![0,1,3,4,5,2]⟩,⟨61349,![0,1,3,4,5,2]⟩,⟨61357,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61366,![0,1,2,3,4,5]⟩]
        else ![⟨60614,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61169,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61284,![0,1,3,4,5,2]⟩,⟨61314,![0,1,3,4,5,2]⟩,⟨61336,![0,1,3,4,5,2]⟩,⟨61350,![0,1,3,4,5,2]⟩,⟨61358,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61365,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 2,[⟨40,5067,6,false,false,61357⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 40 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![1,3,10,11,12],
   fun i b => (if b then ![⟨60619,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61176,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61289,![0,1,3,4,5,2]⟩,⟨61319,![0,1,3,4,5,2]⟩,⟨61341,![0,1,3,4,5,2]⟩,⟨61355,![0,1,3,4,5,2]⟩,⟨61363,![0,1,3,4,5,2]⟩,⟨61365,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60620,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61175,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61290,![0,1,3,4,5,2]⟩,⟨61320,![0,1,3,4,5,2]⟩,⟨61342,![0,1,3,4,5,2]⟩,⟨61356,![0,1,3,4,5,2]⟩,⟨61364,![0,1,3,4,5,2]⟩,⟨61366,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 0,[⟨41,5070,0,false,false,60620⟩]⟩,
   ⟨.column 4,[⟨42,5077,4,false,false,61290⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 41 2) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![1,4,5,11,12],
   fun i b => (if b then ![⟨60629,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61184,![0,2,3,4,5,1]⟩,⟨61252,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61376,![0,1,2,4,5,3]⟩,⟨61382,![0,1,2,4,5,3]⟩,⟨61388,![0,1,2,4,5,3]⟩,⟨61392,![0,1,2,4,5,3]⟩,⟨61394,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60630,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61183,![0,2,3,4,5,1]⟩,⟨61251,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61375,![0,1,2,4,5,3]⟩,⟨61381,![0,1,2,4,5,3]⟩,⟨61387,![0,1,2,4,5,3]⟩,⟨61391,![0,1,2,4,5,3]⟩,⟨61393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 2,[⟨43,5078,6,false,false,61388⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 43 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,4,8,11,12],
   fun i b => (if b then ![⟨60643,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61198,![0,2,3,4,5,1]⟩,⟨61282,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61387,![0,1,3,4,5,2]⟩,⟨61407,![0,1,3,4,5,2]⟩,⟨61421,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61432,![0,1,2,4,5,3]⟩,⟨61434,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60644,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61197,![0,2,3,4,5,1]⟩,⟨61281,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61388,![0,1,3,4,5,2]⟩,⟨61408,![0,1,3,4,5,2]⟩,⟨61422,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61431,![0,1,2,4,5,3]⟩,⟨61433,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 3,[⟨44,5083,3,true,true,61282⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 44 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![1,5,10,11,12],
   fun i b => (if b then ![⟨60679,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61218,![0,2,3,4,5,1]⟩,⟨61320,![0,2,3,4,5,1]⟩,⟨61394,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61453,![0,1,3,4,5,2]⟩,⟨61461,![0,1,3,4,5,2]⟩,⟨61469,![0,1,3,4,5,2]⟩,⟨61471,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60680,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61217,![0,2,3,4,5,1]⟩,⟨61319,![0,2,3,4,5,1]⟩,⟨61393,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61454,![0,1,3,4,5,2]⟩,⟨61462,![0,1,3,4,5,2]⟩,⟨61470,![0,1,3,4,5,2]⟩,⟨61472,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 3,[⟨45,5086,3,true,true,61320⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 45 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![1,9,10,11,12],
   fun i b => (if b then ![⟨60721,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61240,![0,2,3,4,5,1]⟩,⟨61366,![0,2,3,4,5,1]⟩,⟨61436,![0,2,3,4,5,1]⟩,⟨61472,![0,2,3,4,5,1]⟩,⟨61492,![0,2,3,4,5,1]⟩,⟨61502,![0,2,3,4,5,1]⟩,⟨61504,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60722,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61239,![0,2,3,4,5,1]⟩,⟨61365,![0,2,3,4,5,1]⟩,⟨61435,![0,2,3,4,5,1]⟩,⟨61471,![0,2,3,4,5,1]⟩,⟨61491,![0,2,3,4,5,1]⟩,⟨61501,![0,2,3,4,5,1]⟩,⟨61503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 2,[⟨46,5088,5,true,false,78553⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 46 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![2,6,7,11,12],
   fun i b => (if b then ![⟨60837,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,2,3,4,5,1]⟩,⟨61654,![0,2,3,4,5,1]⟩,⟨61692,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61728,![0,1,2,4,5,3]⟩,⟨61732,![0,1,2,4,5,3]⟩,⟨61734,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60838,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61583,![0,2,3,4,5,1]⟩,⟨61653,![0,2,3,4,5,1]⟩,⟨61691,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61727,![0,1,2,4,5,3]⟩,⟨61731,![0,1,2,4,5,3]⟩,⟨61733,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 0,[⟨47,5091,0,false,false,60838⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 47 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![2,6,9,11,12],
   fun i b => (if b then ![⟨60847,![1,2,3,4,5,0]⟩,⟨61227,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61594,![0,2,3,4,5,1]⟩,⟨61664,![0,2,3,4,5,1]⟩,⟨61702,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61731,![0,1,3,4,5,2]⟩,⟨61737,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61742,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60848,![1,2,3,4,5,0]⟩,⟨61228,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61593,![0,2,3,4,5,1]⟩,⟨61663,![0,2,3,4,5,1]⟩,⟨61701,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61732,![0,1,3,4,5,2]⟩,⟨61738,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61741,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 1,[⟨48,5092,1,false,false,61228⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 48 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover54, ``cover5, ``cover6, ``cover7, ``cover8, ``cover9, ``cover10, ``cover78, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover20, ``cover21, ``cover22, ``cover23, ``cover24, ``cover25, ``cover26, ``cover138, ``cover27, ``cover28, ``cover29, ``cover147, ``cover30, ``cover31, ``cover32, ``cover157, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37, ``cover38, ``cover39, ``cover40] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame41 : Frame :=
  ⟨![3,4,6,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨61255,![1,2,3,4,5,0]⟩,⟨61519,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61759,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61792,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61809,![0,1,2,3,5,4]⟩,⟨61813,![0,1,2,3,5,4]⟩,⟨61815,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨61256,![1,2,3,4,5,0]⟩,⟨61520,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61760,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61791,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61810,![0,1,2,3,5,4]⟩,⟨61814,![0,1,2,3,5,4]⟩,⟨61816,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 1,[⟨49,5095,1,false,false,61256⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 49 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![7,8,10,11,12],
   fun i b => (if b then ![⟨61129,![1,2,3,4,5,0]⟩,⟨61499,![1,2,3,4,5,0]⟩,⟨61749,![1,2,3,4,5,0]⟩,⟨61927,![1,2,3,4,5,0]⟩,⟨62005,![1,2,3,4,5,0]⟩,⟨62039,![1,2,3,4,5,0]⟩,⟨62049,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62055,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61130,![1,2,3,4,5,0]⟩,⟨61500,![1,2,3,4,5,0]⟩,⟨61750,![1,2,3,4,5,0]⟩,⟨61928,![1,2,3,4,5,0]⟩,⟨62006,![1,2,3,4,5,0]⟩,⟨62040,![1,2,3,4,5,0]⟩,⟨62050,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62056,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 0,[⟨50,5098,6,false,false,62049⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 50 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62064,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62066,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 0,[⟨116,5246,5,false,false,6⟩]⟩,
   ⟨.face 2,[⟨117,5248,4,false,false,93992⟩]⟩,
   ⟨.face 18,[⟨118,5249,5,false,false,114⟩,⟨119,5250,6,true,true,60511⟩]⟩,
   ⟨.face 20,[⟨120,5253,6,true,true,60511⟩]⟩,
   ⟨.face 22,[⟨121,5256,6,true,true,60511⟩]⟩,
   ⟨.face 26,[⟨122,5259,6,true,true,60511⟩]⟩,
   ⟨.face 49,[⟨123,5262,6,true,true,60511⟩]⟩,
   ⟨.face 51,[⟨124,5265,6,true,true,60511⟩]⟩,
   ⟨.face 52,[⟨125,5268,6,true,true,60511⟩]⟩,
   ⟨.face 54,[⟨126,5271,6,true,true,60511⟩]⟩,
   ⟨.face 56,[⟨127,5274,5,false,false,150⟩]⟩,
   ⟨.face 58,[⟨128,5277,5,false,false,162⟩]⟩]

theorem match46 : passed cols frame45 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 116 13) :=
  (batch columns_checked frame45_checked match46).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,3,5,4]⟩,⟨62065,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 34,[⟨129,5278,4,false,true,593⟩,⟨130,5279,4,true,true,209⟩,⟨131,5280,6,false,false,60514⟩]⟩,
   ⟨.face 38,[⟨132,5283,4,true,true,233⟩,⟨133,5284,6,true,true,60513⟩]⟩,
   ⟨.face 40,[⟨134,5289,4,true,true,245⟩,⟨135,5290,6,false,false,60514⟩]⟩,
   ⟨.face 42,[⟨136,5293,6,false,false,60514⟩]⟩,
   ⟨.face 49,[⟨137,5296,4,true,true,203⟩]⟩,
   ⟨.face 51,[⟨138,5299,6,false,false,60514⟩]⟩,
   ⟨.face 52,[⟨139,5302,6,false,false,60514⟩]⟩,
   ⟨.face 53,[⟨140,5307,6,false,false,60514⟩]⟩,
   ⟨.face 54,[⟨141,5310,4,true,true,233⟩]⟩]

theorem match47 : passed cols frame46 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 129 13) :=
  (batch columns_checked frame46_checked match47).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,3,4,5]⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.face 1,[⟨142,5311,3,false,false,10⟩,⟨143,5312,6,true,true,60515⟩]⟩,
   ⟨.face 2,[⟨144,5313,3,false,false,16⟩]⟩,
   ⟨.face 3,[⟨145,5314,3,false,false,22⟩]⟩,
   ⟨.face 4,[⟨146,5315,3,false,false,28⟩,⟨147,5316,6,true,true,60515⟩]⟩,
   ⟨.face 5,[⟨148,5317,3,false,false,34⟩,⟨149,5318,6,true,true,60515⟩]⟩,
   ⟨.face 6,[⟨150,5319,3,false,false,40⟩,⟨151,5320,6,true,true,60515⟩]⟩,
   ⟨.face 7,[⟨152,5321,3,false,false,46⟩,⟨153,5322,6,true,true,60515⟩]⟩,
   ⟨.face 16,[⟨154,5323,3,false,false,100⟩]⟩,
   ⟨.face 17,[⟨155,5324,3,false,false,106⟩,⟨156,5325,6,true,true,60515⟩]⟩,
   ⟨.face 18,[⟨157,5326,3,false,false,112⟩]⟩,
   ⟨.face 19,[⟨158,5327,3,false,false,118⟩]⟩,
   ⟨.face 20,[⟨159,5328,3,false,false,124⟩,⟨160,5329,6,true,true,60515⟩]⟩,
   ⟨.face 21,[⟨161,5330,3,false,false,130⟩,⟨162,5331,6,true,true,60515⟩]⟩,
   ⟨.face 22,[⟨163,5332,3,false,false,136⟩,⟨164,5333,6,true,true,60515⟩]⟩,
   ⟨.face 23,[⟨165,5334,3,false,false,142⟩,⟨166,5335,6,true,true,60515⟩]⟩,
   ⟨.face 36,[⟨167,5338,3,false,false,220⟩]⟩,
   ⟨.face 39,[⟨168,5341,3,false,false,238⟩]⟩,
   ⟨.face 42,[⟨169,5344,3,false,false,208⟩]⟩,
   ⟨.face 44,[⟨170,5347,3,false,false,220⟩]⟩,
   ⟨.face 46,[⟨171,5350,3,false,false,232⟩]⟩,
   ⟨.face 49,[⟨172,5352,5,false,true,95075⟩]⟩,
   ⟨.face 54,[⟨173,5355,3,false,false,328⟩]⟩,
   ⟨.face 55,[⟨174,5358,3,false,false,334⟩]⟩,
   ⟨.face 56,[⟨175,5361,6,true,true,60515⟩]⟩]

theorem match48 : passed cols frame47 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 142 34) :=
  (batch columns_checked frame47_checked match48).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62058,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62073,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 9,[⟨176,5362,5,true,true,60⟩]⟩,
   ⟨.face 10,[⟨177,5363,5,true,true,66⟩]⟩,
   ⟨.face 11,[⟨178,5364,5,true,true,72⟩]⟩,
   ⟨.face 13,[⟨179,5367,5,true,true,84⟩]⟩,
   ⟨.face 25,[⟨180,5370,6,false,false,60520⟩]⟩,
   ⟨.face 26,[⟨181,5373,5,true,true,162⟩]⟩,
   ⟨.face 35,[⟨182,5376,6,false,false,60520⟩]⟩,
   ⟨.face 58,[⟨183,5379,5,true,true,162⟩]⟩]

theorem match49 : passed cols frame48 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 176 8) :=
  (batch columns_checked frame48_checked match49).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62072,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62074,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60524,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62070,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 33,[⟨184,5380,6,true,true,60523⟩]⟩,
   ⟨.face 34,[⟨185,5381,3,false,false,208⟩]⟩,
   ⟨.face 35,[⟨186,5382,3,false,false,214⟩]⟩,
   ⟨.face 36,[⟨187,5385,6,true,true,60523⟩]⟩,
   ⟨.face 37,[⟨188,5388,6,true,true,60523⟩]⟩,
   ⟨.face 38,[⟨189,5391,6,true,true,60523⟩]⟩,
   ⟨.face 39,[⟨190,5394,6,true,true,60523⟩]⟩,
   ⟨.face 44,[⟨191,5399,3,false,false,220⟩,⟨192,5400,6,true,true,60523⟩]⟩,
   ⟨.face 46,[⟨193,5403,3,false,false,232⟩]⟩,
   ⟨.face 50,[⟨194,5406,6,true,true,60523⟩]⟩,
   ⟨.face 52,[⟨195,5411,3,false,false,316⟩]⟩,
   ⟨.face 56,[⟨196,5414,6,true,true,60523⟩]⟩,
   ⟨.face 57,[⟨197,5417,6,true,true,60523⟩]⟩]

theorem match50 : passed cols frame49 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 184 14) :=
  (batch columns_checked frame49_checked match50).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62075,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62077,![0,1,2,3,4,5]⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 4,[⟨198,5418,6,true,true,60527⟩]⟩,
   ⟨.face 6,[⟨199,5419,4,false,false,41⟩]⟩,
   ⟨.face 14,[⟨200,5420,6,true,true,60527⟩]⟩,
   ⟨.face 29,[⟨201,5423,4,false,false,83⟩]⟩,
   ⟨.face 40,[⟨202,5426,6,true,true,60527⟩]⟩]

theorem match51 : passed cols frame50 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 198 5) :=
  (batch columns_checked frame50_checked match51).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,4,5,3]⟩,⟨62070,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62077,![0,1,2,3,5,4]⟩,⟨62078,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62076,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 36,[⟨203,5431,6,false,false,60532⟩]⟩,
   ⟨.face 38,[⟨204,5436,6,false,false,60532⟩]⟩,
   ⟨.face 58,[⟨205,5440,4,true,true,98022⟩]⟩]

theorem match52 : passed cols frame51 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 203 3) :=
  (batch columns_checked frame51_checked match52).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60546,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,2,4,5,3]⟩,⟨62072,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,3,5,4]⟩,⟨62086,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60545,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 56,[⟨206,5445,6,false,false,60546⟩]⟩]

theorem match53 : passed cols frame52 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 206 1) :=
  (batch columns_checked frame52_checked match53).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60550,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62077,![0,1,2,4,5,3]⟩,⟨62082,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 42,[⟨220,5477,4,true,true,257⟩,⟨221,5478,6,false,false,60550⟩]⟩,
   ⟨.face 44,[⟨222,5483,4,true,true,269⟩,⟨223,5484,6,false,false,60550⟩]⟩,
   ⟨.face 54,[⟨224,5489,4,true,true,233⟩]⟩,
   ⟨.face 60,[⟨225,5494,4,true,true,269⟩,⟨226,5495,6,false,false,60550⟩]⟩]

theorem match55 : passed cols frame53 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 220 7) :=
  (batch columns_checked frame53_checked match55).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62086,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60552,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62074,![0,1,2,4,5,3]⟩,⟨62078,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 38,[⟨227,5500,6,true,true,60551⟩]⟩,
   ⟨.face 42,[⟨228,5503,3,false,false,208⟩]⟩,
   ⟨.face 49,[⟨229,5506,6,true,true,60551⟩]⟩,
   ⟨.face 50,[⟨230,5507,3,false,false,304⟩,⟨231,5508,6,true,true,60551⟩]⟩,
   ⟨.face 52,[⟨232,5511,6,true,true,60551⟩]⟩,
   ⟨.face 54,[⟨233,5514,6,true,true,60551⟩]⟩,
   ⟨.face 57,[⟨234,5517,3,false,false,298⟩]⟩,
   ⟨.face 60,[⟨235,5520,6,true,true,60551⟩]⟩,
   ⟨.face 62,[⟨236,5523,6,true,true,60551⟩]⟩]

theorem match56 : passed cols frame54 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 227 10) :=
  (batch columns_checked frame54_checked match56).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62088,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62090,![0,1,2,3,4,5]⟩,⟨60554,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60553,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 1,[⟨237,5524,2,false,true,393⟩,⟨238,5525,2,true,true,9⟩,⟨239,5526,6,false,false,60554⟩]⟩,
   ⟨.face 2,[⟨240,5529,2,false,true,399⟩]⟩,
   ⟨.face 3,[⟨241,5532,2,false,true,405⟩]⟩,
   ⟨.face 16,[⟨242,5535,6,false,false,60554⟩]⟩,
   ⟨.face 20,[⟨243,5538,6,false,false,60554⟩]⟩,
   ⟨.face 36,[⟨244,5541,2,true,true,195⟩]⟩,
   ⟨.face 37,[⟨245,5544,2,true,true,201⟩,⟨246,5545,6,true,true,60553⟩]⟩,
   ⟨.face 38,[⟨247,5550,2,true,true,207⟩]⟩,
   ⟨.face 39,[⟨248,5555,2,true,true,213⟩]⟩,
   ⟨.face 44,[⟨249,5560,2,true,true,243⟩,⟨250,5561,6,true,true,60553⟩]⟩,
   ⟨.face 45,[⟨251,5566,2,true,true,249⟩,⟨252,5567,6,true,true,60553⟩]⟩,
   ⟨.face 46,[⟨253,5574,2,true,true,255⟩]⟩,
   ⟨.face 52,[⟨254,5579,2,true,true,291⟩]⟩]

theorem match57 : passed cols frame55 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 237 18) :=
  (batch columns_checked frame55_checked match57).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60558,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62095,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60557,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 0,[⟨255,5582,6,true,true,60557⟩]⟩,
   ⟨.face 5,[⟨256,5583,5,false,false,36⟩,⟨257,5584,5,true,false,420⟩,⟨258,5585,6,true,true,60557⟩]⟩,
   ⟨.face 7,[⟨259,5588,6,true,true,60557⟩]⟩,
   ⟨.face 12,[⟨260,5591,6,true,true,60557⟩]⟩,
   ⟨.face 13,[⟨261,5594,6,true,true,60557⟩]⟩,
   ⟨.face 38,[⟨262,5599,5,false,false,42⟩,⟨263,5600,6,false,false,60558⟩,⟨264,5601,6,true,true,60557⟩]⟩,
   ⟨.face 39,[⟨265,5606,5,false,false,48⟩,⟨266,5607,6,true,true,60557⟩]⟩,
   ⟨.face 41,[⟨267,5612,5,false,false,60⟩]⟩,
   ⟨.face 44,[⟨268,5615,5,false,false,78⟩]⟩,
   ⟨.face 45,[⟨269,5618,5,false,false,84⟩]⟩,
   ⟨.face 46,[⟨270,5623,5,false,false,90⟩]⟩]

theorem match58 : passed cols frame56 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 255 16) :=
  (batch columns_checked frame56_checked match58).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60561,![0,1,2,3,5,4]⟩,⟨60565,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60570,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60562,![0,1,2,3,5,4]⟩,⟨60566,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 4,[⟨271,5626,2,false,true,387⟩]⟩,
   ⟨.face 5,[⟨272,5629,6,false,false,60570⟩]⟩,
   ⟨.face 33,[⟨273,5630,2,false,true,585⟩,⟨274,5631,2,true,true,201⟩,⟨275,5632,6,false,false,60570⟩]⟩,
   ⟨.face 34,[⟨276,5635,2,false,true,591⟩]⟩,
   ⟨.face 35,[⟨277,5638,2,false,true,597⟩]⟩,
   ⟨.face 38,[⟨278,5641,2,true,true,207⟩,⟨279,5642,6,true,true,60569⟩]⟩]

theorem match59 : passed cols frame57 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 271 9) :=
  (batch columns_checked frame57_checked match59).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62104,![0,1,2,3,4,5]⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62098,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 0,[⟨280,5643,4,false,true,389⟩,⟨281,5644,4,true,true,5⟩]⟩,
   ⟨.face 2,[⟨282,5645,6,true,true,60575⟩]⟩,
   ⟨.face 6,[⟨283,5646,4,true,true,41⟩,⟨284,5647,6,false,false,60576⟩]⟩,
   ⟨.face 32,[⟨285,5650,6,false,false,60576⟩]⟩]

theorem match60 : passed cols frame58 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 280 6) :=
  (batch columns_checked frame58_checked match60).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62089,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62105,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62107,![0,1,2,3,4,5]⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 18,[⟨286,5653,2,true,false,495⟩]⟩,
   ⟨.face 26,[⟨287,5658,6,true,true,60579⟩]⟩,
   ⟨.face 38,[⟨288,5665,2,false,false,207⟩]⟩,
   ⟨.face 44,[⟨289,5672,2,false,false,243⟩]⟩,
   ⟨.face 46,[⟨290,5681,2,false,false,255⟩]⟩,
   ⟨.face 54,[⟨291,5686,2,false,false,303⟩]⟩,
   ⟨.face 56,[⟨292,5691,2,false,false,339⟩]⟩,
   ⟨.face 60,[⟨293,5696,2,false,false,339⟩,⟨294,5697,6,false,false,60580⟩]⟩]

theorem match61 : passed cols frame59 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 286 9) :=
  (batch columns_checked frame59_checked match61).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62107,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62101,![0,1,2,3,5,4]⟩,⟨62103,![0,1,2,3,5,4]⟩,⟨62104,![0,1,2,3,5,4]⟩,⟨62106,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 36,[⟨295,5702,6,false,false,60582⟩]⟩]

theorem match62 : passed cols frame60 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 295 1) :=
  (batch columns_checked frame60_checked match62).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover41, ``cover42, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61, ``cover62] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame61 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62096,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62115,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60610,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62113,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 28,[⟨296,5705,6,false,false,60610⟩]⟩,
   ⟨.face 38,[⟨297,5710,5,true,true,42⟩]⟩,
   ⟨.face 46,[⟨298,5717,5,true,true,90⟩]⟩,
   ⟨.face 56,[⟨299,5722,5,true,true,150⟩]⟩,
   ⟨.face 58,[⟨300,5729,5,true,true,162⟩]⟩]

theorem match63 : passed cols frame61 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 296 5) :=
  (batch columns_checked frame61_checked match63).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,2,4,5,3]⟩,⟨62114,![0,1,2,4,5,3]⟩,⟨62116,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62121,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 4,[⟨301,5732,4,false,false,29⟩]⟩,
   ⟨.face 20,[⟨302,5735,4,false,false,29⟩]⟩,
   ⟨.face 32,[⟨303,5738,4,false,false,197⟩]⟩,
   ⟨.face 37,[⟨304,5741,4,false,false,227⟩]⟩,
   ⟨.face 38,[⟨305,5744,4,false,false,233⟩]⟩,
   ⟨.face 44,[⟨306,5747,6,true,true,60611⟩]⟩,
   ⟨.face 48,[⟨307,5752,4,false,false,197⟩,⟨308,5753,6,true,true,60611⟩]⟩,
   ⟨.face 50,[⟨309,5758,4,false,false,209⟩]⟩,
   ⟨.face 54,[⟨310,5761,4,false,false,233⟩]⟩]

theorem match64 : passed cols frame62 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 301 10) :=
  (batch columns_checked frame62_checked match64).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60594,![0,1,2,4,5,3]⟩,⟨62119,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60614,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60565,![0,1,2,4,5,3]⟩,⟨62107,![0,1,2,4,5,3]⟩,⟨60593,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60613,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 20,[⟨311,5764,6,false,false,60620⟩]⟩,
   ⟨.face 50,[⟨312,5767,2,false,true,687⟩]⟩,
   ⟨.face 54,[⟨313,5770,2,true,true,303⟩]⟩]

theorem match65 : passed cols frame63 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 311 3) :=
  (batch columns_checked frame63_checked match65).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,4,5]⟩,⟨60626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 9,[⟨314,5771,6,false,false,60626⟩]⟩,
   ⟨.face 15,[⟨315,5774,6,true,true,60625⟩]⟩,
   ⟨.face 24,[⟨316,5777,6,false,false,60626⟩]⟩,
   ⟨.face 40,[⟨317,5780,2,false,true,627⟩]⟩,
   ⟨.face 44,[⟨318,5783,2,true,true,243⟩]⟩,
   ⟨.face 45,[⟨319,5786,2,true,true,249⟩]⟩,
   ⟨.face 46,[⟨320,5791,2,true,true,255⟩]⟩]

theorem match66 : passed cols frame64 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 314 7) :=
  (batch columns_checked frame64_checked match66).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60640,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60639,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 13,[⟨321,5792,6,true,true,60639⟩]⟩,
   ⟨.face 14,[⟨322,5795,6,true,true,60639⟩]⟩,
   ⟨.face 46,[⟨323,5798,5,false,false,90⟩]⟩]

theorem match67 : passed cols frame65 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 321 3) :=
  (batch columns_checked frame65_checked match67).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62072,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62124,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62129,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60644,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60643,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 5,[⟨324,5801,6,false,false,60644⟩]⟩,
   ⟨.face 37,[⟨325,5802,3,true,true,226⟩,⟨326,5803,6,false,false,60644⟩]⟩,
   ⟨.face 38,[⟨327,5806,6,false,false,60644⟩]⟩,
   ⟨.face 41,[⟨328,5809,3,true,true,202⟩]⟩,
   ⟨.face 46,[⟨329,5814,3,true,true,232⟩,⟨330,5815,6,false,false,60644⟩]⟩,
   ⟨.face 47,[⟨331,5818,6,false,false,60644⟩]⟩,
   ⟨.face 52,[⟨332,5821,3,true,true,316⟩]⟩,
   ⟨.face 53,[⟨333,5824,3,true,true,322⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 324 10) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60561,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62126,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60645,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60562,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨60646,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 13,[⟨334,5827,6,true,true,60649⟩]⟩,
   ⟨.face 41,[⟨335,5828,2,false,false,249⟩,⟨336,5829,6,true,true,60649⟩]⟩,
   ⟨.face 43,[⟨337,5832,2,false,false,261⟩]⟩,
   ⟨.face 46,[⟨338,5835,2,false,false,255⟩]⟩]

theorem match69 : passed cols frame67 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 334 5) :=
  (batch columns_checked frame67_checked match69).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,5,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60662,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62076,![0,1,3,4,5,2]⟩,⟨62101,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,2,3,5,4]⟩,⟨62138,![0,1,2,3,5,4]⟩,⟨62140,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60661,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 36,[⟨339,5840,6,false,false,60662⟩]⟩,
   ⟨.face 44,[⟨340,5845,6,false,false,60662⟩]⟩]

theorem match70 : passed cols frame68 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 339 2) :=
  (batch columns_checked frame68_checked match70).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62145,![0,1,2,3,4,5]⟩,⟨60670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 6,[⟨341,5846,6,false,false,60670⟩]⟩,
   ⟨.face 14,[⟨342,5847,6,false,false,60670⟩]⟩]

theorem match71 : passed cols frame69 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 341 2) :=
  (batch columns_checked frame69_checked match71).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,5,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60674,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62104,![0,1,3,4,5,2]⟩,⟨62124,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,5,4]⟩,⟨62146,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60673,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 56,[⟨343,5852,6,false,false,60674⟩]⟩]

theorem match72 : passed cols frame70 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 343 1) :=
  (batch columns_checked frame70_checked match72).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62125,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,4,5]⟩,⟨60676,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 14,[⟨344,5857,2,true,true,63⟩]⟩,
   ⟨.face 46,[⟨345,5864,2,true,true,255⟩]⟩,
   ⟨.face 60,[⟨346,5867,2,true,true,339⟩]⟩]

theorem match73 : passed cols frame71 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 344 3) :=
  (batch columns_checked frame71_checked match73).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62152,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60688,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62111,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62136,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60687,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 0,[⟨347,5872,6,true,true,60687⟩]⟩,
   ⟨.face 7,[⟨348,5879,6,true,true,60687⟩]⟩,
   ⟨.face 35,[⟨349,5882,6,true,true,60687⟩]⟩]

theorem match74 : passed cols frame72 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 347 3) :=
  (batch columns_checked frame72_checked match74).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62082,![0,1,3,4,5,2]⟩,⟨60589,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60695,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60700,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60590,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62140,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60696,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60699,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 40,[⟨350,5885,6,true,true,60699⟩]⟩,
   ⟨.face 41,[⟨351,5888,6,true,true,60699⟩]⟩,
   ⟨.face 56,[⟨352,5892,4,false,false,141776⟩]⟩]

theorem match75 : passed cols frame73 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 350 3) :=
  (batch columns_checked frame73_checked match75).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60716,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62084,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62133,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60715,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 30,[⟨353,5895,6,true,true,60715⟩]⟩,
   ⟨.face 52,[⟨354,5898,5,true,false,510⟩,⟨355,5899,6,true,true,60715⟩]⟩,
   ⟨.face 58,[⟨356,5904,5,false,false,162⟩]⟩,
   ⟨.face 62,[⟨357,5907,6,true,true,60715⟩]⟩]

theorem match76 : passed cols frame74 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 353 5) :=
  (batch columns_checked frame74_checked match76).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,3,4,5,2]⟩,⟨62154,![0,1,3,4,5,2]⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 28,[⟨358,5912,4,true,true,77⟩,⟨359,5913,6,false,false,60718⟩]⟩,
   ⟨.face 36,[⟨360,5916,6,false,false,60718⟩]⟩,
   ⟨.face 40,[⟨361,5919,4,true,true,245⟩]⟩,
   ⟨.face 45,[⟨362,5922,6,false,false,60718⟩]⟩,
   ⟨.face 46,[⟨363,5926,6,false,false,60718⟩]⟩,
   ⟨.face 52,[⟨364,5929,4,true,true,221⟩]⟩,
   ⟨.face 56,[⟨365,5932,6,false,false,60718⟩]⟩,
   ⟨.face 61,[⟨366,5935,6,false,false,60718⟩]⟩,
   ⟨.face 62,[⟨367,5938,6,false,false,60718⟩]⟩]

theorem match77 : passed cols frame75 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 358 10) :=
  (batch columns_checked frame75_checked match77).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60613,![0,1,3,4,5,2]⟩,⟨60645,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60695,![0,1,3,4,5,2]⟩,⟨62159,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60614,![0,1,3,4,5,2]⟩,⟨60646,![0,1,3,4,5,2]⟩,⟨62147,![0,1,3,4,5,2]⟩,⟨60696,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 24,[⟨374,5962,6,false,false,60722⟩]⟩,
   ⟨.face 28,[⟨375,5965,6,false,false,60722⟩]⟩,
   ⟨.face 57,[⟨376,5968,2,true,true,345⟩]⟩,
   ⟨.face 63,[⟨377,5974,0,true,true,149014⟩,⟨378,5975,2,true,true,357⟩]⟩]

theorem match79 : passed cols frame76 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 374 5) :=
  (batch columns_checked frame76_checked match79).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62160,![0,1,2,3,4,5]⟩,⟨62161,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 1,[⟨379,5976,1,false,false,8⟩]⟩,
   ⟨.face 16,[⟨380,5977,1,false,false,98⟩]⟩,
   ⟨.face 17,[⟨381,5978,1,false,false,104⟩]⟩,
   ⟨.face 32,[⟨382,5979,1,false,false,194⟩]⟩,
   ⟨.face 33,[⟨383,5980,1,false,false,200⟩]⟩,
   ⟨.face 36,[⟨384,5983,1,false,false,218⟩]⟩,
   ⟨.face 37,[⟨385,5986,1,false,false,224⟩]⟩,
   ⟨.face 40,[⟨386,5989,1,false,false,242⟩]⟩,
   ⟨.face 46,[⟨387,5994,1,false,false,266⟩]⟩,
   ⟨.face 47,[⟨388,5999,1,false,false,272⟩]⟩,
   ⟨.face 48,[⟨389,6000,1,false,false,290⟩]⟩,
   ⟨.face 49,[⟨390,6001,1,false,false,296⟩]⟩,
   ⟨.face 52,[⟨391,6004,1,false,false,314⟩]⟩,
   ⟨.face 53,[⟨392,6007,1,false,false,320⟩]⟩,
   ⟨.face 54,[⟨393,6010,1,false,false,314⟩]⟩,
   ⟨.face 62,[⟨394,6015,1,false,false,362⟩]⟩]

theorem match80 : passed cols frame77 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 379 16) :=
  (batch columns_checked frame77_checked match80).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60726,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62164,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60725,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 1,[⟨395,6016,6,false,false,60726⟩]⟩,
   ⟨.face 3,[⟨396,6017,6,false,false,60726⟩]⟩,
   ⟨.face 17,[⟨397,6020,6,false,false,60726⟩]⟩,
   ⟨.face 19,[⟨398,6023,6,false,false,60726⟩]⟩,
   ⟨.face 25,[⟨399,6028,6,false,false,60726⟩]⟩,
   ⟨.face 27,[⟨400,6033,6,false,false,60726⟩]⟩]

theorem match81 : passed cols frame78 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 395 6) :=
  (batch columns_checked frame78_checked match81).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60738,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62173,![0,1,2,3,4,5]⟩,⟨60737,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 4,[⟨401,6034,6,true,true,60737⟩]⟩,
   ⟨.face 6,[⟨402,6035,6,true,true,60737⟩]⟩]

theorem match82 : passed cols frame79 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 401 2) :=
  (batch columns_checked frame79_checked match82).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60764,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,4,5,3]⟩,⟨62181,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60763,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 32,[⟨403,6036,4,true,true,197⟩]⟩,
   ⟨.face 33,[⟨404,6039,6,false,false,60764⟩]⟩,
   ⟨.face 56,[⟨405,6042,6,false,false,60764⟩]⟩]

theorem match83 : passed cols frame80 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 403 3) :=
  (batch columns_checked frame80_checked match83).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62166,![0,1,2,4,5,3]⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62191,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62193,![0,1,2,3,4,5]⟩,⟨60768,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62066,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62183,![0,1,2,4,5,3]⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60767,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 16,[⟨406,6047,6,true,true,60767⟩]⟩]

theorem match84 : passed cols frame81 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 406 1) :=
  (batch columns_checked frame81_checked match84).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62198,![0,1,2,3,4,5]⟩,⟨60782,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62161,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60781,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 0,[⟨407,6050,1,false,false,2⟩]⟩,
   ⟨.face 9,[⟨408,6051,1,false,false,56⟩]⟩,
   ⟨.face 14,[⟨409,6054,6,true,true,60781⟩]⟩,
   ⟨.face 15,[⟨410,6057,6,true,true,60781⟩]⟩,
   ⟨.face 24,[⟨411,6058,1,false,false,146⟩,⟨412,6059,6,true,true,60781⟩]⟩,
   ⟨.face 25,[⟨413,6060,1,false,false,152⟩,⟨414,6061,6,true,true,60781⟩]⟩,
   ⟨.face 28,[⟨415,6064,6,true,true,60781⟩]⟩,
   ⟨.face 29,[⟨416,6067,6,true,true,60781⟩]⟩,
   ⟨.face 57,[⟨417,6070,6,true,true,60781⟩]⟩,
   ⟨.face 58,[⟨418,6073,6,true,true,60781⟩]⟩,
   ⟨.face 59,[⟨419,6076,6,true,true,60781⟩]⟩]

theorem match85 : passed cols frame82 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 407 13) :=
  (batch columns_checked frame82_checked match85).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60788,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62163,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62199,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60787,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 8,[⟨420,6077,5,true,true,54⟩]⟩,
   ⟨.face 9,[⟨421,6078,5,true,true,60⟩]⟩]

theorem match86 : passed cols frame83 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 420 2) :=
  (batch columns_checked frame83_checked match86).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62202,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62195,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 3,[⟨422,6081,6,true,true,60791⟩]⟩,
   ⟨.face 33,[⟨423,6082,3,false,false,202⟩,⟨424,6083,6,true,true,60791⟩]⟩,
   ⟨.face 35,[⟨425,6084,3,false,false,214⟩,⟨426,6085,6,true,true,60791⟩]⟩,
   ⟨.face 38,[⟨427,6088,6,true,true,60791⟩]⟩,
   ⟨.face 47,[⟨428,6091,6,true,true,60791⟩]⟩,
   ⟨.face 57,[⟨429,6094,6,true,true,60791⟩]⟩]

theorem match87 : passed cols frame84 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 422 8) :=
  (batch columns_checked frame84_checked match87).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62167,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62197,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60798,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62072,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62205,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60797,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 35,[⟨430,6099,6,true,true,60797⟩]⟩]

theorem match88 : passed cols frame85 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 430 1) :=
  (batch columns_checked frame85_checked match88).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover63, ``cover64, ``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumPacked1952_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1952

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame86 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62169,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62198,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62206,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 33,[⟨431,6102,6,false,false,60802⟩]⟩,
   ⟨.face 41,[⟨432,6103,1,true,true,248⟩,⟨433,6104,6,false,false,60802⟩]⟩,
   ⟨.face 44,[⟨434,6107,6,false,false,60802⟩]⟩,
   ⟨.face 46,[⟨435,6110,1,true,true,266⟩]⟩,
   ⟨.face 56,[⟨436,6113,6,false,false,60802⟩]⟩,
   ⟨.face 57,[⟨437,6116,6,false,false,60802⟩]⟩]

theorem match89 : passed cols frame86 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 431 7) :=
  (batch columns_checked frame86_checked match89).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,5,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62076,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62210,![0,1,2,3,5,4]⟩,⟨62211,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 0,[⟨438,6119,6,false,false,60812⟩]⟩]

theorem match90 : passed cols frame87 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 438 1) :=
  (batch columns_checked frame87_checked match90).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62207,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60814,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62212,![0,1,2,3,4,5]⟩,⟨60813,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 12,[⟨439,6120,6,true,true,60813⟩]⟩,
   ⟨.face 14,[⟨440,6121,6,true,true,60813⟩]⟩,
   ⟨.face 40,[⟨441,6124,6,true,true,60813⟩]⟩,
   ⟨.face 42,[⟨442,6127,6,true,true,60813⟩]⟩]

theorem match91 : passed cols frame88 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 439 4) :=
  (batch columns_checked frame88_checked match91).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62213,![0,1,2,3,4,5]⟩,⟨60815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 22,[⟨443,6128,6,false,false,60816⟩]⟩]

theorem match92 : passed cols frame89 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 443 1) :=
  (batch columns_checked frame89_checked match92).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩,⟨60826,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 25,[⟨444,6129,6,true,true,60825⟩]⟩,
   ⟨.face 29,[⟨445,6132,6,true,true,60825⟩]⟩,
   ⟨.face 44,[⟨446,6137,6,true,true,60825⟩]⟩]

theorem match93 : passed cols frame90 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 444 3) :=
  (batch columns_checked frame90_checked match93).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,2,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62181,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62208,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60838,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62222,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60837,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 0,[⟨447,6142,6,false,false,60838⟩]⟩,
   ⟨.face 7,[⟨448,6149,6,false,false,60838⟩]⟩]

theorem match94 : passed cols frame91 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 447 2) :=
  (batch columns_checked frame91_checked match94).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62188,![0,1,3,4,5,2]⟩,⟨62200,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,5,4]⟩,⟨62229,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60856,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60855,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 60,[⟨449,6154,6,true,true,60855⟩]⟩]

theorem match95 : passed cols frame92 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 449 1) :=
  (batch columns_checked frame92_checked match95).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60858,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62227,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60857,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 24,[⟨450,6155,5,false,true,534⟩,⟨451,6156,5,true,true,150⟩,⟨452,6157,6,false,false,60858⟩]⟩]

theorem match96 : passed cols frame93 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 450 3) :=
  (batch columns_checked frame93_checked match96).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62212,![0,1,3,4,5,2]⟩,⟨62221,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60860,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62190,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 40,[⟨453,6158,6,true,true,60859⟩]⟩,
   ⟨.face 46,[⟨454,6161,6,true,true,60859⟩]⟩]

theorem match97 : passed cols frame94 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 453 2) :=
  (batch columns_checked frame94_checked match97).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62202,![0,1,3,4,5,2]⟩,⟨62213,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60862,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62222,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62229,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60861,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 36,[⟨455,6166,6,false,false,60862⟩]⟩,
   ⟨.face 48,[⟨456,6167,3,true,true,292⟩,⟨457,6168,6,false,false,60862⟩]⟩,
   ⟨.face 51,[⟨458,6171,6,false,false,60862⟩]⟩,
   ⟨.face 54,[⟨459,6174,6,false,false,60862⟩]⟩]

theorem match98 : passed cols frame95 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 455 5) :=
  (batch columns_checked frame95_checked match98).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,2,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62086,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,3,4,5,2]⟩,⟨62229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60868,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62193,![0,1,3,4,5,2]⟩,⟨62205,![0,1,3,4,5,2]⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60867,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 48,[⟨460,6179,6,false,false,60868⟩]⟩]

theorem match99 : passed cols frame96 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 460 1) :=
  (batch columns_checked frame96_checked match99).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62230,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨62206,![0,1,3,4,5,2]⟩,⟨62217,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 44,[⟨461,6184,6,true,true,60869⟩]⟩,
   ⟨.face 59,[⟨462,6187,6,true,true,60869⟩]⟩,
   ⟨.face 60,[⟨463,6190,6,true,true,60869⟩]⟩]

theorem match100 : passed cols frame97 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 461 3) :=
  (batch columns_checked frame97_checked match100).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62087,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60872,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62231,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62233,![0,1,2,3,4,5]⟩,⟨60871,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 3,[⟨464,6191,6,true,true,60871⟩]⟩,
   ⟨.face 18,[⟨465,6194,6,true,true,60871⟩]⟩,
   ⟨.face 38,[⟨466,6199,2,false,false,207⟩,⟨467,6200,6,true,true,60871⟩]⟩,
   ⟨.face 39,[⟨468,6203,2,false,false,213⟩]⟩,
   ⟨.face 46,[⟨469,6208,2,false,false,255⟩]⟩]

theorem match101 : passed cols frame98 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 464 6) :=
  (batch columns_checked frame98_checked match101).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62160,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60874,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62235,![0,1,2,3,4,5]⟩,⟨60876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60873,![0,1,2,3,4,5]⟩,⟨62234,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 5,[⟨470,6209,1,true,true,32⟩,⟨471,6210,6,false,false,60876⟩]⟩,
   ⟨.face 20,[⟨472,6213,6,false,false,60876⟩]⟩,
   ⟨.face 21,[⟨473,6216,6,false,false,60876⟩]⟩,
   ⟨.face 36,[⟨474,6219,1,true,true,218⟩]⟩,
   ⟨.face 37,[⟨475,6222,1,true,true,224⟩]⟩,
   ⟨.face 38,[⟨476,6225,1,true,true,218⟩]⟩,
   ⟨.face 39,[⟨477,6228,1,true,true,224⟩]⟩,
   ⟨.face 52,[⟨478,6233,1,true,true,314⟩]⟩]

theorem match102 : passed cols frame99 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 470 9) :=
  (batch columns_checked frame99_checked match102).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62091,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62239,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60884,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62162,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60883,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 7,[⟨479,6234,5,false,false,48⟩,⟨480,6235,5,true,false,432⟩,⟨481,6236,6,true,true,60883⟩]⟩,
   ⟨.face 14,[⟨482,6239,6,true,true,60883⟩]⟩,
   ⟨.face 15,[⟨483,6242,6,true,true,60883⟩]⟩,
   ⟨.face 22,[⟨484,6245,5,true,false,522⟩,⟨485,6246,6,true,true,60883⟩]⟩,
   ⟨.face 35,[⟨486,6249,5,false,false,24⟩]⟩,
   ⟨.face 36,[⟨487,6254,5,false,false,30⟩,⟨488,6255,5,true,false,414⟩,⟨489,6256,6,true,true,60883⟩]⟩,
   ⟨.face 37,[⟨490,6259,6,true,true,60883⟩]⟩,
   ⟨.face 46,[⟨491,6262,5,false,false,90⟩]⟩,
   ⟨.face 54,[⟨492,6267,5,false,false,138⟩,⟨493,6268,6,true,true,60883⟩]⟩]

theorem match103 : passed cols frame100 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 479 15) :=
  (batch columns_checked frame100_checked match103).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60887,![0,1,2,3,5,4]⟩,⟨60891,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60896,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62094,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,1,2,3,5,4]⟩,⟨60892,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60895,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 35,[⟨494,6269,2,false,true,597⟩,⟨495,6270,6,false,false,60896⟩]⟩,
   ⟨.face 36,[⟨496,6273,2,false,true,579⟩]⟩]

theorem match104 : passed cols frame101 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 494 3) :=
  (batch columns_checked frame101_checked match104).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60899,![0,1,2,3,5,4]⟩,⟨60903,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60908,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62167,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60900,![0,1,2,3,5,4]⟩,⟨60904,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60907,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 5,[⟨497,6276,6,true,true,60907⟩]⟩,
   ⟨.face 7,[⟨498,6279,6,true,true,60907⟩]⟩,
   ⟨.face 33,[⟨499,6282,6,true,true,60907⟩]⟩,
   ⟨.face 37,[⟨500,6283,1,false,false,224⟩,⟨501,6284,1,true,false,608⟩,⟨502,6285,6,true,true,60907⟩]⟩]

theorem match105 : passed cols frame102 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 497 6) :=
  (batch columns_checked frame102_checked match105).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62248,![0,1,2,3,4,5]⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 0,[⟨503,6286,4,false,true,389⟩]⟩,
   ⟨.face 14,[⟨504,6287,4,true,true,89⟩]⟩,
   ⟨.face 42,[⟨505,6290,6,false,false,60930⟩]⟩]

theorem match106 : passed cols frame103 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 503 3) :=
  (batch columns_checked frame103_checked match106).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62102,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60934,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62232,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62249,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62251,![0,1,2,3,4,5]⟩,⟨60933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 26,[⟨506,6293,6,true,true,60933⟩]⟩,
   ⟨.face 30,[⟨507,6296,6,true,true,60933⟩]⟩]

theorem match107 : passed cols frame104 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 506 2) :=
  (batch columns_checked frame104_checked match107).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62174,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60937,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62252,![0,1,2,3,4,5]⟩,⟨60944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60938,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 23,[⟨508,6299,6,false,false,60944⟩]⟩]

theorem match108 : passed cols frame105 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 508 1) :=
  (batch columns_checked frame105_checked match108).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,3,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62111,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60957,![0,1,2,3,5,4]⟩,⟨60961,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62181,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,2,3,5,4]⟩,⟨60958,![0,1,2,3,5,4]⟩,⟨60962,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 6,[⟨509,6304,6,false,false,60966⟩]⟩,
   ⟨.face 32,[⟨510,6309,6,false,false,60966⟩]⟩,
   ⟨.face 34,[⟨511,6312,6,false,false,60966⟩]⟩]

theorem match109 : passed cols frame106 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 509 3) :=
  (batch columns_checked frame106_checked match109).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62115,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60990,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62239,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62257,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60989,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 6,[⟨512,6315,5,false,false,42⟩]⟩,
   ⟨.face 20,[⟨513,6318,6,true,true,60989⟩]⟩,
   ⟨.face 23,[⟨514,6320,0,false,true,216843⟩]⟩,
   ⟨.face 30,[⟨515,6323,6,true,true,60989⟩]⟩,
   ⟨.face 46,[⟨516,6328,5,false,false,90⟩]⟩,
   ⟨.face 48,[⟨517,6333,5,false,false,102⟩]⟩,
   ⟨.face 52,[⟨518,6336,6,true,true,60989⟩]⟩,
   ⟨.face 58,[⟨519,6341,5,false,false,162⟩]⟩,
   ⟨.face 62,[⟨520,6344,6,true,true,60989⟩]⟩]

theorem match110 : passed cols frame107 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 512 9) :=
  (batch columns_checked frame107_checked match110).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62116,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62188,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,3,4,5,2]⟩,⟨62256,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 22,[⟨521,6347,6,false,false,60992⟩]⟩,
   ⟨.face 39,[⟨522,6350,6,false,false,60992⟩]⟩,
   ⟨.face 44,[⟨523,6355,6,false,false,60992⟩]⟩,
   ⟨.face 55,[⟨524,6358,6,false,false,60992⟩]⟩,
   ⟨.face 62,[⟨525,6363,4,true,true,281⟩,⟨526,6364,6,false,false,60992⟩]⟩]

theorem match111 : passed cols frame108 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 521 6) :=
  (batch columns_checked frame108_checked match111).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62119,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60891,![0,1,3,4,5,2]⟩,⟨62251,![0,1,3,4,5,2]⟩,⟨60961,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60994,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61000,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60892,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60962,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨60993,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60999,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 52,[⟨527,6367,2,true,false,675⟩]⟩]

theorem match112 : passed cols frame109 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 527 1) :=
  (batch columns_checked frame109_checked match112).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62193,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60903,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60973,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61002,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61008,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60904,![0,1,3,4,5,2]⟩,⟨62252,![0,1,3,4,5,2]⟩,⟨60974,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61001,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61007,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 22,[⟨528,6370,6,false,false,61008⟩]⟩]

theorem match113 : passed cols frame110 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 528 1) :=
  (batch columns_checked frame110_checked match113).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,3,4,5]⟩,⟨61014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62122,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62231,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 9,[⟨529,6373,2,true,true,57⟩]⟩,
   ⟨.face 11,[⟨530,6374,2,true,true,69⟩,⟨531,6375,6,false,false,61014⟩]⟩,
   ⟨.face 26,[⟨532,6378,6,false,false,61014⟩]⟩,
   ⟨.face 43,[⟨533,6381,6,false,false,61014⟩]⟩,
   ⟨.face 46,[⟨534,6384,2,true,true,255⟩]⟩]

theorem match114 : passed cols frame111 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 529 6) :=
  (batch columns_checked frame111_checked match114).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,4,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60874,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,4,5]⟩,⟨61020,![0,1,2,3,4,5]⟩,⟨61022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62196,![0,2,3,4,5,1]⟩,⟨60873,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61019,![0,1,2,3,4,5]⟩,⟨61021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 28,[⟨535,6387,6,true,true,61021⟩]⟩,
   ⟨.face 29,[⟨536,6390,6,true,true,61021⟩]⟩]

theorem match115 : passed cols frame112 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 535 2) :=
  (batch columns_checked frame112_checked match115).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62199,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61034,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62128,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62238,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61033,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 11,[⟨537,6393,6,false,false,61034⟩]⟩,
   ⟨.face 12,[⟨538,6396,5,true,true,78⟩]⟩,
   ⟨.face 13,[⟨539,6399,5,true,true,84⟩]⟩,
   ⟨.face 15,[⟨540,6400,6,false,false,61034⟩]⟩,
   ⟨.face 43,[⟨541,6403,6,false,false,61034⟩]⟩,
   ⟨.face 62,[⟨542,6406,5,true,true,186⟩]⟩]

theorem match116 : passed cols frame113 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 537 6) :=
  (batch columns_checked frame113_checked match116).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame114 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62129,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62267,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61038,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62200,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62259,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61037,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 6,[⟨543,6409,6,true,true,61037⟩]⟩,
   ⟨.face 7,[⟨544,6412,6,true,true,61037⟩]⟩,
   ⟨.face 32,[⟨545,6417,3,false,false,196⟩]⟩,
   ⟨.face 33,[⟨546,6422,3,false,false,202⟩]⟩,
   ⟨.face 34,[⟨547,6425,3,false,false,208⟩]⟩,
   ⟨.face 35,[⟨548,6428,3,false,false,214⟩]⟩,
   ⟨.face 36,[⟨549,6433,3,false,false,220⟩,⟨550,6434,6,true,true,61037⟩]⟩,
   ⟨.face 37,[⟨551,6439,3,false,false,226⟩,⟨552,6440,6,true,true,61037⟩]⟩,
   ⟨.face 39,[⟨553,6441,3,false,false,238⟩,⟨554,6442,6,true,true,61037⟩]⟩,
   ⟨.face 42,[⟨555,6445,3,false,false,208⟩]⟩,
   ⟨.face 44,[⟨556,6450,3,false,false,220⟩,⟨557,6451,6,true,true,61037⟩]⟩,
   ⟨.face 54,[⟨558,6456,3,false,false,328⟩,⟨559,6457,6,true,true,61037⟩]⟩,
   ⟨.face 55,[⟨560,6460,3,false,false,334⟩]⟩,
   ⟨.face 62,[⟨561,6463,3,false,false,328⟩]⟩]

theorem match117 : passed cols frame114 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 543 19) :=
  (batch columns_checked frame114_checked match117).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60888,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61039,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61044,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62131,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60887,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62261,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61040,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61043,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 40,[⟨562,6466,2,true,true,243⟩]⟩,
   ⟨.face 41,[⟨563,6469,2,true,true,249⟩]⟩,
   ⟨.face 43,[⟨564,6470,2,true,true,261⟩,⟨565,6471,6,false,false,61044⟩]⟩]

theorem match118 : passed cols frame115 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 562 4) :=
  (batch columns_checked frame115_checked match118).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60900,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61019,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61047,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61052,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62204,![0,2,3,4,5,1]⟩,⟨60899,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61020,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61048,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 45,[⟨566,6472,1,false,false,272⟩,⟨567,6473,6,true,true,61051⟩]⟩]

theorem match119 : passed cols frame116 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 566 2) :=
  (batch columns_checked frame116_checked match119).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61080,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62276,![0,1,2,3,4,5]⟩,⟨61079,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 12,[⟨568,6474,4,true,false,461⟩]⟩,
   ⟨.face 22,[⟨569,6475,6,true,true,61079⟩]⟩,
   ⟨.face 26,[⟨570,6476,6,true,true,61079⟩]⟩,
   ⟨.face 28,[⟨571,6477,6,true,true,61079⟩]⟩,
   ⟨.face 40,[⟨572,6480,6,true,true,61079⟩]⟩]

theorem match120 : passed cols frame117 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 568 5) :=
  (batch columns_checked frame117_checked match120).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61082,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62277,![0,1,2,3,4,5]⟩,⟨61081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 0,[⟨573,6481,3,true,true,4⟩]⟩,
   ⟨.face 16,[⟨574,6482,6,false,false,61082⟩]⟩,
   ⟨.face 23,[⟨575,6483,3,true,true,142⟩]⟩]

theorem match121 : passed cols frame118 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 573 3) :=
  (batch columns_checked frame118_checked match121).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![0,5,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,2,3,4,5,1]⟩,⟨62259,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62276,![0,1,2,3,5,4]⟩,⟨62277,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 60,[⟨576,6488,6,true,true,61083⟩]⟩]

theorem match122 : passed cols frame119 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 576 1) :=
  (batch columns_checked frame119_checked match122).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62142,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62249,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61086,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62260,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,4,5]⟩,⟨61085,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 62,[⟨577,6491,6,true,true,61085⟩]⟩]

theorem match123 : passed cols frame120 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 577 1) :=
  (batch columns_checked frame120_checked match123).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62214,![0,2,3,4,5,1]⟩,⟨60938,![0,2,3,4,5,1]⟩,⟨62263,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61092,![0,1,2,3,4,5]⟩,⟨61094,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60937,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61091,![0,1,2,3,4,5]⟩,⟨61093,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 31,[⟨578,6494,6,false,false,61094⟩]⟩]

theorem match124 : passed cols frame121 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 578 1) :=
  (batch columns_checked frame121_checked match124).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![0,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62151,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60958,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62271,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61107,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61112,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62221,![0,2,3,4,5,1]⟩,⟨60957,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62280,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61108,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61111,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 42,[⟨579,6497,6,false,false,61112⟩]⟩,
   ⟨.face 43,[⟨580,6500,6,false,false,61112⟩]⟩,
   ⟨.face 58,[⟨581,6504,4,true,true,251626⟩]⟩]

theorem match125 : passed cols frame122 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 579 3) :=
  (batch columns_checked frame122_checked match125).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62157,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62258,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61128,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62228,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62276,![0,2,3,4,5,1]⟩,⟨62280,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 30,[⟨582,6507,4,true,true,89⟩]⟩,
   ⟨.face 44,[⟨583,6511,1,true,true,256654⟩,⟨584,6512,6,false,false,61128⟩]⟩,
   ⟨.face 58,[⟨585,6515,4,true,true,257⟩]⟩]

theorem match126 : passed cols frame123 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 582 4) :=
  (batch columns_checked frame123_checked match126).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62158,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62281,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62229,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62267,![0,2,3,4,5,1]⟩,⟨62277,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 22,[⟨586,6518,6,true,true,61129⟩]⟩,
   ⟨.face 38,[⟨587,6521,6,true,true,61129⟩]⟩,
   ⟨.face 48,[⟨588,6526,3,false,false,292⟩]⟩,
   ⟨.face 50,[⟨589,6529,3,false,false,304⟩]⟩,
   ⟨.face 52,[⟨590,6534,3,false,false,316⟩,⟨591,6535,6,true,true,61129⟩]⟩,
   ⟨.face 59,[⟨592,6540,3,false,false,310⟩]⟩,
   ⟨.face 60,[⟨593,6543,3,false,false,316⟩]⟩]

theorem match127 : passed cols frame124 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 586 8) :=
  (batch columns_checked frame124_checked match127).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60994,![0,2,3,4,5,1]⟩,⟨61040,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61108,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62159,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60993,![0,2,3,4,5,1]⟩,⟨61039,![0,2,3,4,5,1]⟩,⟨62278,![0,2,3,4,5,1]⟩,⟨61107,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 26,[⟨594,6546,6,false,false,61132⟩]⟩]

theorem match128 : passed cols frame125 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 594 1) :=
  (batch columns_checked frame125_checked match128).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62282,![0,1,2,3,4,5]⟩,⟨62283,![0,1,2,3,4,5]⟩,⟨61136,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61135,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 2,[⟨595,6547,6,false,false,61136⟩]⟩,
   ⟨.face 4,[⟨596,6548,6,false,false,61136⟩]⟩,
   ⟨.face 6,[⟨597,6549,6,false,false,61136⟩]⟩,
   ⟨.face 8,[⟨598,6550,6,false,false,61136⟩]⟩,
   ⟨.face 10,[⟨599,6551,6,false,false,61136⟩]⟩,
   ⟨.face 12,[⟨600,6552,6,false,false,61136⟩]⟩,
   ⟨.face 14,[⟨601,6553,6,false,false,61136⟩]⟩,
   ⟨.face 16,[⟨602,6556,6,false,false,61136⟩]⟩,
   ⟨.face 22,[⟨603,6559,6,false,false,61136⟩]⟩,
   ⟨.face 33,[⟨604,6562,6,false,false,61136⟩]⟩,
   ⟨.face 38,[⟨605,6565,6,false,false,61136⟩]⟩,
   ⟨.face 39,[⟨606,6568,6,false,false,61136⟩]⟩,
   ⟨.face 44,[⟨607,6571,6,false,false,61136⟩]⟩,
   ⟨.face 45,[⟨608,6575,5,false,true,258835⟩,⟨609,6576,6,false,false,61136⟩]⟩,
   ⟨.face 63,[⟨610,6581,0,true,true,373⟩]⟩]

theorem match129 : passed cols frame126 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 595 16) :=
  (batch columns_checked frame126_checked match129).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62286,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61138,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61137,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 0,[⟨611,6582,6,true,true,61137⟩]⟩]

theorem match130 : passed cols frame127 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 611 1) :=
  (batch columns_checked frame127_checked match130).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62288,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62291,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61146,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61145,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 39,[⟨612,6585,6,true,true,61145⟩]⟩]

theorem match131 : passed cols frame128 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 612 1) :=
  (batch columns_checked frame128_checked match131).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨62060,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62292,![0,1,2,3,4,5]⟩,⟨61148,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61147,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 3,[⟨613,6586,4,false,true,407⟩,⟨614,6587,6,false,false,61148⟩]⟩,
   ⟨.face 5,[⟨615,6588,4,false,true,419⟩,⟨616,6589,6,false,false,61148⟩]⟩,
   ⟨.face 7,[⟨617,6590,6,false,false,61148⟩]⟩,
   ⟨.face 9,[⟨618,6591,4,false,true,443⟩,⟨619,6592,6,false,false,61148⟩]⟩,
   ⟨.face 11,[⟨620,6593,4,false,true,455⟩,⟨621,6594,6,false,false,61148⟩]⟩,
   ⟨.face 13,[⟨622,6595,4,false,true,467⟩,⟨623,6596,6,false,false,61148⟩]⟩,
   ⟨.face 15,[⟨624,6597,6,false,false,61148⟩]⟩,
   ⟨.face 33,[⟨625,6600,6,false,false,61148⟩]⟩,
   ⟨.face 63,[⟨626,6603,4,true,true,287⟩]⟩]

theorem match132 : passed cols frame129 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 613 14) :=
  (batch columns_checked frame129_checked match132).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62282,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,3,4,5]⟩,⟨61152,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,4,5]⟩,⟨61151,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 6,[⟨627,6606,0,false,false,37⟩]⟩,
   ⟨.face 14,[⟨628,6609,0,false,false,85⟩]⟩,
   ⟨.face 20,[⟨629,6610,0,false,false,121⟩,⟨630,6611,6,true,true,61151⟩]⟩,
   ⟨.face 22,[⟨631,6612,0,false,false,133⟩,⟨632,6613,6,true,true,61151⟩]⟩,
   ⟨.face 24,[⟨633,6614,0,false,false,145⟩]⟩,
   ⟨.face 26,[⟨634,6615,0,false,false,157⟩,⟨635,6616,6,true,true,61151⟩]⟩,
   ⟨.face 28,[⟨636,6617,0,false,false,169⟩]⟩,
   ⟨.face 30,[⟨637,6618,0,false,false,181⟩,⟨638,6619,6,true,true,61151⟩]⟩,
   ⟨.face 61,[⟨639,6622,6,true,true,61151⟩]⟩]

theorem match133 : passed cols frame130 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 627 13) :=
  (batch columns_checked frame130_checked match133).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61154,![0,1,2,3,4,5]⟩]
        else ![⟨62061,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61153,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 36,[⟨640,6626,0,false,false,262460⟩]⟩]

theorem match134 : passed cols frame131 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 640 1) :=
  (batch columns_checked frame131_checked match134).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62064,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62286,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61160,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 1,[⟨641,6629,5,true,true,12⟩]⟩,
   ⟨.face 16,[⟨642,6632,6,false,false,61160⟩]⟩,
   ⟨.face 19,[⟨643,6633,6,false,false,61160⟩]⟩,
   ⟨.face 53,[⟨644,6636,5,true,true,132⟩]⟩,
   ⟨.face 56,[⟨645,6641,5,true,true,150⟩]⟩,
   ⟨.face 58,[⟨646,6646,5,true,true,162⟩]⟩]

theorem match135 : passed cols frame132 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 641 6) :=
  (batch columns_checked frame132_checked match135).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61162,![0,1,2,3,4,5]⟩]
        else ![⟨62065,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61161,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 7,[⟨647,6651,4,false,false,47⟩]⟩,
   ⟨.face 35,[⟨648,6652,6,true,true,61161⟩]⟩,
   ⟨.face 39,[⟨649,6655,4,false,false,239⟩]⟩,
   ⟨.face 48,[⟨650,6658,6,true,true,61161⟩]⟩,
   ⟨.face 52,[⟨651,6663,4,false,false,221⟩]⟩,
   ⟨.face 53,[⟨652,6666,6,true,true,61161⟩]⟩,
   ⟨.face 54,[⟨653,6671,4,false,false,233⟩]⟩]

theorem match136 : passed cols frame133 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 647 7) :=
  (batch columns_checked frame133_checked match136).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,2,3,8,10],
   fun i b => (if b then ![⟨62066,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,2,3,4,5]⟩,⟨61166,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩,⟨61165,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 22,[⟨654,6673,0,true,true,264886⟩]⟩]

theorem match137 : passed cols frame134 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 654 1) :=
  (batch columns_checked frame134_checked match137).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,2,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61184,![0,1,2,3,4,5]⟩]
        else ![⟨62070,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62297,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,3,5,4]⟩,⟨62300,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61183,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 63,[⟨658,6687,6,false,false,61184⟩]⟩]

theorem match139 : passed cols frame135 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 658 1) :=
  (batch columns_checked frame135_checked match139).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62297,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61192,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62302,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61191,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 32,[⟨659,6688,3,true,true,196⟩]⟩,
   ⟨.face 35,[⟨660,6689,3,true,true,214⟩,⟨661,6690,6,false,false,61192⟩]⟩,
   ⟨.face 48,[⟨662,6693,6,false,false,61192⟩]⟩]

theorem match140 : passed cols frame136 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 659 4) :=
  (batch columns_checked frame136_checked match140).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61202,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62306,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62308,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61201,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 42,[⟨663,6694,6,true,true,61201⟩]⟩,
   ⟨.face 45,[⟨664,6697,6,true,true,61201⟩]⟩,
   ⟨.face 56,[⟨665,6700,6,true,true,61201⟩]⟩,
   ⟨.face 63,[⟨666,6705,0,false,false,373⟩]⟩]

theorem match141 : passed cols frame137 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 663 4) :=
  (batch columns_checked frame137_checked match141).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61212,![0,1,2,3,4,5]⟩,⟨61214,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61211,![0,1,2,3,4,5]⟩,⟨61213,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 20,[⟨667,6706,0,true,true,121⟩]⟩]

theorem match142 : passed cols frame138 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 667 1) :=
  (batch columns_checked frame138_checked match142).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61226,![0,1,2,3,4,5]⟩]
        else ![⟨62081,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61225,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 27,[⟨668,6707,6,true,true,61225⟩]⟩,
   ⟨.face 56,[⟨669,6710,5,false,false,150⟩]⟩,
   ⟨.face 58,[⟨670,6713,5,false,false,162⟩]⟩]

theorem match143 : passed cols frame139 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 668 3) :=
  (batch columns_checked frame139_checked match143).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover117, ``cover118, ``cover119, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame140 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨62082,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61228,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61227,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 33,[⟨671,6716,4,false,true,587⟩,⟨672,6717,6,false,false,61228⟩]⟩,
   ⟨.face 35,[⟨673,6720,6,false,false,61228⟩]⟩,
   ⟨.face 43,[⟨674,6721,4,false,true,647⟩,⟨675,6722,6,false,false,61228⟩]⟩,
   ⟨.face 63,[⟨676,6725,4,true,true,287⟩]⟩]

theorem match144 : passed cols frame140 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 671 6) :=
  (batch columns_checked frame140_checked match144).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61230,![0,1,2,3,4,5]⟩]
        else ![⟨62083,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62304,![0,1,3,4,5,2]⟩,⟨62310,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61229,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 51,[⟨677,6726,6,true,true,61229⟩]⟩,
   ⟨.face 53,[⟨678,6729,3,false,false,322⟩,⟨679,6730,6,false,false,61230⟩]⟩,
   ⟨.face 56,[⟨680,6733,6,true,true,61229⟩]⟩,
   ⟨.face 58,[⟨681,6737,0,true,false,279297⟩,⟨682,6738,3,false,false,304⟩]⟩]

theorem match145 : passed cols frame141 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 677 6) :=
  (batch columns_checked frame141_checked match145).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,2,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61232,![0,1,2,3,4,5]⟩,⟨61234,![0,1,2,3,4,5]⟩]
        else ![⟨62084,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62311,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61231,![0,1,2,3,4,5]⟩,⟨61233,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 16,[⟨683,6740,0,false,false,279452⟩]⟩,
   ⟨.face 20,[⟨684,6743,6,false,false,61234⟩]⟩,
   ⟨.face 22,[⟨685,6745,0,false,false,279476⟩]⟩,
   ⟨.face 26,[⟨686,6748,6,false,false,61234⟩]⟩,
   ⟨.face 58,[⟨687,6752,5,true,true,279794⟩]⟩]

theorem match146 : passed cols frame142 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 683 5) :=
  (batch columns_checked frame142_checked match146).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62284,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62325,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62329,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61256,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61255,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 4,[⟨696,6771,6,false,false,61256⟩]⟩,
   ⟨.face 13,[⟨697,6774,6,false,false,61256⟩]⟩,
   ⟨.face 41,[⟨698,6779,5,true,true,60⟩]⟩,
   ⟨.face 52,[⟨699,6782,5,true,true,126⟩]⟩]

theorem match148 : passed cols frame143 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 696 4) :=
  (batch columns_checked frame143_checked match148).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61259,![0,1,2,3,5,4]⟩,⟨61263,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61268,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61260,![0,1,2,3,5,4]⟩,⟨61264,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61267,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 32,[⟨700,6783,6,true,true,61267⟩]⟩]

theorem match149 : passed cols frame144 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 700 1) :=
  (batch columns_checked frame144_checked match149).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61282,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62332,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62337,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61281,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 38,[⟨701,6786,6,false,false,61282⟩]⟩,
   ⟨.face 44,[⟨702,6789,6,false,false,61282⟩]⟩,
   ⟨.face 49,[⟨703,6794,0,true,true,289⟩]⟩]

theorem match150 : passed cols frame145 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 701 3) :=
  (batch columns_checked frame145_checked match150).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨62100,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62316,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨62342,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62344,![0,1,2,3,4,5]⟩,⟨61298,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61297,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 16,[⟨704,6797,6,false,false,61298⟩]⟩,
   ⟨.face 63,[⟨705,6804,2,true,true,357⟩]⟩]

theorem match151 : passed cols frame146 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 704 2) :=
  (batch columns_checked frame146_checked match151).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61308,![0,1,2,3,4,5]⟩,⟨61310,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61307,![0,1,2,3,4,5]⟩,⟨61309,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 22,[⟨706,6805,0,false,false,133⟩]⟩]

theorem match152 : passed cols frame147 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 706 1) :=
  (batch columns_checked frame147_checked match152).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62113,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62293,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62330,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62345,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62350,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61332,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61331,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 20,[⟨707,6808,6,false,false,61332⟩]⟩,
   ⟨.face 63,[⟨708,6813,5,true,true,192⟩]⟩]

theorem match153 : passed cols frame148 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 707 2) :=
  (batch columns_checked frame148_checked match153).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62294,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62346,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62351,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61334,![0,1,2,3,4,5]⟩]
        else ![⟨62114,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61333,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 36,[⟨709,6816,6,true,true,61333⟩]⟩,
   ⟨.face 49,[⟨710,6819,4,false,false,203⟩]⟩,
   ⟨.face 55,[⟨711,6822,4,false,false,239⟩]⟩,
   ⟨.face 61,[⟨712,6825,6,true,true,61333⟩]⟩]

theorem match154 : passed cols frame149 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 709 4) :=
  (batch columns_checked frame149_checked match154).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![1,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61344,![0,1,2,3,4,5]⟩,⟨61346,![0,1,2,3,4,5]⟩]
        else ![⟨62115,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61343,![0,1,2,3,4,5]⟩,⟨61345,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 22,[⟨713,6827,0,false,false,309044⟩]⟩]

theorem match155 : passed cols frame150 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 713 1) :=
  (batch columns_checked frame150_checked match155).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![1,3,8,9,10],
   fun i b => (if b then ![⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61358,![0,1,2,3,4,5]⟩,⟨61360,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61357,![0,1,2,3,4,5]⟩,⟨61359,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 16,[⟨714,6830,6,false,false,61360⟩]⟩,
   ⟨.face 63,[⟨715,6834,5,true,true,312218⟩]⟩]

theorem match156 : passed cols frame151 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 714 2) :=
  (batch columns_checked frame151_checked match156).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62370,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61404,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62301,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62365,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61403,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 12,[⟨719,6844,5,true,false,462⟩]⟩,
   ⟨.face 28,[⟨720,6847,6,true,true,61403⟩]⟩]

theorem match158 : passed cols frame152 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 719 2) :=
  (batch columns_checked frame152_checked match158).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62302,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62354,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62366,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61408,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61407,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 32,[⟨721,6850,3,true,true,196⟩]⟩,
   ⟨.face 33,[⟨722,6853,6,false,false,61408⟩]⟩,
   ⟨.face 36,[⟨723,6854,3,false,true,604⟩,⟨724,6855,3,true,true,220⟩,⟨725,6856,6,false,false,61408⟩]⟩,
   ⟨.face 41,[⟨726,6859,3,true,true,202⟩]⟩,
   ⟨.face 46,[⟨727,6862,3,true,true,232⟩]⟩,
   ⟨.face 52,[⟨728,6865,3,true,true,316⟩]⟩]

theorem match159 : passed cols frame153 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 721 8) :=
  (batch columns_checked frame153_checked match159).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61260,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62356,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61409,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61414,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61259,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62368,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨61410,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61413,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 40,[⟨729,6866,2,true,false,627⟩]⟩]

theorem match160 : passed cols frame154 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 729 1) :=
  (batch columns_checked frame154_checked match160).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62376,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61432,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62362,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62373,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61431,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 53,[⟨730,6871,0,true,true,313⟩]⟩,
   ⟨.face 60,[⟨731,6874,0,true,true,361⟩]⟩]

theorem match161 : passed cols frame155 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 730 2) :=
  (batch columns_checked frame155_checked match161).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨62139,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62355,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,1,2,3,4,5]⟩,⟨61450,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62342,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61449,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 24,[⟨732,6877,6,false,false,61450⟩]⟩,
   ⟨.face 63,[⟨733,6882,2,true,true,357⟩]⟩]

theorem match162 : passed cols frame156 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 732 2) :=
  (batch columns_checked frame156_checked match162).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62153,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62311,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62370,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62383,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61486,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61485,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 28,[⟨734,6885,6,false,false,61486⟩]⟩,
   ⟨.face 63,[⟨735,6888,5,true,true,192⟩]⟩]

theorem match163 : passed cols frame157 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 734 2) :=
  (batch columns_checked frame157_checked match163).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62312,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62380,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62384,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61488,![0,1,2,3,4,5]⟩]
        else ![⟨62154,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61487,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 53,[⟨736,6891,4,false,false,227⟩]⟩]

theorem match164 : passed cols frame158 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 736 1) :=
  (batch columns_checked frame158_checked match164).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨62155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62313,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62371,![0,2,3,4,5,1]⟩,⟨62381,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62385,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61490,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61489,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 36,[⟨737,6896,6,false,false,61490⟩]⟩,
   ⟨.face 37,[⟨738,6899,6,false,false,61490⟩]⟩,
   ⟨.face 49,[⟨739,6902,6,false,false,61490⟩]⟩,
   ⟨.face 52,[⟨740,6905,6,false,false,61490⟩]⟩,
   ⟨.face 63,[⟨741,6908,3,true,true,334⟩]⟩]

theorem match165 : passed cols frame159 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 737 5) :=
  (batch columns_checked frame159_checked match165).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨60695,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61336,![0,2,3,4,5,1]⟩,⟨61410,![0,2,3,4,5,1]⟩,⟨62382,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61492,![0,1,2,3,4,5]⟩]
        else ![⟨60696,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61335,![0,2,3,4,5,1]⟩,⟨61409,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61491,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 63,[⟨742,6911,2,false,false,357⟩]⟩]

theorem match166 : passed cols frame160 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 742 1) :=
  (batch columns_checked frame160_checked match166).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![1,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61494,![0,1,2,3,4,5]⟩,⟨61496,![0,1,2,3,4,5]⟩]
        else ![⟨62156,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61493,![0,1,2,3,4,5]⟩,⟨61495,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 16,[⟨743,6914,6,true,true,61495⟩]⟩,
   ⟨.face 63,[⟨744,6918,5,false,false,350488⟩]⟩]

theorem match167 : passed cols frame161 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 743 2) :=
  (batch columns_checked frame161_checked match167).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![1,7,9,10,11],
   fun i b => (if b then ![⟨62159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61350,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61456,![0,2,3,4,5,1]⟩,⟨62386,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61493,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61349,![0,2,3,4,5,1]⟩,⟨62375,![0,2,3,4,5,1]⟩,⟨61455,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61494,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 56,[⟨745,6921,6,false,false,61502⟩]⟩,
   ⟨.face 63,[⟨746,6925,2,true,true,352410⟩]⟩]

theorem match168 : passed cols frame162 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 745 2) :=
  (batch columns_checked frame162_checked match168).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![1,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨61232,![0,2,3,4,5,1]⟩,⟨61358,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61464,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨61494,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61231,![0,2,3,4,5,1]⟩,⟨61357,![0,2,3,4,5,1]⟩,⟨62376,![0,2,3,4,5,1]⟩,⟨61463,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61493,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 52,[⟨747,6930,0,false,true,697⟩,⟨748,6931,0,true,true,313⟩]⟩,
   ⟨.face 56,[⟨749,6934,6,false,false,61504⟩]⟩,
   ⟨.face 63,[⟨750,6937,0,true,true,373⟩,⟨751,6938,6,true,true,61503⟩]⟩]

theorem match169 : passed cols frame163 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 747 5) :=
  (batch columns_checked frame163_checked match169).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62397,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 0,[⟨752,6939,6,true,true,61517⟩]⟩,
   ⟨.face 1,[⟨753,6940,5,false,false,12⟩,⟨754,6941,6,true,true,61517⟩]⟩,
   ⟨.face 2,[⟨755,6942,5,true,false,402⟩,⟨756,6943,6,true,true,61517⟩]⟩,
   ⟨.face 16,[⟨757,6946,5,false,false,102⟩]⟩,
   ⟨.face 17,[⟨758,6949,6,true,true,61517⟩]⟩,
   ⟨.face 19,[⟨759,6952,6,true,true,61517⟩]⟩]

theorem match170 : passed cols frame164 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 752 8) :=
  (batch columns_checked frame164_checked match170).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![2,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62398,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62400,![0,1,2,3,4,5]⟩,⟨61520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62284,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 0,[⟨760,6957,6,true,true,61519⟩]⟩]

theorem match171 : passed cols frame165 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 760 1) :=
  (batch columns_checked frame165_checked match171).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62400,![0,1,2,3,5,4]⟩,⟨62402,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 37,[⟨761,6960,1,true,true,224⟩]⟩]

theorem match172 : passed cols frame166 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 761 1) :=
  (batch columns_checked frame166_checked match172).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![2,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62388,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,3,4,5]⟩,⟨61625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 24,[⟨762,6961,6,false,false,61626⟩]⟩,
   ⟨.face 25,[⟨763,6962,6,false,false,61626⟩]⟩,
   ⟨.face 29,[⟨764,6965,6,false,false,61626⟩]⟩]

theorem match173 : passed cols frame167 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 762 3) :=
  (batch columns_checked frame167_checked match173).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 9,[⟨765,6966,5,true,true,60⟩]⟩,
   ⟨.face 10,[⟨766,6967,5,true,true,66⟩]⟩]

theorem match174 : passed cols frame168 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 765 2) :=
  (batch columns_checked frame168_checked match174).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62437,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62439,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62425,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 17,[⟨767,6972,6,true,true,61653⟩]⟩,
   ⟨.face 32,[⟨768,6973,3,false,false,196⟩,⟨769,6974,3,true,false,580⟩,⟨770,6975,6,true,true,61653⟩]⟩,
   ⟨.face 33,[⟨771,6976,3,false,false,202⟩,⟨772,6977,3,true,false,586⟩,⟨773,6978,6,true,true,61653⟩]⟩,
   ⟨.face 34,[⟨774,6979,3,false,false,208⟩,⟨775,6980,3,true,false,592⟩,⟨776,6981,6,true,true,61653⟩]⟩,
   ⟨.face 36,[⟨777,6984,6,true,true,61653⟩]⟩,
   ⟨.face 37,[⟨778,6987,6,true,true,61653⟩]⟩,
   ⟨.face 38,[⟨779,6990,6,true,true,61653⟩]⟩,
   ⟨.face 39,[⟨780,6993,6,true,true,61653⟩]⟩,
   ⟨.face 44,[⟨781,6996,3,false,false,220⟩]⟩,
   ⟨.face 48,[⟨782,6999,3,false,false,292⟩]⟩,
   ⟨.face 50,[⟨783,7002,6,true,true,61653⟩]⟩,
   ⟨.face 54,[⟨784,7007,3,false,false,328⟩]⟩,
   ⟨.face 56,[⟨785,7010,6,true,true,61653⟩]⟩,
   ⟨.face 57,[⟨786,7013,6,true,true,61653⟩]⟩,
   ⟨.face 59,[⟨787,7016,6,true,true,61653⟩]⟩]

theorem match175 : passed cols frame169 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 767 21) :=
  (batch columns_checked frame169_checked match175).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover144, ``cover145, ``cover146, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame170 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62402,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62428,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61664,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62443,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61663,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 8,[⟨788,7019,6,false,false,61664⟩]⟩,
   ⟨.face 57,[⟨789,7022,6,false,false,61664⟩]⟩]

theorem match176 : passed cols frame170 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 788 2) :=
  (batch columns_checked frame170_checked match176).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62451,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,1,2,3,4,5]⟩,⟨61700,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62415,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61699,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 29,[⟨790,7025,6,true,true,61699⟩]⟩]

theorem match177 : passed cols frame171 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 790 1) :=
  (batch columns_checked frame171_checked match177).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61706,![0,1,2,3,4,5]⟩,⟨61708,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62429,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61705,![0,1,2,3,4,5]⟩,⟨61707,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 20,[⟨791,7026,6,false,false,61708⟩]⟩,
   ⟨.face 28,[⟨792,7027,6,false,false,61708⟩]⟩]

theorem match178 : passed cols frame172 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 791 2) :=
  (batch columns_checked frame172_checked match178).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨62221,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62456,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61732,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61731,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 33,[⟨793,7030,6,false,false,61732⟩]⟩,
   ⟨.face 35,[⟨794,7033,6,false,false,61732⟩]⟩]

theorem match179 : passed cols frame173 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 793 2) :=
  (batch columns_checked frame173_checked match179).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62457,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61734,![0,1,2,3,4,5]⟩]
        else ![⟨62222,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62439,![0,2,3,4,5,1]⟩,⟨62450,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 41,[⟨795,7036,3,false,false,202⟩]⟩,
   ⟨.face 43,[⟨796,7039,3,false,false,214⟩]⟩,
   ⟨.face 48,[⟨797,7042,6,true,true,61733⟩]⟩]

theorem match180 : passed cols frame174 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 795 3) :=
  (batch columns_checked frame174_checked match180).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨62226,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62424,![0,2,3,4,5,1]⟩,⟨62443,![0,2,3,4,5,1]⟩,⟨62454,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61742,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61741,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 62,[⟨798,7047,1,true,true,362⟩]⟩]

theorem match181 : passed cols frame175 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 798 1) :=
  (batch columns_checked frame175_checked match181).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![3,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61758,![0,1,2,3,4,5]⟩,⟨62462,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61760,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62387,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61757,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62463,![0,1,2,3,4,5]⟩,⟨61759,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 21,[⟨799,7050,6,true,true,61759⟩]⟩]

theorem match182 : passed cols frame176 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 799 1) :=
  (batch columns_checked frame176_checked match182).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62325,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62474,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62395,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62473,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 0,[⟨800,7055,5,false,false,6⟩]⟩,
   ⟨.face 1,[⟨801,7060,5,false,false,12⟩]⟩,
   ⟨.face 6,[⟨802,7061,5,false,false,42⟩,⟨803,7062,5,true,false,426⟩,⟨804,7063,6,true,true,61791⟩]⟩,
   ⟨.face 15,[⟨805,7066,6,true,true,61791⟩]⟩,
   ⟨.face 22,[⟨806,7069,6,true,true,61791⟩]⟩,
   ⟨.face 36,[⟨807,7072,5,false,false,30⟩]⟩,
   ⟨.face 62,[⟨808,7077,5,false,false,186⟩]⟩]

theorem match183 : passed cols frame177 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 800 9) :=
  (batch columns_checked frame177_checked match183).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61795,![0,1,2,3,5,4]⟩,⟨61799,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61804,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62328,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62461,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61796,![0,1,2,3,5,4]⟩,⟨61800,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61803,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 34,[⟨809,7078,2,false,true,591⟩]⟩]

theorem match184 : passed cols frame178 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 809 1) :=
  (batch columns_checked frame178_checked match184).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62463,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61807,![0,1,2,3,5,4]⟩,⟨61811,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61816,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62400,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61808,![0,1,2,3,5,4]⟩,⟨61812,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 5,[⟨810,7081,6,true,true,61815⟩]⟩,
   ⟨.face 32,[⟨811,7085,2,true,false,433117⟩,⟨812,7086,6,true,true,61815⟩]⟩,
   ⟨.face 36,[⟨813,7087,1,true,false,602⟩,⟨814,7088,6,true,true,61815⟩]⟩]

theorem match185 : passed cols frame179 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 810 5) :=
  (batch columns_checked frame179_checked match185).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62339,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61854,![0,1,2,3,4,5]⟩]
        else ![⟨62242,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62460,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62479,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62481,![0,1,2,3,4,5]⟩,⟨61853,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 18,[⟨815,7091,6,true,true,61853⟩]⟩,
   ⟨.face 63,[⟨816,7096,2,false,false,357⟩]⟩]

theorem match186 : passed cols frame180 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 815 2) :=
  (batch columns_checked frame180_checked match186).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![3,5,6,8,10],
   fun i b => (if b then ![⟨62244,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62413,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62462,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61857,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62482,![0,1,2,3,4,5]⟩,⟨61864,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61858,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61863,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 5,[⟨817,7099,1,true,true,32⟩]⟩,
   ⟨.face 20,[⟨818,7102,6,false,false,61864⟩]⟩]

theorem match187 : passed cols frame181 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 817 2) :=
  (batch columns_checked frame181_checked match187).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![3,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62466,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61874,![0,1,2,3,4,5]⟩,⟨61876,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61873,![0,1,2,3,4,5]⟩,⟨61875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 16,[⟨819,7103,0,false,false,97⟩,⟨820,7104,6,true,true,61875⟩]⟩,
   ⟨.face 18,[⟨821,7105,6,true,true,61875⟩]⟩,
   ⟨.face 20,[⟨822,7106,0,false,false,121⟩,⟨823,7107,6,true,true,61875⟩]⟩,
   ⟨.face 24,[⟨824,7108,6,true,true,61875⟩]⟩,
   ⟨.face 26,[⟨825,7109,6,true,true,61875⟩]⟩,
   ⟨.face 28,[⟨826,7110,6,true,true,61875⟩]⟩,
   ⟨.face 30,[⟨827,7111,6,true,true,61875⟩]⟩,
   ⟨.face 48,[⟨828,7113,5,true,false,450525⟩]⟩]

theorem match188 : passed cols frame182 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 819 10) :=
  (batch columns_checked frame182_checked match188).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨62255,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62417,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62474,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62484,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62345,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 22,[⟨829,7117,6,false,false,61900⟩]⟩,
   ⟨.face 54,[⟨830,7120,6,false,false,61900⟩]⟩,
   ⟨.face 63,[⟨831,7123,5,true,true,192⟩]⟩]

theorem match189 : passed cols frame183 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 829 3) :=
  (batch columns_checked frame183_checked match189).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62418,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62485,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61902,![0,1,2,3,4,5]⟩]
        else ![⟨62256,![1,2,3,4,5,0]⟩,⟨62346,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61901,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 37,[⟨832,7126,6,true,true,61901⟩]⟩,
   ⟨.face 47,[⟨833,7129,4,false,false,287⟩]⟩]

theorem match190 : passed cols frame184 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 832 2) :=
  (batch columns_checked frame184_checked match190).transport (by decide +kernel)

def frame185 : Frame :=
  ⟨![3,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61922,![0,1,2,3,4,5]⟩,⟨61924,![0,1,2,3,4,5]⟩]
        else ![⟨62257,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62484,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61921,![0,1,2,3,4,5]⟩,⟨61923,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame185_checked : validFrame frame185 = true := by decide +kernel

def groups191 : List Group :=
  [⟨.face 16,[⟨834,7132,6,true,true,61923⟩]⟩,
   ⟨.face 62,[⟨835,7136,5,false,false,463888⟩]⟩]

theorem match191 : passed cols frame185 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 834 2) :=
  (batch columns_checked frame185_checked match191).transport (by decide +kernel)

def frame186 : Frame :=
  ⟨![4,5,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62486,![0,1,2,3,4,5]⟩,⟨61934,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61933,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame186_checked : validFrame frame186 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 0,[⟨836,7137,6,true,true,61933⟩]⟩,
   ⟨.face 48,[⟨837,7140,3,false,false,292⟩]⟩]

theorem match192 : passed cols frame186 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 836 2) :=
  (batch columns_checked frame186_checked match192).transport (by decide +kernel)

def frame187 : Frame :=
  ⟨![4,5,6,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,1,2,3,4,5]⟩,⟨61936,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62352,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62459,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62487,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61935,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame187_checked : validFrame frame187 = true := by decide +kernel

def groups193 : List Group :=
  [⟨.face 10,[⟨838,7141,2,true,true,63⟩,⟨839,7142,6,false,false,61936⟩]⟩,
   ⟨.face 62,[⟨840,7147,2,true,true,351⟩]⟩]

theorem match193 : passed cols frame187 groups193 = true := by decide +kernel

theorem cover193 : Covers (List.range' 838 3) :=
  (batch columns_checked frame187_checked match193).transport (by decide +kernel)

def frame188 : Frame :=
  ⟨![4,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61757,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62490,![0,1,2,3,4,5]⟩,⟨61942,![0,1,2,3,4,5]⟩,⟨61944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62426,![1,2,3,4,5,0]⟩,⟨61758,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61941,![0,1,2,3,4,5]⟩,⟨61943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame188_checked : validFrame frame188 = true := by decide +kernel

def groups194 : List Group :=
  [⟨.face 29,[⟨841,7150,6,true,true,61943⟩]⟩]

theorem match194 : passed cols frame188 groups194 = true := by decide +kernel

theorem cover194 : Covers (List.range' 841 1) :=
  (batch columns_checked frame188_checked match194).transport (by decide +kernel)

def frame189 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62437,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62486,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61982,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62366,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61981,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame189_checked : validFrame frame189 = true := by decide +kernel

def groups195 : List Group :=
  [⟨.face 35,[⟨842,7153,6,false,false,61982⟩]⟩,
   ⟨.face 38,[⟨843,7154,3,true,true,232⟩,⟨844,7155,6,false,false,61982⟩]⟩]

theorem match195 : passed cols frame189 groups195 = true := by decide +kernel

theorem cover195 : Covers (List.range' 842 3) :=
  (batch columns_checked frame189_checked match195).transport (by decide +kernel)

def frame190 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62441,![1,2,3,4,5,0]⟩,⟨61807,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61942,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61991,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61808,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61941,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61992,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame190_checked : validFrame frame190 = true := by decide +kernel

def groups196 : List Group :=
  [⟨.face 41,[⟨845,7158,1,true,true,248⟩]⟩,
   ⟨.face 43,[⟨846,7161,6,false,false,61996⟩]⟩,
   ⟨.face 44,[⟨847,7162,1,true,true,266⟩,⟨848,7163,6,false,false,61996⟩]⟩]

theorem match196 : passed cols frame190 groups196 = true := by decide +kernel

theorem cover196 : Covers (List.range' 845 4) :=
  (batch columns_checked frame190_checked match196).transport (by decide +kernel)

def frame191 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62445,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62494,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62004,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62373,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62476,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62499,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62003,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame191_checked : validFrame frame191 = true := by decide +kernel

def groups197 : List Group :=
  [⟨.face 38,[⟨849,7166,6,true,true,62003⟩]⟩,
   ⟨.face 44,[⟨850,7169,6,true,true,62003⟩]⟩,
   ⟨.face 45,[⟨851,7172,6,true,true,62003⟩]⟩,
   ⟨.face 63,[⟨852,7175,0,false,false,373⟩]⟩]

theorem match197 : passed cols frame191 groups197 = true := by decide +kernel

theorem cover197 : Covers (List.range' 849 4) :=
  (batch columns_checked frame191_checked match197).transport (by decide +kernel)

def frame192 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨62270,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62487,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62502,![0,1,2,3,4,5]⟩,⟨62018,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62377,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62479,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62017,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame192_checked : validFrame frame192 = true := by decide +kernel

def groups198 : List Group :=
  [⟨.face 26,[⟨853,7178,6,false,false,62018⟩]⟩,
   ⟨.face 63,[⟨854,7181,2,true,true,357⟩]⟩]

theorem match198 : passed cols frame192 groups198 = true := by decide +kernel

theorem cover198 : Covers (List.range' 853 2) :=
  (batch columns_checked frame192_checked match198).transport (by decide +kernel)

def frame193 : Frame :=
  ⟨![5,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61857,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62024,![0,1,2,3,4,5]⟩,⟨62026,![0,1,2,3,4,5]⟩]
        else ![⟨62273,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62451,![1,2,3,4,5,0]⟩,⟨61858,![1,2,3,4,5,0]⟩,⟨62490,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62023,![0,1,2,3,4,5]⟩,⟨62025,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame193_checked : validFrame frame193 = true := by decide +kernel

def groups199 : List Group :=
  [⟨.face 13,[⟨855,7184,1,false,false,80⟩]⟩,
   ⟨.face 28,[⟨856,7187,6,true,true,62025⟩]⟩]

theorem match199 : passed cols frame193 groups199 = true := by decide +kernel

theorem cover199 : Covers (List.range' 855 2) :=
  (batch columns_checked frame193_checked match199).transport (by decide +kernel)

def frame194 : Frame :=
  ⟨![5,7,8,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62034,![0,1,2,3,4,5]⟩,⟨62036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62493,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62033,![0,1,2,3,4,5]⟩,⟨62035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame194_checked : validFrame frame194 = true := by decide +kernel

def groups200 : List Group :=
  [⟨.face 24,[⟨857,7188,0,false,true,529⟩]⟩]

theorem match200 : passed cols frame194 groups200 = true := by decide +kernel

theorem cover200 : Covers (List.range' 857 1) :=
  (batch columns_checked frame194_checked match200).transport (by decide +kernel)

def frame195 : Frame :=
  ⟨![6,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62383,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62484,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62046,![0,1,2,3,4,5]⟩]
        else ![⟨62279,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62455,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62497,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62045,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame195_checked : validFrame frame195 = true := by decide +kernel

def groups201 : List Group :=
  [⟨.face 30,[⟨858,7191,5,true,false,570⟩,⟨859,7192,6,true,true,62045⟩]⟩]

theorem match201 : passed cols frame195 groups201 = true := by decide +kernel

theorem cover201 : Covers (List.range' 858 2) :=
  (batch columns_checked frame195_checked match201).transport (by decide +kernel)

def frame196 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨62280,![1,2,3,4,5,0]⟩,⟨62384,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62485,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62048,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62456,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62047,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame196_checked : validFrame frame196 = true := by decide +kernel

def groups202 : List Group :=
  [⟨.face 45,[⟨860,7195,6,false,false,62048⟩]⟩]

theorem match202 : passed cols frame196 groups202 = true := by decide +kernel

theorem cover202 : Covers (List.range' 860 1) :=
  (batch columns_checked frame196_checked match202).transport (by decide +kernel)

def frame197 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62385,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62050,![0,1,2,3,4,5]⟩]
        else ![⟨62281,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62457,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62498,![1,2,3,4,5,0]⟩,⟨62501,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62049,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame197_checked : validFrame frame197 = true := by decide +kernel

def groups203 : List Group :=
  [⟨.face 39,[⟨861,7198,6,true,true,62049⟩]⟩,
   ⟨.face 54,[⟨862,7201,6,true,true,62049⟩]⟩]

theorem match203 : passed cols frame197 groups203 = true := by decide +kernel

theorem cover203 : Covers (List.range' 861 2) :=
  (batch columns_checked frame197_checked match203).transport (by decide +kernel)

def frame198 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨61107,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61903,![1,2,3,4,5,0]⟩,⟨61983,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨61108,![1,2,3,4,5,0]⟩,⟨62386,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61904,![1,2,3,4,5,0]⟩,⟨61984,![1,2,3,4,5,0]⟩,⟨62502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame198_checked : validFrame frame198 = true := by decide +kernel

def groups204 : List Group :=
  [⟨.face 62,[⟨863,7204,6,false,false,62052⟩]⟩]

theorem match204 : passed cols frame198 groups204 = true := by decide +kernel

theorem cover204 : Covers (List.range' 863 1) :=
  (batch columns_checked frame198_checked match204).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188, ``cover189, ``cover190, ``cover191, ``cover192, ``cover193, ``cover194, ``cover195, ``cover196, ``cover197, ``cover198, ``cover199, ``cover200, ``cover201, ``cover202, ``cover203, ``cover204] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section SumComplete1952
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1952_00
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1952_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1952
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
  (Covers.append (Covers.append (Covers.append cover192 (Covers.append cover193 cover194)) (Covers.append (Covers.append cover195 cover196) (Covers.append cover197 cover198))) (Covers.append (Covers.append cover199 (Covers.append cover200 cover201)) (Covers.append (Covers.append cover202 cover203) (Covers.append cover204 cover205))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered (Covers.append packet7_covered packet8_covered))))

theorem complete : Covers (List.range 866) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1952

-- cert31 section MultiArith1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1952

/-! Interpret the four determinant blocks of the point 1952 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1952 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1952.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1952.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1952.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1952.bindings base B r
  have low' : Trace414.Low (MinorProducts1952.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1952.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1952.truth base B r,MinorProducts1952.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1952.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1952.sound prod
    (SumBatch1952.all SumBatch1952.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section MultiEnd1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1952

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1952
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x7659a2110,0x541900100) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1952

-- cert31 section Point1952Section
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1952Keys
-- cert31 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1952

/-! Qualitative permanence for all 12 signed applications of point 1952.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1952Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1952Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1952.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem twelve :
    keys.length = 12 ∧ keys.Nodup ∧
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
  for decl in #[``resolved, ``end_to_end, ``twelve, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1952Section

import Maths.SixSpeciesClassification.Hybrid.DualRefute2021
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

-- cert35 section MultiRefute2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 2021 reverse unit propagation certificate.
Both branches of the original query remain. The suffix is one portfolio excluding support inside the indicated group. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section MultiPrefix2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All ten retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4267
def cramer : Clauses := (raw.drop 4267).take 183
def walls : Clauses := (raw.drop 4450).take 124
def columns : Clauses := (raw.drop 4574).take 143
def incidence : Clauses := (raw.drop 4717).take 1652
def gains : Clauses := (raw.drop 6369).take 883
def ordered : Clauses := (raw.drop 7252).take 74
def connected : Clauses := (raw.drop 7326).take 1349
def saturation : Clauses := (raw.drop 8675).take 146
def portfolios : Clauses := raw.drop 8821
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 8822 ∧
    weak.length = 4267 ∧
    cramer.length = 183 ∧
    walls.length = 124 ∧
    columns.length = 143 ∧
    incidence.length = 1652 ∧
    gains.length = 883 ∧
    ordered.length = 74 ∧
    connected.length = 1349 ∧
    saturation.length = 146 ∧
    portfolios.length = 1 := by
  have total : raw.length = 8822 := by decide +kernel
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
  refine join 4267 h0 ?_
  refine join 183 h1 ?_
  rw [List.drop_drop]
  refine join 124 h2 ?_
  rw [List.drop_drop]
  refine join 143 h3 ?_
  rw [List.drop_drop]
  refine join 1652 h4 ?_
  rw [List.drop_drop]
  refine join 883 h5 ?_
  rw [List.drop_drop]
  refine join 74 h6 ?_
  rw [List.drop_drop]
  refine join 1349 h7 ?_
  rw [List.drop_drop]
  refine join 146 h8 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section MultiGraph2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/2021.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section MultiPortfolio2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.PortfolioDualResident
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeConnective

/-! The retained portfolio at point 2021 excludes subsets of the given
8-face group. The proper-face branch has zero total weight and satisfies
the leading flag. On the other branch the same matrix, growth vector and
chosen weights interpret both the resident theorem and all Boolean inputs. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiPortfolio2021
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
  (proper,true) :: (faces.filter fun s => decide (maskFace s.val ∉ (PortfolioDualResident.group .p2021))).map
    (fun s => ((Atom.chosen s).code,true))

def covers (proper : Nat) (cs : Clauses) : Bool :=
  cs.all fun c => (outside proper).all fun l => decide (l ∈ c)

theorem portfolios_sound {d : Core.Layout}
    {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v : Nat → Prop}
    {cs : Clauses}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (PortfolioDualResident.key .p2021) B)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (e : Core.Evidence B r a w) (p : Core.Primaries B r a w v)
    (aux : Core.Aux d B r a w v) (ok : covers d.proper cs = true) : All v cs := by
  have h : ∃ l ∈ outside d.proper, holds v l := by
    rcases e.branch with ⟨none,_⟩ | mass
    · exact ⟨(d.proper,true),List.mem_cons_self,aux.flag.mpr (fun S => by rw [none])⟩
    by_contra no
    refine PortfolioDualResident.not_saturated .p2021 diag fit pp eq w e.law.nn mass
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
    (arith : Core.Arithmetic (PortfolioDualResident.key .p2021) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (PortfolioDualResident.key .p2021) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiPortfolio2021

-- cert35 section MultiTrace2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPortfolio2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph2021

/-! One group of 8 faces at point 2021. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62557,501698,549581,by decide,by decide,by decide⟩

def treeHints : List Nat :=
  [ 1382,5162,6422,7722,7742,7802,7822,1542,5322,6582,10362,11622,15402,16662,8282,18362,2002,5782,7042,10822,12082,15862,
    17122,41062,42322,46102,2022,5802,41082,42342,46122,2062,5842,7102,10882,12142,15922,17182,41122,42382,46162,2082,5862,7122,
    10902,12162,15942,17202,41142,42402,46182,2142,5922,7182,10962,12222,16002,17262,41202,46242,2302,6082,7342,11122,12382,16162,
    17422,41362,42622,46402,123,1383,2643,3903,5163,6423,8943,10203,11463,12723,13983,15243,16503,335284,335285,335286,255904,255905,
    255906,176524,176525,176526,97144,97145,97146,17764,17766,17767,19023,20283,21543,22803,24063,25323,26583,27843,29103,30363,31623,32883,
    34143,35403,36663,37923,39183,40443,41703,42963,44223,45483,46743,48003,49263,50523,51783,53043,54303,55563,56823,58083,59343,60603,
    61863,63123,64383,65643,66903,68163,69423,70683,71943,73203,74463,75723,76983,78243,129,283,1543,2803,4063,5323,6583,7843,
    9103,10363,11623,12883,14143,15403,16663,19183,20443,21703,22963,24223,25483,26743,28003,29263,30523,31783,33043,34303,35563,36823,
    38083,39343,40603,41863,43123,44383,45643,46903,48163,49423,50683,368204,368205,368206,288824,288825,288826,209444,209445,209446,130064,51943,
    53203,54463,55723,373244,373245,373246,293864,293865,293866,214484,214485,214486,135104,56983,58243,59503,60763,62023,63283,64543,65803,67063,
    68323,69583,70843,72103,73363,74623,75883,77143,78403,289,743,2003,3263,4523,5783,7043,8303,9563,10823,12083,13343,14603,
    15863,17123,18383,19643,20903,22163,23423,24683,25943,27203,28463,29723,30983,32243,33503,34763,36023,37283,38543,39803,41063,42323,
    43583,44843,46103,48623,49883,51143,52403,53663,54923,56183,57443,58703,59963,61223,62483,63743,65003,383784,383785,383786,304404,304405,
    304406,225024,225025,225026,145644,145645,145646,66264,66265,66267,67523,68783,70043,71303,72563,73823,75083,76343,77603,78863,749,763,
    2023,3283,4543,5803,7063,8323,9583,10843,12103,13363,14623,15883,17143,18403,19663,20923,22183,23443,24703,25963,27223,28483,
    29743,31003,32263,33523,34783,36043,37303,38563,39823,41083,42343,43603,44863,46123,47383,49903,51163,368684,368685,368686,289304,289305,
    289306,209924,209925,209926,130544,130545,130546,51164,51166,51167,52423,53683,54943,56203,373724,373725,373726,294344,294345,294346,214964,214965,
    214966,135584,135585,135586,56204,56206,56207,57463,58723,59983,61243,62503,63763,65023,66283,67543,68803,70063,71323,72583,73843,75103,
    76363,77623,78883,769,803,2063,3323,4583,5843,7103,8363,9623,10883,12143,13403,14663,15923,17183,18443,19703,20963,22223,
    23483,24743,26003,27263,28523,29783,31043,32303,33563,34823,36083,37343,38603,39863,41123,42383,43643,44903,46163,47423,48683,49943,
    369984,369985,369986,290604,290605,290606,211224,211225,211226,131844,53723,54983,56243,57503,58763,60023,61283,62543,63803,65063,66323,67583,
    68843,70103,71363,72623,73883,75143,76403,77663,78923,809,823,2083,3343,4603,5863,7123,8383,9643,10903,12163,13423,14683,
    15943,17203,18463,19723,20983,22243,23503,24763,26023,27283,28543,29803,31063,32323,33583,34843,36103,37363,38623,39883,41143,42403,
    43663,44923,46183,364964,364965,364966,285584,285585,285586,206204,206205,206206,126824,126825,126826,47444,47445,47448,48703,49963,51223,53743,
    55003,56263,57523,58783,60043,61303,62563,63823,65083,66343,67603,68863,70123,71383,72643,73903,75163,76423,77683,78943,829,883,
    2143,3403,4663,5923,7183,8443,9703,10963,12223,13483,14743,16003,17263,18523,19783,21043,22303,23563,24823,26083,27343,28603,
    29863,31123,32383,33643,34903,36163,37423,38683,39943,41203,42463,43723,44983,46243,365024,365025,365026,285644,285645,285646,206264,206265,
    206266,126884,126885,126886,47504,47505,47508,48763,50023,51283,52543,53803,55063,57583,58843,60103,61363,62623,63883,65143,66403,67663,
    68923,70183,71443,72703,73963,75223,76483,77743,79003,889,1043,2303,3563,4823,6083,7343,8603,326124,326125,326126,246744,246745,
    246746,167364,167365,167366,87984,87985,87986,8604,8606,8608,9863,11123,12383,13643,14903,16163,17423,18683,19943,21203,22463,23723,
    24983,26243,27503,28763,30023,31283,32543,33803,35063,36323,37583,38843,40103,41363,42623,43883,45143,46403,47663,48923,366444,366445,
    366446,287064,287065,287066,207684,207685,207686,128304,128305,128306,48924,48926,48928,50183,51443,52703,53963,55223,56483,57743,59003,60263,
    61523,62783,64043,65303,67823,69083,70343,71603,72863,74123,75383,76643,77903,79163,1049,33,2553,3813,5073,6333,7593,8853,
    10113,11373,12633,13893,15153,16413,17673,18933,20193,21453,22713,23973,25233,26493,27753,29013,30273,31533,32793,34053,35313,36573,
    37833,39093,40353,41613,42873,44133,45393,46653,47913,49173,50433,51693,52953,54213,55473,56733,57993,59253,60513,61773,63033,64293,
    65553,66813,68073,69333,70593,71853,73113,74373,75633,76893,78153,39,93,1353,2613,3873,6393,7653,8913,10173,11433,12693,
    13953,15213,16473,17733,18993,20253,21513,22773,24033,25293,26553,27813,29073,30333,31593,32853,34113,35373,36633,37893,39153,40413,
    41673,42933,44193,45453,46713,47973,49233,50493,51753,53013,54273,55533,56793,58053,59313,60573,61833,63093,64353,65613,66873,68133,
    69393,70653,71913,73173,74433,75693,76953,78213,99,113,1373,2633,3893,5153,7673,8933,10193,11453,12713,13973,15233,16493,
    17753,19013,20273,21533,22793,24053,25313,26573,27833,29093,30353,31613,32873,34133,35393,36653,37913,39173,40433,41693,42953,44213,
    45473,46733,47993,49253,50513,51773,53033,54293,55553,56813,58073,59333,60593,61853,63113,64373,65633,66893,68153,69413,70673,71933,
    73193,74453,75713,76973,78233,119,173,1433,2693,3953,5213,6473,7733,8993,11513,12773,14033,15293,16553,17813,19073,20333,
    21593,22853,24113,25373,26633,27893,29153,30413,31673,32933,34193,35453,36713,37973,39233,40493,41753,43013,44273,45533,46793,48053,
    49313,50573,51833,53093,54353,55613,56873,58133,59393,60653,61913,63173,64433,65693,66953,68213,69473,70733,71993,73253,74513,75773,
    77033,78293,179,193,1453,2713,3973,5233,6493,7753,9013,10273,12793,14053,15313,16573,17833,19093,20353,21613,22873,24133,
    25393,26653,27913,29173,30433,31693,32953,34213,35473,36733,37993,39253,40513,41773,43033,44293,45553,46813,48073,49333,50593,51853,
    53113,54373,55633,56893,58153,59413,60673,61933,63193,64453,65713,66973,68233,69493,70753,72013,73273,74533,75793,77053,78313,199,
    253,1513,2773,4033,5293,6553,7813,9073,10333,11593,12853,14113,16633,17893,19153,20413,21673,22933,24193,25453,26713,27973,
    29233,30493,31753,33013,34273,35533,36793,38053,39313,40573,41833,43093,44353,45613,46873,48133,49393,50653,51913,53173,54433,55693,
    56953,58213,59473,60733,61993,63253,64513,65773,67033,68293,69553,70813,72073,73333,74593,75853,77113,78373,259,273,1533,2793,
    4053,5313,6573,7833,9093,10353,11613,12873,14133,15393,17913,19173,20433,21693,22953,24213,25473,26733,27993,29253,30513,31773,
    33033,34293,35553,36813,38073,39333,40593,41853,43113,44373,45633,46893,48153,49413,50673,51933,53193,54453,55713,56973,58233,59493,
    60753,62013,63273,64533,65793,67053,68313,69573,70833,72093,73353,74613,75873,77133,78393,279,653,1913,3173,4433,5693,6953,
    8213,9473,10733,11993,13253,14513,15773,17033,18293,19553,20813,22073,23333,24593,25853,27113,28373,29633,30893,32153,33413,34673,
    35933,37193,38453,39713,42233,43493,44753,46013,47273,48533,49793,51053,52313,53573,54833,56093,57353,58613,59873,61133,62393,63653,
    64913,66173,67433,68693,69953,71213,72473,73733,74993,76253,77513,78773,659,673,1933,3193,4453,5713,6973,8233,9493,10753,
    12013,13273,14533,15793,17053,18313,19573,20833,22093,23353,24613,25873,27133,28393,29653,30913,32173,33433,34693,35953,37213,38473,
    39733,40993,43513,44773,46033,47293,48553,49813,51073,52333,53593,54853,56113,57373,58633,59893,61153,62413,63673,64933,66193,67453,
    68713,69973,71233,72493,73753,75013,76273,77533,78793,679,733,1993,3253,4513,5773,7033,8293,9553,10813,12073,13333,14593,
    15853,17113,18373,19633,20893,22153,23413,24673,25933,27193,28453,29713,30973,32233,33493,34753,36013,37273,38533,39793,41053,42313,
    43573,44833,47353,48613,49873,51133,52393,53653,54913,56173,57433,58693,59953,61213,62473,63733,64993,66253,67513,68773,70033,71293,
    72553,73813,75073,76333,77593,78853,739 ]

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

theorem portfolio_checked : MultiPortfolio2021.covers layout.proper portfolios = true := by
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
    (arith : Core.Arithmetic (0x765962904,0x365000100) t arithmetic) :
    WallInput.Required (0x765962904,0x365000100) :=
  MultiPortfolio2021.required layout graph_sound gains_sound short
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section MultiCramer2021
-- Generated by generate.py from the portfolio core at 2021 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary2021
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x765962904,0x365000100)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x8c092d426274865ed03cb8179143f9479d4090d468472daf7a2af430843b9064d746be1e8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d91d535482e7c92abc2490509923c3148957891cca04825e7929a9848f3df922b0748844e91bb764814bd92920348eb4a922272487bb991b2e1480c28914350479c9790d3bf472d068ff49d464de492896e48e2b59219dd48732491aa4c480393913abb47940290cb2a4724718fec0846454f8f7c7745d5be
          else
            0x91bcc848160f914d3747a67e90dda64736ed906e1546c75c92c62a491f7192bd954916dc924e0448a74b8ca3a742fcee92b500490e4792456f489eb691d5de482f2592ac6b4905b2923cda48962191cd49482690915db847b6ff8bb35b420ca28608fe3c624592a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd473644906d6c46c6b39292ac48ebf392231b487c628c78be42d20591b38a480cd1
        else
          if p < 3 then
            0x92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704923e2c48977391ce9b4827e292a52848fe6f923597488ede91c606481f4d92c6d349201a92be3e491785924ead48a7f48ca45042fd9792b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a88bb404420d4b805f4a36b89192a47f48fdc69234ee488e3591c55d481ea49155cc47af1390e63b473f82929bea48f531922c594885a0
          else
            0x929b4e48f495922bbd488504914c9b47a5e290dd0a4736519292b948ec00922328487c6f91b397480cde914406479d4d90d475472dbc8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a8c9db642f6fd91d8824831c98c2e2542876c8683c83cdd0f92c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b
      else
        if p < 6 then
          if p < 5 then
            0x92bef449183b924f6348a8aa92b65f490fa69246ce48a01591d73d48308492adca490711923e3948978091cea84827ef92c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b5929bf748f53e91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a75892b50d490e5492457c489ec391d5eb482f3292ac784905bf923ce748962e91cd5648269d915dc547b70c
          else
            0x91d6a1482fe88c2c4442858b8681e73cdb2e92ad2e490675923d9d4896e48c934042ec8791ce0c4827538c23af427cf68679523cd299915e7b47b7c292a49948fde0923508488e4f91c577481ebe9155e647af2d90e655473f9c929c0448f54b922c734885ba91bce2481629914d5147a69890ddc0473707906e2f46c77692ca2d49237492c9844922cb92c0ef491a3692515e48aaa592c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a16791d88f4831d692c7894920d0
        else
          if p < 7 then
            0x92482d48a17491d89c4831e392c83f49218692bfaa4918f192501948a96092b71549105c92478448a0cb91d7f348313a92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b792b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92a54248fe899235b1488ef891568f47afd690e6fe47404592c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f798c9bd542f51c
          else
            0x92502648a96d92b72249106992479148a0d891d80048314792ae8d4907d4923efc48984391cf6b4828b2915fda47b92192c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892a54f48fe9691c62d481f7491569c47afe390e70b47405292ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be491105
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92c8594921a092bfc449190b92503348a97a92b72f49107692479e48a0e591d80d48315492ae9a4907e1923f0948985091cf784828bf92ca4749238e92c99e4922e592c109491a5092517848aabf8ca71b43006292c8f549223c92c0604919a79250cf48aa168ca67242ffb992b7cb49111292483a48a18191d8a94831f092c84c49219392bfb74918fe
          else
            0x91553147ae7890e5a0473ee7929b4f48f496922bbe48850591bc2d481574906d7a46c6c19292ba48ec01922329487c708c78cc42d21391b398480cdf8c093b426282865ede3cb825914407479d4e90d476472dbd9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b
        else
          if p < 11 then
            0x92c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe924626489f6d91d695482fdc92ad22490669923d914896d891ce0048274792a48d48fdd49234fc488e4391c56b481eb29155da47af2190e649473f90929bf848f53f922c674885ae91bcd648161d906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec491d5ec482f3392ac794905c0923ce848962f91cd5748269e92a3e448fd2b923453488d9a91c4c2481e09
          else
            0x7a3ce2309629929c0548f54c922c744885bb8c821742db5e91bce348162a8c1286426bcd8668293cc170914d5247a69990ddc1473708906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa692c8dc49222392c04749198e9250b648a9fd92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf91d7e748312e92ae744907bb923ee348982a91cf5248289992c78a4920d192bef549183c924f6448a8ab92a53648fe7d9235a5488eec91c614481f5b
      else
        if p < 14 then
          if p < 13 then
            0x9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f8ca46b42fdb292b5c4490f0b924633489f7a8c9bd642f51d91d6a2482fe98c2c4542858c8681e83cdb2f92ad2f490676923d9e4896e58c934142ec8891ce0d4827548c23b0427cf78679533cd29a915e7c47b7c38bb41f420d668609c23c6309805f6536b8ac92a49a48fde1923509488e508c8aac42e3f391c578481ebf8c1b1b4274628670be3cca059155e747af2e90e656473f9d
          else
            0x9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71891d89d4831e48c2e404287878683e33cdd2a92c84049218792bfab4918f292501a48a9618ca5bd42ff0492b71649105d92478548a0cc91d7f448313b92ae814907c8923ef048983791cf5f4828a6915fce47b9158bb571420eb8860b143c645b92c7974920de92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a02391d74b48309292add849071f923e4748978e91ceb64827fd92a54348fe8a
        else
          if p < 15 then
            0x8ca5ca42ff1192b72349106a92479248a0d991d80148314892ae8e4907d5923efd48984491cf6c4828b3915fdb47b9228bb57e420ec58060c436ba0b92c7a44920eb92bf0f491856924f7e48a8c58ca52142fe6892b67a490fc19246e948a03091d75848309f92ade549072c923e5448979b91cec348280a92a55048fe979235bf488f0691c62e481f7591569d47afe490e70c47405392ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b
          else
            0x92c117491a5e92518648aacd92c90349224a92c06e4919b59250dd48aa2492c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c092ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c8f649223d92c0614919a89250d048aa178ca67342ffba92b7cc49111392483b48a1828c9dde42f72591d8aa4831f18c2e4d4287948683f03cdd3792c84d49219492bfb84918ff92502748a96e
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x92a49b48fde292350a488e5191c579481ec09155e847af2f90e657473f9e929c0648f54d922c754885bc91bce448162b914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa3192b7e649112d92485548a19c8c9df842f73f91d8c448320b8c2e674287ae86840a3cdd5192ca5549239c92c9ac4922f3
          else
            0x923ef148983891cf604828a7915fcf47b91692c7984920df92bf0349184a924f7248a8b992b66e490fb59246dd48a02491d74c48309392add9490720923e4848978f91ceb74827fe92a54448fe8b9235b3488efa91569147afd890e70047404792c6ef49203692be5a4917a1924ec948a81092b5c5490f0c924634489f7b8c9bd742f51e91d6a3482fea8c2c4642858d8681e93cdb3092ad30490677923d9f4896e68c934242ec8991ce0e4827558c23b1427cf88679543cd29b915e7d47b7c4
        else
          if p < 19 then
            0x92c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b92a55148fe9891c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a17691d89e4831e592c84149218892bfac4918f392501b48a96292b71749105e92478648a0cd91d7f548313c92ae824907c9
          else
            0x9250de48aa2592c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e791d80f48315692ae9c4907e3923f0b48985291cf7a4828c192ca4949239092c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a18391d8ab4831f292c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6923efe48984591cf6d4828b4915fdc47b923
      else
        if p < 22 then
          if p < 21 then
            0x923e5648979d8c93f942ed4091cec548280c8c2468427daf867a0b3cd352915f3447b87b92a55248fe999235c1488f0891c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae892ca634923aa92c9ba49230192c125491a6c92519448aadb92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d91d8c548320c92ca5649239d92c9ad4922f492c118491a5f92518748aace92c90449224b92c06f4919b6
          else
            0x92b7ce49111592483d48a1848c9de042f72791d8ac4831f38c2e4f4287968683f23cdd3992c84f49219692bfba49190192502948a97092b72549106c92479448a0db8c9d3742f67e91d80348314a8c2da64286ed8683493cdc9092ae904907d7923eff4898468c94a242ede991cf6e4828b58c2511427e58867ab43cd3fb915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a0328c9c8e42f5d591d75a4830a18c2cfd4286448682a03cdbe792ade749072e
        else
          if p < 23 then
            0x91d8c648320d92ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d92b7324910799247a148a0e891d81048315792ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa198ca67542ffbc
          else
            0x9250e048aa278ca68342ffca92b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c91249225992c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd8ca73943008092c91349225a92c07e4919c59250ed48aa348ca69042ffd792b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad08ca72c43007392c90649224d92c0714919b8
          else
            0x8aba7a85101d35bf073014aa2a6a4d8a4ae984a08c354f7673a17524505f42f3b042841f86807b42eb1b427b8a8677e68c80aa8c111942d15c865e278b98f38044398b29627fd4a840a3878bffef3caed98b905e3c3f488b20cd3bcfb7409af23a81047e7d6078d3037328a692ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb92ca664923ad92c9bd49230492c128491a6f
        else
          if p < 27 then
            0x308448794bdf42ff928ca5a28c9d0d8c2d7c3cdc668c94788c24e73cd3d18ca4f942f5ab42861a42ed16427d858679e18c8b3a8c1ba93cca938c9bbb3cdb148c9326427cdc3cd27f42e3d88c1b008670a38bab6f8056b58b3bde7fe72442db438c126b86680e41fc21418c903637d68ac3b87f6efe4284c88681248c927d427c3386788f42e32f8c1a573cc9418baac63c59b08b3b353bea1f42da9a8c11c23cc0ac41fb78418be78588438ac30f3b71f93c48868044e24183523bd8f57fd551
          else
            0x8bb5703c645a8c9c7e42863486829042ed308c24583cd342420e0e8bac323c5b1c4195e88592443c6308805f648bab8986012c36b01641953f3beae27fe73e7a3ce18ba2f485f89736a781418caa3be24d7fdea979c4bb2a73a54300488c9dc38c2e323cdd1c42f5b84286278682838c93dc8c244b8c9bc842857e3cdb2142ec7a8679458bb411805f5741fc2e36a7748b33568c9b1f4284d58681318c22f93cd1e38bb3683c625241fb8585f7e18b32ad41f2f03c48938044ef857fbb362ea5
      else
        if p < 30 then
          if p < 29 then
            0x86007741948a8590e642daa88c11d03cc0ba411c6441f2f13c48948044f04183603bd9037fd55f3b69727f65ce79bb717411148a4af784a09a354f848ca73542ffd342f73e4287ad8684098ca72842ffc68c9dea8c2e5942f6884286f78683538c94ac8c251b3cd40542f7248683ef8c9d344286ea3cdc8d42ede68c250e867ab18bb57d8060c38c9c8b4286413cdbe442ed3d8c2465867a08420e1b8bac3f8057854195f536413b8c2e3f3cdd298c9d274286dd86833942edd98c25013cd3eb
          else
            0x867aa542f5c68c2cee3cdbd842ed318c24593cd3438c8b5542750b8671678bac338b3ca23beb8c86012d36b0178b3bf985919c36408641fc3c3c51df804e3b418cab3be24e7fdeaa8ac3d385197635c860741a5f43004942ffa042f6624286d186832d42edcd427e3c867a988ca50742e48f4274fe8c9bc942857f3cdb228c9334427cea3cd28d8c8a9f3cc9f84204c436b00a41953336407942db518c127986681c411d0d8c9b204284d68681328c928b427c4186789d4273ac86700842041b
        else
          if p < 31 then
            0x4287888683e48c9d294286df86833b8c25033cd3ed8bb5723c645c42f5c78c2cef3cdbd98c93eb427da18679fd8bac343c5b1e4195ea8bb4208609c336b8ad8bab8b86012e36b0183beae47fe7407a3ce341fc3d3c51e0804e3c8b33658589083637f279c4bd8ca68d43007042ffc78ca5d742f6894286f842edf4427e63867abf8c9d353cdc8e8c94a0427e563cd3f942f5d38c2cfb86829e42ed3e8c2466867a098c8b624275183ccabb8bac408b3caf7fe7f54286de86833a8c9493427e49
          else
            if p < 32 then
              0x8c2e5d8684008c9d454286fb3cdc9e42edf78c251f867ac2420ed54287b086840c42f7348c2e5c3cdd468c9d444286fa86835642edf68c251e3cd408420ed43c646a8060c68bb4d7860a7a36b9644205893c5b2c8057888b3cb185925436413e8ca7448ca73742f7404287af86840b4300718ca68142f68a4286f98683558c94ae8c251d8c9ddf4287953cdd388c9d364286ec3cdc8f42ede8867ab38bb57f8060c542f5d48c2cfc86829f8c93f8427dae3cd3518bac418057874195f78c9dd2
            else
              0x8ca7474300818ca69142f7434287b28c9dfb3cdd5442f735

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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary2021

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary2021 (table)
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section WallGroup2021
-- Generated by generate.py from 2021 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer2021

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup2021
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary2021 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4451 through 4480.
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

-- Optional core positions 4481 through 4487.
def bundle1 : Bundle :=
  ⟨(![0,1,2,3,10],false,5), ⟨60511,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,5,4]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨17,[(850,false),(60511,false)]⟩,
   ⟨20,[(853,false),(60511,false)]⟩,
   ⟨21,[(854,false),(60511,false)]⟩,
   ⟨22,[(855,false),(60511,false)]⟩,
   ⟨24,[(857,false),(60511,false)]⟩,
   ⟨25,[(858,false),(60511,false)]⟩,
   ⟨28,[(861,false),(60511,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4488 through 4489.
def bundle2 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60515,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,4,5]⟩]⟩

def rows2 : List Row :=
  [⟨39,[(872,false),(60515,false),(62140,true)]⟩,
   ⟨52,[(885,false),(60515,false),(62140,true)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4490 through 4492.
def bundle3 : Bundle :=
  ⟨(![0,1,2,5,10],true,3), ⟨60530,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,3,4,5]⟩]⟩

def rows3 : List Row :=
  [⟨52,[(885,false),(60530,false),(62148,true)]⟩,
   ⟨53,[(886,false),(60530,false),(62148,true)]⟩,
   ⟨54,[(887,false),(60530,false),(62148,true)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4493 through 4493.
def bundle4 : Bundle :=
  ⟨(![0,1,3,5,8],true,4), ⟨60578,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨38,[(871,false),(60578,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4494 through 4494.
def bundle5 : Bundle :=
  ⟨(![0,1,5,8,10],false,3), ⟨60683,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩]⟩

def rows5 : List Row :=
  [⟨54,[(887,false),(60683,false),(62217,true)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4495 through 4523.
def bundle6 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60737,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨1,[(834,false),(60737,false)]⟩,
   ⟨4,[(837,false),(60737,false)]⟩,
   ⟨5,[(838,false),(60737,false)]⟩,
   ⟨8,[(841,false),(60737,false)]⟩,
   ⟨9,[(842,false),(60737,false)]⟩,
   ⟨12,[(845,false),(60737,false)]⟩,
   ⟨13,[(846,false),(60737,false)]⟩,
   ⟨16,[(849,false),(60737,false)]⟩,
   ⟨17,[(850,false),(60737,false)]⟩,
   ⟨20,[(853,false),(60737,false)]⟩,
   ⟨24,[(857,false),(60737,false)]⟩,
   ⟨25,[(858,false),(60737,false)]⟩,
   ⟨28,[(861,false),(60737,false)]⟩,
   ⟨32,[(865,false),(60737,false)]⟩,
   ⟨33,[(866,false),(60737,false)]⟩,
   ⟨36,[(869,false),(60737,false)]⟩,
   ⟨37,[(870,false),(60737,false)]⟩,
   ⟨40,[(873,false),(60737,false)]⟩,
   ⟨41,[(874,false),(60737,false)]⟩,
   ⟨44,[(877,false),(60737,false)]⟩,
   ⟨45,[(878,false),(60737,false)]⟩,
   ⟨48,[(881,false),(60737,false)]⟩,
   ⟨49,[(882,false),(60737,false)]⟩,
   ⟨52,[(885,false),(60737,false)]⟩,
   ⟨53,[(886,false),(60737,false)]⟩,
   ⟨56,[(889,false),(60737,false)]⟩,
   ⟨57,[(890,false),(60737,false)]⟩,
   ⟨60,[(893,false),(60737,false)]⟩,
   ⟨61,[(894,false),(60737,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4524 through 4524.
def bundle7 : Bundle :=
  ⟨(![0,2,3,8,10],true,5), ⟨60768,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨62136,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨22,[(855,false),(60768,false),(62235,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4525 through 4525.
def bundle8 : Bundle :=
  ⟨(![0,2,3,10,11],false,1), ⟨60775,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨52,[(885,false),(60775,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4526 through 4528.
def bundle9 : Bundle :=
  ⟨(![0,2,4,9,11],true,1), ⟨60802,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨37,[(870,false),(60802,false)]⟩,
   ⟨41,[(874,false),(60802,false)]⟩,
   ⟨52,[(885,false),(60802,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4529 through 4529.
def bundle10 : Bundle :=
  ⟨(![0,2,8,9,11],false,1), ⟨60837,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62153,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,3,4,5,2]⟩,⟨62252,![0,1,3,4,5,2]⟩,⟨62257,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨60,[(893,false),(60837,false),(62153,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4530 through 4540.
def bundle11 : Bundle :=
  ⟨(![0,2,9,10,11],false,1), ⟨60841,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨9,[(842,false),(60841,false)]⟩,
   ⟨21,[(854,false),(60841,false)]⟩,
   ⟨25,[(858,false),(60841,false)]⟩,
   ⟨33,[(866,false),(60841,false)]⟩,
   ⟨36,[(869,false),(60841,false)]⟩,
   ⟨37,[(870,false),(60841,false)]⟩,
   ⟨41,[(874,false),(60841,false)]⟩,
   ⟨44,[(877,false),(60841,false)]⟩,
   ⟨45,[(878,false),(60841,false)]⟩,
   ⟨53,[(886,false),(60841,false)]⟩,
   ⟨57,[(890,false),(60841,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4541 through 4556.
def bundle12 : Bundle :=
  ⟨(![0,5,7,8,9],false,4), ⟨61059,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨15,[(848,false),(61059,false)]⟩,
   ⟨32,[(865,false),(61059,false)]⟩,
   ⟨33,[(866,false),(61059,false)]⟩,
   ⟨34,[(867,false),(61059,false)]⟩,
   ⟨35,[(868,false),(61059,false)]⟩,
   ⟨36,[(869,false),(61059,false)]⟩,
   ⟨37,[(870,false),(61059,false)]⟩,
   ⟨38,[(871,false),(61059,false)]⟩,
   ⟨39,[(872,false),(61059,false)]⟩,
   ⟨40,[(873,false),(61059,false)]⟩,
   ⟨41,[(874,false),(61059,false)]⟩,
   ⟨42,[(875,false),(61059,false)]⟩,
   ⟨43,[(876,false),(61059,false)]⟩,
   ⟨44,[(877,false),(61059,false)]⟩,
   ⟨45,[(878,false),(61059,false)]⟩,
   ⟨46,[(879,false),(61059,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4557 through 4557.
def bundle13 : Bundle :=
  ⟨(![1,2,3,5,6],true,4), ⟨61130,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨38,[(871,false),(61130,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4558 through 4559.
def bundle14 : Bundle :=
  ⟨(![1,2,4,5,6],false,3), ⟨61167,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,3,4,5]⟩]⟩

def rows14 : List Row :=
  [⟨38,[(871,false),(61167,false),(62366,true)]⟩,
   ⟨52,[(885,false),(61167,false),(62366,true)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4560 through 4561.
def bundle15 : Bundle :=
  ⟨(![1,2,4,5,11],false,3), ⟨61173,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62140,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨7,[(840,false),(61173,false),(62339,false)]⟩,
   ⟨39,[(872,false),(61173,false),(62339,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4562 through 4562.
def bundle16 : Bundle :=
  ⟨(![1,2,5,6,10],false,3), ⟨61207,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,2,3,4,5]⟩]⟩

def rows16 : List Row :=
  [⟨53,[(886,false),(61207,false),(62383,true)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4563 through 4564.
def bundle17 : Bundle :=
  ⟨(![1,2,5,10,11],false,0), ⟨61215,![0,1,2,3,4,5]⟩,
   ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,3,4,5,2]⟩,⟨62369,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows17 : List Row :=
  [⟨56,[(889,false),(61215,false),(62148,false)]⟩,
   ⟨60,[(893,false),(61215,false),(62148,false)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4565 through 4565.
def bundle18 : Bundle :=
  ⟨(![1,4,5,6,11],true,3), ⟨61420,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62191,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62366,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨37,[(870,false),(61420,false),(62396,false)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4566 through 4569.
def bundle19 : Bundle :=
  ⟨(![1,4,6,8,11],true,3), ⟨61458,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62201,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62373,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩],
   ![⟨0,id⟩,⟨61444,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨37,[(870,false),(61458,false),(61444,true)]⟩,
   ⟨39,[(872,false),(61458,false),(61444,true)]⟩,
   ⟨52,[(885,false),(61458,false),(61444,true),(62201,true)]⟩,
   ⟨53,[(886,false),(61458,false),(61444,true)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4570 through 4571.
def bundle20 : Bundle :=
  ⟨(![2,3,4,6,11],true,1), ⟨61588,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨52,[(885,false),(61588,false)]⟩,
   ⟨53,[(886,false),(61588,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4572 through 4572.
def bundle21 : Bundle :=
  ⟨(![2,6,9,10,11],true,1), ⟨61812,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows21 : List Row :=
  [⟨29,[(862,false),(61812,false)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

-- Optional core positions 4573 through 4573.
def bundle22 : Bundle :=
  ⟨(![3,5,6,7,8],true,4), ⟨61928,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows22 : List Row :=
  [⟨46,[(879,false),(61928,false)]⟩]

theorem verified22 : checked key table bundle22 = true := by decide +kernel

theorem accepts22 : rows22.all (accepts bundle22) = true := by decide +kernel

theorem decoded22 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows22, Satisfied v w :=
  group diag fit bound active verified22 accepts22

-- Optional core positions 4574 through 4574.
def bundle23 : Bundle :=
  ⟨(![4,6,7,8,11],true,3), ⟨62056,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨61443,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62313,![1,2,3,4,5,0]⟩,⟨61444,![1,2,3,4,5,0]⟩,⟨62496,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62540,![0,2,3,4,5,1]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows23 : List Row :=
  [⟨39,[(872,false),(62056,false),(61443,true)]⟩]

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup2021

-- cert35 section WallGroups2021
-- Generated by generate.py from 2021 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup2021

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup2021
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary2021 (key table)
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
  rw [MinorLinks.extend,MinorDictionary2021.free] at h
  exact active s h

theorem rows_length : rows.length = 124 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup2021

-- cert35 section MinorProducts2021
-- Generated by generate.py from 2021 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,167 product atoms used by the optional
point-2021 core. A second packed table selects 1,171 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts2021
open Maths.Counterexample
open MinorDictionary2021 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 98155 then
    if x < 93685 then
      if x < 78672 then
        if x < 67912 then
          0xed5f109470000edb010498f2b1edaf10497f2cced46104940000ed45104930000ed110fed0f2b2ed120fecff2b4ed0d0fe700000ed0e0fe6ff2ceec7f0fe6c0000ec800fe6bf2b3ed0d0fe690000ed0e0fe66f2cdec7f0fe650000ec800fe62f2cbec7f0fe550000ec800fe52f2b5ece60fc7b0000ecb50fc79f2bcecb60fc76000000000f9b4f2cbf2c00f9b3f2bcec8b0f9180000ec8c0f917f2b2eca80f8750000eca70f872f2b2ec870f62d0000ec880f62af2b2ec740f56d0000ec730f56a0000ec570f48df2b4ec580f48a
        else
          0xf2b3f0431334f0000ef2c1334cf2cdef2b1334b0000ed1f13348f381ed2013347f2bcef541288c0000ef531288b0000eef61286df2cceef51286af2b5ef6a123af0000ecb5123adf383ecb6123aa0000ef1d11b30f2b2ef1e11b2f0000eef6118c8f2b3eef5118c70000ec6d118c4f381ec6e118c30000eef6118bcf2b1eef5118bbf2b2f39e1179ff2b1ee92114e90000ee91114e60000eda6114e5f2cceda5114e20000edd710954f2b5edd810953f2cfed60109500000ed5f1094ff2b4edf31094c0000edf41094bf2ceed6010948
      else
        if x < 93133 then
          0x3000016bca0000f25016078f2b3f24f160770000f12d16074f2cdf12e160730000ee5d16070f381ee5e1606ff313eff1159f90000eff2159f60000f18114844f2b1f18214843f2ccf08d148400000f08e1483f0000f10713e7cf2b3f10813e7b0000ed7713e78f381ed7813e770000f10713e74f2b2f10813e730000ef0513e70f313ef0613e6f0000ef3c135f8f2cbef3b135f7f2b2f048133d90000f047133d60000f0441335df2b4f0431335a0000ef2c13359f2ceef2b133560000ed1f13355f382ed20133520000f04413350
        else
          0x4ef2b516df201c8000016df10048f2b516dee01c2000016ded0042f2b516dea01bc000016de9003cf2b516de601b0000016de10030f2b516dde01aa000016ddd002af2b516dda00cb000016d28024bf2b416d270249f2b216cd100c9000016cce0243f2b216ccd00c3000016cca0185000016c250005f2b416c2201a2f2b316c090022000016c0601b9f2b216c050039000016c02018af2b316be9000a000016be60184f2b316be50004000016be2018ff2b216bd9000f000016bd6019af2b116bd5001a000016bd20183f2b216bcd
    else
      if x < 96838 then
        if x < 95853 then
          0x12300001766c02a3f2b91766b0123f2b91766a024900001761100c90000176100249f2b91760f00c9f2b91760e024300001760d00c3f2b91760a01e4f2ba1738500640000173820234000016e3900b4f2b516e36022e000016e3500aef2b516e320228000016e3100a8f2b516e2e0222000016e2d00a2f2b516e2a021c000016e29009cf2b516e260204000016e190084f2b516e1601e6000016e050066f2b516e0201e0000016e010060f2b516dfe01da000016dfd005af2b516dfa01d4000016df90054f2b516df601ce000016df5
        else
          0xc00000177400240f2bc1773f01da0000176fd005af2bc176fa01ce0000176f5004ef2bc176f201bc0000176e9003cf2bc176e601b00000176e10030f2bc176de01aa0000176dd002af2bc176da01a40000176d901a4f2bc176d70024f2bc176d6019e0000176d5001ef2bc176d2018c0000176c9000cf2bc176c601860000176c50006f2bc176c2012a00001768802aaf2bb17687012400001768402a4f2bb17683012f00001767802aff2b917677013a00001767402baf2b717673012900001767002a9f2b91766f02a300001766d
      else
        if x < 97787 then
          0x20000017df801a0f2be17df7002af2bc17df401aa000017df3000f000017df0018ff2c017def001a000017dec019af2be17deb000cf2bc17dc8018c000017dc70275f2c117c0500f5000017c0200ff000017b98027ff2bf17b97010a000017b94028af2bd17b930279000017b9100f9f2bf17b8e0273000017b8d00f3000017b8c0273f2bf17b8b00f3f2bf17b8a003f000017a9801bff2bf17a97004a000017a9401caf2bd17a930039000017a9001b9f2bf17a8f0033000017a8c01b3f2bf17a8b018af2b317a49000a000017a46
        else
          0xff000017f38027ff2c017f37010a000017f34028af2be17f330279000017f3100f9f2c017f2e0273000017f2d00f3000017f2c0273f2c017f2b00f3f2c017f2a0272000017f2500f2f2be17f2200d5000017f200255f2c017f1f00e0000017f1c0260f2be17f1b00cf000017f18024ff2c017f1700da000017f14025af2be17f130249000017f1100c9f2c017f0e0243000017f0d00c3000017f0c0243f2c017f0b00c3f2c017f0a003cf2bc17e0801bc000017e070030f2bc17e0001b0000017dff0015000017dfc0195f2c017dfb
  else
    if x < 110292 then
      if x < 103139 then
        if x < 102476 then
          0x273f2c91904b00f3f2c91904a00caf2bb19008024a00001900702d3f2c818ead0153f2c818eac02d3000018eab0153000018eaa0219f2c818db10099000018dae011f0000182c0029ff2c4182bf011ff2c4182be014e0000182bc02cef2c3182bb014ef2c3182ba027b00001821100fbf2bc1820e024a00001820d00caf2c31820a025d0000181e900ddf2bc181e6025c0000181e500dcf2b5181e20060f2c31800001e0000017fff00e9f2c217f740269000017f73012f000017f7002aff2c017f6f013a000017f6c02baf2be17f6b
        else
          0x2f2cc192c801820000192c700010000192c40181f2cb192c301650000192c002e5f2ca192bf01700000192bc02f0f2c7192bb02d30000192ad0153f2ca192aa027500001924500f5f2c219242024b00001920900cbf2c219206024500001920500c5f2c219202015f0000190b802dff2c9190b7016a0000190b402eaf2c6190b301590000190b002d9f2c9190af02d30000190ad01530000190ac02d3f2c9190ab0153f2c9190aa02aaf2bb19069012a00001906602a4f2bb190650124000019062027300001904d00f300001904c
      else
        if x < 105510 then
          0x19cf2d819c25001c000019c220199f2d119be50019000019be20003000019bc40183f2b219bc3020af2cf194b1008a0000194ae0269f2ce194ad00e90000194aa02baf2cc194a9013a0000194a601fef2cf19499007e000019496025df2ce1949500dd00001949201aaf2cf193f5002a0000193f2025af2cc193f100da0000193ee019ef2cf193e5001e0000193e20035f2ce1936801b5000019367006400001936401e4f2cd1936300100000192f40190f2cd192f30032f2cc192f001b20000192ef00040000192e40184f2cd192e3
        else
          0x20af2e11aed3013a00001aed002baf2dc1aecf007e00001aec401fef2e11aec301e4f2df1ad85006400001ad82007a00001ad7801faf2dc1ad7701e000001ab010060f2de1aafe00d900001a6d40259f2d41a6d300dd000019db4025df2d919db300c5000019d880245f2d919d870123000019d8402a3f2b219d8300dcf2d819d64025c000019d6300daec8b19d280259f2d119d2500d9000019d2201cd000019cd9004df2d919cd601fcf2d819cd5007c000019cd201a2f2d819c2d0022000019c2a01c9f2d119c290049000019c26
    else
      if x < 131730 then
        if x < 118117 then
          0x13900001cd6200dcf2ed1cd24025c00001cd230244f2ed1ccf900c400001ccf6027300001ccf500f3f2b91ccf2025aecb51cce700d9f2e51cce4025900001cce300dd00001ca34025df2d91ca33008200001c9ec0202f2ec1c9eb00a900001c9e80229f2e41c9e7007c00001c9e401fcf2ec1c9e300ddf2e11b218025d00001b2170123f2de1b21402a300001b2130269f2cf1b15100e900001b14e00cff2de1b14c025af2dd1b14900da00001b146021600001aee90096f2e11aee602a4f2df1aee5012400001aee2008a00001aed4
        else
          0x27200002028900f2f2fe202860271f2fb2028500f100002028200dd00001fcd4025df3011fcd30109f2f91fc94028900001fc93027300001fc7500f3f2c01fc7200d9f2f91fc64025900001fc63010d00001f924028df3001f92300f500001f8f80275f3001f8f7015300001f8f402d3f2bf1f8f301cd00001f7e5004df3001f7e201c9f2f81f735004900001f732013900001d6f402b9f2e81d6f30122f2eb1d6e802a200001d6e7007e00001d5c401fef2e11d5c302baecb61cd69013aecb61cd68013aecb51cd6602b9f2e51cd65
      else
        if x < 148608 then
          0x28aed2924439010aed2a2443602890000244350109f30f2443200f3f2c924414027300002441300dcf2ed243f4025c0000243f30229f30e240f500a90000240f200e900002194c0269f30a2194b014800002194802c8f2e021947012f00002194402aff30821943012ff30821942013a00002194002baf3062193f027500002188900f5f2f421886027300002188500f3f2c321882011ff309213c002cef308213bd014e0000213ba00f5f2f221308027500002130700c4f3082130402440000213030289f2fb202950109000020292
        else
          0x2d90000252b7000c000024c50018cf31324c4f0008f2b224c4c0188000024c4b0269f31624bd900e9000024bd602af000024bd5012ff31424bd200cf000024b5c024ff31424b5b0028000024a9801a8f31524a97003f000024a9401bff31424a93000f000024a5c018ff31424a5b00f9f31324a180279000024a1700f3f31324a140273000024a1300cff31324a0c024f000024a0b00c3f31324a040243000024a030152f312249a802d20000249a700dd000024674025df3012467302c8f2ed244850148000024482013aed2924480

private def productPage1 (x : Nat) : Nat :=
  if x < 241382 then
    if x < 179702 then
      if x < 162506 then
        if x < 159643 then
          0x190f31526e550010000026e520159f323268b802d90000268b7026f0000264e100eff323264de02c0f31e264dd01400000264da02690000264d900e9f323264d602baf31e264d5013a0000264d200e3f323264ce0140f2b9264cc02c00000264cb0113f3192648600e2f3222648402620000264830110f2b926480029000002647f00c5f3192640600c2f2b926404024200002640300cf000025d1c024ff31e25d1b0042f31a25c2001c2000025c1f0010000025c1c0190f32025c1b02b5f31d25b810135000025b7e0159f319252b8
        else
          0xe8f32c27a78028af32827a75010a000027a7200e2f31927a300262000027a2f00e0f2c027a2c0260000027a2b01aa000027895002af326278920028f31927890019af3282788d001a00002788a0101f32a27394028100002739300ff00002733c027ff3282733b00d50000273200255f3282731f00cf00002731c024ff3282731b0042f3242721401c20000272130030f3242720001b00000271ff00150000271fc0195f328271fb0299f32927039011900002703602df000027035015ff3272703200ff000026f9c027ff32726f9b
      else
        if x < 173037 then
          0x1e00002a3ea001c00002a30c019cf33c2a30b002500002a2e001a5f3382a2df008a00002a234020af33b2a23300e900002a2300269f33a2a22f002a00002a17801aaf33b2a1770190f3392a079001000002a07602e5f33529541016500002953e0107f32a294d802870000294d7015ff3342933c02df00002933b027ff334292dd00ff0000292da02df00002913d015f00002913c02dff3332913b015ff3332913a02d9000027d390159f32c27d360269000027ad500e9f32d27ad20148f31927ad002baf32827acd013a000027aca
        else
          0xe900002b6480269f3472b6470265f33f2b5b100e500002b5ae01d900002b5750059f3472b5720208f3462b571008800002b56e01a900002b5090029f3472b50601a8f3462b4b9002800002b4b601a5f33f2b4710025f33f2b470002500002b46e000300002b4480183f3142b4470002ec8c2b4440182ec8b2b443020af33e2a4b5008a00002a4b20269f33d2a4b100e900002a4ae01fef33e2a4a1007e00002a49e025df33d2a49d00dd00002a49a01aaf33e2a3f9002af33e2a3f801aa00002a3f7002a00002a3f6019ef33e2a3ed
    else
      if x < 216338 then
        if x < 197559 then
          0x14500003037002c5f3543036f02c5f353300f101450000300ee0208f35b2fff9008800002fff6020af3522dfd9008a00002dfd6007c00002deac01fcf3502deab008500002de800205f34a2de7f000500002ddc80185f33d2ddc70003f31b2ddc4018300002ddc3008a00002d858020af34f2d85701f0f34d2d719007000002d7160205f3482d701008500002d6fe0265f3452c8e100e500002c8de0259f3452c8dd00d900002c8da00e500002bf600265f3422bf5f00da00002bf54025af2d72bf5301aa00002bdf9002af33b2bdf6
        else
          0x27ff32834d0900ff000034d060030f36134b9001b0000034b8f0025000034b8c01a5f36934b8b002af36134b8801aa000034b870281f37034995010100003499202dff32734991015f00003498e0059f3703487801d900003487701a8f346347890028000034786007e00003283401fef3663283300dd000032830025df3653282f013c00003282c02bcf33c3282b01da0000327d9005af366327d6014500003168002c5f35a3167f013900003167c02b9f35a3167b02c5f35730d010145000030cfe01480000303b802c8f35c303b7
      else
        if x < 241115 then
          0x1a4f3833add9002400003add6018cf3833adc9000c00003adc60186f3833adc5000600003adc2017500003a84002f5f37e3a83f026900003a78900e9f3713a78602c8f35c3a589014800003a58600fff3343a528027f00003a527010d000038320028df37b3831f016a00003831c02eaf3083831b00baf37b37fb8023a000037fb70295f36e35ca10115000035c9e01daf36635b59005a000035b5601150000353200295f36b3531f010a000035314028af2fe353130295000034d210115f36934d1e028aece634d15010aece534d12
        else
          0x184f3863aee5000400003aee20204f3833ae51008400003ae4e0263f3823ae4d00e300003ae4a01fef3833ae49007e00003ae46025df3823ae4500dd00003ae4201ecf3833ae31006c00003ae2e024bf3823ae2d00cb00003ae2a005af3833ae1801da00003ae1700e800003ae140268f3813ae1301d4f3833ae11005400003ae0e026200003ae0d00e2f3813ae0a003cf3833adf001bc00003adef00ca00003adec024af3813adeb01b0f3833ade10030f3833ade001b000003addf003000003adde002af3833addc01aa00003addb
  else
    if x < 275994 then
      if x < 256373 then
        if x < 249218 then
          0x263f3913c4d100e300003c4ce0139f38e3c4cc025df3913c4c900dd00003c4c60139f2b53c4c400e9f3833c438026900003c43700e5f2b53c434026500003c433008400003c2780204f3913c27701e000003bf810060f38e3bf7e0255f38d3be6100d500003be5e0260f38a3be5d00e000003be5a01b000003bd010030f3833bcfe0195f38d3bcfd001500003bcfa01a0f38a3bcf9002000003bcf600c9f3853afd0024900003afcf01a2f3863af09002200003af0601b9f3853af05003900003af02018af3863aee9000a00003aee6
        else
          0x26200003e97100e2f3a03e96e0109f39e3e96c00dcf3a03e9660109f2bc3e964028900003e96300ca00003e950024af3a03e94f00f1f39e3e94c027100003e94b00e800003e9380268f3833e93700e5f2bc3e934026500003e93301a800003e7f90028f3833e7f601a5f2bc3e7f5002500003e7f20240f3a03e64100c000003e63e029ff39f3e63d011f00003e63a005af3a03e59c01da00003e59b004ef3a03e59401ce00003e593003cf3a03e58801bc00003e58702aaf3973cd89012a00003cd8602a4f3973cd85012400003cd82
      else
        if x < 266304 then
          0x29ff3b04103f017500004103c02f5f3ae4103b0175f3ae4103a0293000040f910113f3a040f8e0289000040f8d0109f3ae40f8a0275000040f6900f5f3a040f660271000040f6500f1f2c340f620240f3b040dc100c0000040dbe027300004050d00f3f3ac4050a01d300003ee290053f3a63ee260219f3a43ee25009900003ee2201b9f3a43ed91003900003ed8e000a00003ed48018af3863ed47000400003ed440184f3863ed4300eef3a03e97e0115f39e3e97c029500003e97b00e800003e9780268f3a03e9770295f2bc3e975
        else
          0x25df3bb4361900dd00004361602b9f2cb436150139000043612003cf3bc4359401bc00004359300ca000043590024af3ba4358f01a4f3bc4356d002400004356a019ef3bc43569001e0000435660259f2cb4356500d9000043562019af3b94345d001a00004345a01a5f2cb43459002500004345602e5f3b843441016500004343e02f0f3b74343d017000004343a02aaf39742069012a00004206602a4f3974206501240000420620036f3ae41f2401b6000041f230142f3914127002c200004126f0139f3af4126a011f000041040
    else
      if x < 304485 then
        if x < 281277 then
          0xe3000044aba025df3c744ab900dd000044ab602b9f2d144ab50139000044ab2024bf3c744a9500cb000044a9202a9f38544a910129000044a8e0245f3c744a8d00c5000044a8a02a3f38544a890123000044a8602a1f2d144a850121000044a8200e0ef5444a2e0023f3c74497c01a300004497b002200004492c01a2f3c64492b0009f385448cc01890000448cb020af3bc43635008a0000436320269f3bb4363100e900004362e02baf3b94362d013a00004362a02c5f2cb43629014500004362601fef3bc4361d007e00004361a
        else
          0xd9f2e54a56200e300004a2bc0263f3c74a2bb008200004a26c0202f3d74a26b01f9f2e44a225007900004a222020af3cd47b59008a000047b5602baf3c847b55013a000047b5202c5f2da47b510145000047b4e01fef3cd47b49007e000047b4602b9f2da47b450139000047b4201faf3c8479fd007a0000479fa0205f2da479f900850000479f600daef6a46a5c025aef6946a5b00c9000046a480249f38d46a4700da0000453dc025af3c5453db00e50000453d80265f2d4453d701a4f3bc4526d002400004526a0263f3c744abd
      else
        if x < 327011 then
          0xd9f2f94fd62018c00004fbd5000cf3db4fbd2018900004fbd10189f3a54fbcf0009f3a54fbce00caf3dd4d5f4027900004d5f100f9f39e4d5ee00c000004d2400240f3dd4d23f011f00004d23c029ff3dc4d23b017000004d23802f0f3d94d23701bc00004d12d003cf3dd4d12a02a9f39d4c9e9012900004c9e60204f3d34c8d1008400004c8ce01fef3d34c8cd007e00004c8ca02baf3d64af7d013a00004af7a02c5f2e84af79014500004af760128f3d64af7002a800004af6f008400004ae4c0204f3cd4ae4b025900004a565
        else
          0x279000055c9d00f9f3b555c9a0262000055c7d00e2f3d855c7a011f0000533c0029ff3ef533bf01650000533bc02e5f3ed533bb01700000533b802f0f3eb533b70240f3ef5304100c000005303e02f0f3ea5303d017000005303a010a00005039c028af3e65039b01150000503980295f2fb50397027100005038500f1f2fb503820290f0044fda10110f0034fd9e028900004fd95010900004fd940289f2f94fd930109f2f94fd92027900004fd7d0279f3a54fd7b00f9f3a54fd7a025900004fd6500d900004fd640259f2f94fd63

private def productPage2 (x : Nat) : Nat :=
  if x < 418480 then
    if x < 414962 then
      0x25700006469900d7f4226469602b6f40f644f901360000644f602b0f40f644f501300000644f201890000603490009f42460346025500005b72100d5f40d5b71e01eff40c5b47d006f00005b47a00d5000058c600255f40258c5f024900005810900c9f3ff58106019ef3ff57c69001e000057c66025a000057c6500daf38557c620255f3fa579e100d50000579de0195f3fa578e100150000578de017000005624002f0f3f25623f0139000055f8402b9f31055f830159000055d1c02d9f3b555d1b0289000055cb50109f30f55cb2
    else
      0x2c5f338662af00840000662ac0204f43a662ab00e30000662a80263f439662a7007e0000662a401fef43a662a300dd0000662a0025df4396629f013900006629c02b9f3386629b01b00000662010030f43a661fe020af43766039008a0000660360269f4366603500e900006603202c5f33766031014500006602e01aaf43765f7d002a000065f7a0265f33765f7900e5000065f760165000065ac002e5f43465abf011f0000655c0029ff434655bf0175f431655ba02810000654f90101f427654f6027d0000654f500fdf334654f2
  else
    if x < 431967 then
      0x25900006975d00d9f3456975a01b0f43a6960100300000695fe002af43a695fc01aa0000695fb00250000695f801a5f345695f700e0000068ddc0260f3c568ddb01b0000068c810030f43768c7e00e90000684cc0269f43f684cb01450000684c802c5f33f684c700dd0000684bc025df43f684bb013aef54684b601390000684b402b9f33f684b301af000068391002ff43f6838e00250000682f001a5f33f682ef0198f43d66851001800006684e008a0000662b8020af43a662b700e90000662b40269f439662b301450000662b0
    else
      if x < 477888 then
        0x29ff45674abf00c00000722c00240f451722bf011f0000722bc029ff450722bb0240f44e71b4100c0000071b3e029ff44d71b3d011f000071b3a0257f4496d5c100d700006d5be012df4406d5bc002ff43d6d40001af00006d3ff0025f4406d3fc01a500006d3fb020af4466c85d008a00006c85a02c5f34a6c859014500006c856008a00006c0dc020af4436c0db014500006c0d802c5f3486c0d700d500006a5580255f4026a55701b000006a401003000006a40001b0f43d6a3ff0030f43d6a3fe00e50000697600265f3456975f
      else
        0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff02e900007a53d0169f3807a53a026f000079f9100eff45779f8e0115f37d79d400295000079d3f0105f43179d300285000079d2f00c00000782c00240f45b782bf0240f45a7794100c000007793e0109f36e75d9c0289000075d9b011f000074ac0

private def productPage (x : Nat) : Nat :=
  if x < 152248 then
    productPage0 x
  else
    if x < 351410 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1b3a9a5268d9c8d29246cd86946a366934a311b319a36f8d968cfaec6cae67d66365433eb01b2899f530d92cc6ff46c90637f2364531bf01b2118df70d8f0c6f906c72637c4363631bd81b1998deb0d8b4c37246c5461b8a362730dbc1b12186dd0d86cbf1c46c305f8da36122fb501b0797da70d830bed106c125f68436032fb3b1b0017d998d7f4becbc6bf45f64e35f42faff1af897d7b8d7acbd5cc6bd05ead835e52f5621aeb1768e0d74cbb4686b9a5d69035ca2eb461ae2174b00d704ba55c6b765c50e35b82e27f1ad9170238d6bcb80fc6b405bb50359d2dd9e
        else
          0x1ba8221af0dd11085a46e82842ca373e4215d1b9da10ac8dce1085446e6a8429a372f40deb1b96206f18dc8cf63346e407b192371d3d8c01b8d1ec5f0dc44eedd46e1c776e2370b3bb691b841ddb28dc08eed746dfe776b236fc3bb511b7c9dda68dbc0e87a46dda743ca36e739b8b1b721cdc18db78e68606db67341c36d839a0c1b6a9cd010db48e68006d9e733ec36c9399f11b631ccf68db0ce67946d80733c236bd399d91b5d1ccea8dab8de6906d566f34436a5379481b511bc9f0da70dac3c6d326d610369636afe1b469a8c88da28d46346cf6694b2367834a55
      else
        if x < 3 then
          0x1c2c225458e14912a1c709e894fe384944a7b1c23225398e1011292c707a89486383744a0f1c1a225038e0b91280c7056893f43825449f71c11224f78e071127ac7032893c63813449df1c08224eb8e0291274c700e893963801449c71bff224df8dfe1126ec6fea8936637ef449a31bf6224cd8df991265c6fc68931e37a7447781bd2223bb0de79119d06f3688cd43795446681bc92232f0de31111bc6f12888ce37834441c1bc0222090ddf5110406ef48880c3774443bc1bb8a21d90ddad10ec06ed08874c37624438c1bafa21c10dd7110e006eb2886ec375344368
        else
          0x1cc3a32e00e611196f872fc8c9ee397b464ef1cbaa326f8e5c91935c72d88c9763969464b31cb0232518e5751926c72a88c92e39514648f1ca4232458e5151921c72848c906393c4647f1c9ca323b8e4cd1916c72608c8a6392a4644f1c93a32238e35918e6071a68c72c38cd4638c1c65231c50e31118da071828c6cc38be4635c1c5da31ad0e2d518d4071648c69c38a9463471c53231a20e28d18d0871408c67e3897462331c4a231180e245188b8711c8c4563888462271c42a310f8e1e516a4070ec8b50c386d44aab1c35225518e19112a7c70c28952e385b44a93
    else
      if x < 6 then
        if x < 5 then
          0x1d2e23ea40e9651f51874ac8fa783a5347d3a1d26a3e998e9291f4ac74828fa4e3a3e47d241d1da3e910e8e11f47c74528f4323a2647a151d1023d008e8751e7f474348f3e83a17479f21d0a23cf40e8451e79874108f3ba3a05479d91d0123ce80e7fd1e73873f88f38839f9479c21cf9a3cac8e7c11e55473d48e82039e7474061cf0a39640e7791cb1873b68e57839d8472ba1ce9239598e73d1caac738c8e54e39c3472a41ce0239510e6f51ca7c736e8df9039b446fc61cd8a37de0e6b91bee873508df6039a546fae1ccfa37d20e6711be8873208ddb8398d46ed2
        else
          0x1d97258710ecad2c378763e960323b1c4b0151d89a56040ec412b014761a958023b0a4abfe1d822548a0ec052a42875e4910803aef4883e1d762441e0eba5220d075cc910643ae3488301d6ea43198eb69218ac75ae90c4e3ad44861e1d67242dd8eb2d216cc759090b5e3ac5485a71d5fa40000eaf11fff4756c8fcba3ab347e591d5823f280eab51f93875548fc883aa747e421d50a3ed40ea791f69875368fb383a9847d9a1d4923ec98ea3d1f62c750c8fb0e3a8347d841d4023ec10e9f51f5fc74ee8fade3a7447d671d35a3eb00e9a11f57874ca8faa83a6247d52
      else
        if x < 7 then
          0x1e0325df00f00d2ef587800977a83bfd4bbca1dfa25dd80efc52ee9877d6974723be84ba351df2a5d160ef892e8a877b8971b83bd94b8da1deb25c688ef4d2e3347794971583bc74b8aa1ddf25c2c8eeed2e154776a970983bb24b84a1dd625c200eea52e0f8774c970683ba34b8321dcea5c038ee692dffc771c96d9e3b8b4b6c71dc2a5b0d8ee092d84c76f896c1e3b794b6071db9a59140edc12c89876da964383b6a4b21a1db2259080ed852c83876b09640e3b554b2041da9259010ed3d2c7fc7692962783b464b1321da0258980ecf52c4987668961ce3b314b0e4
        else
          0x1e70a863d0f379431c079b6a18dc3cd250c4c1e67a86250f319422407986a110c3cbd508681e5d284330f2d14040c7962a01f43cab4f47c1e5427a3d0f27d3647079389b2343c964d8981e49a6c4b0f24136230791a9b1143c874d82d1e4226c148f1f935de878f09aee03c754d7661e37a6b458f1b135a0c78d29ad003c664d6761e2ea6a440f169351f878ae9a8f83c544d4721e25a6a380f1213519878849a7603c3f4d3a61e1ca69a60f0d934d28786097c283c2d4be0a1e1525f040f09d2f7f8784897bf83c214bdf21e0c25ee60f0552f708782497b803c0f4bdb6
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1edcaf56e0f6d97ab687b60bcf5e3dad5e7a71ed3af2d00f691796587b3cb09b83d9b584da1ec92c25c8f63d612d47b0cb02983d835814a1ebd2b41e0f5dd5a0e87ae8ad0643d6e568301eb5ab4130f59559db47ac4aced23d5c566ec1eacab3710f55959b7c7aa6acdae3d4d566b71ea3ab3568f51159aa47a76abd383d3855e9a1e97aaee20f4b1577087a52abb703d2655db61e8eaaed60f469576a87a28a2c923d11516451e8728b1e8f42d458e47a0aa27e83d02513ea1e7fa89f30f3f144f7079f2a27a43cf350cbb1e78286598f3b5432c079d4a194c3ce450c7c
        else
          0x1f3fb66558f9f1b328c7cecd993e3e736cc971f36b661e8f9a9b30e47cc8d97ba3e616cbd91f2db61700f961b0b587c9ec97c83e4c64be21f24b25ec0f91992f587c86c97983e4064bca1f1eb25e40f8e992f007c6ec977c3e316499b1f17324c98f8ad9263c7c50c930e3e2263b421f0fb1d9c0f8718ecb87c2cc72323e13639151f0831c860f8358e4247c0ec0f803e04607b61eff303cd8f7ed81e4c7beac0f203df2607861ef62fb3e0f7a57d9e87bc6beb7a3de05f5b91eed2faaf8f75d7d55c7ba2bea5a3dce5f5291ee42f5b60f7157ada87b7ebd5d03dbc5eae6
      else
        if x < 11 then
          0x1fc0b96c68fdf9cb6247ef6e5b023f7872d7d1fb93960a0fdbdcb0347ed8e58123f66717541fb1b8ba90fd69c51847eaee28ba3f54714541fa8b8a290fd2dc4a107e90e24f43f3f6f8281f9e37c128fcd9b93c07e66dc9dc3f306e4e51f96b72708fc9db8e307e48dc7043f216e37f1f8f371bb8fc61b88507e2adc4243f0f6dfc81f8636fe30fc25b7ef07e0cdbf743f006df141f7eb6f890fb89b79247dbedbc8a3ed96de3d1f6b36f1c8fb29b78947d8edbc423ec16de0d1f5f36f048fa75b73e47d34db9ea3e946d35c1f48b69ad0fa2db36407d10d9b0c3e856cd82
        else
          0x20253b7b51011ddbd808088edeac403e76e91201dbb746900e1dba14806aedd02402f769bf20163b4db900a5da6c8804ced35040237699e200ebad5e90069d6ae48028eb3684011759b22005bacb010021d65788004eb2a83fff759521ffb3ab1e8ffcdd58e47fdaeac023fea755fd1ff3baafa0ff91d57c87fbcea1583fdb750a21fec3a84f8ff55d425c7f9ee9da83fcc74ed21fe03a5800fef5d2bd87f6ee74503fb473a251fd7397518feadcba6c7f50e5d303fa572e8e1fcfb97458fe71cba0c7f32e5d003f9672e761fc8397360fe35cb9947f14e5cc23f8472d94
    else
      if x < 14 then
        if x < 13 then
          0x2095c0e6b104a207334824b03992411f7ee20208e3f70b10465fb850822cfdc14410d7ede420853f6ed1041dfb7608208fdb9c40fb7ebec207c3f5f4903d5faf9481e4fd7c440ec7ebc82074bf5df10381fa49081bafd24440d77e8a0206a3f44f10339f9a708196fcd3440c87e6902062bf347102fdf91a08178fc8cc40b67e16c2059bf0b1102a9eff10814ef7f74409b7be89204c3df4290249ee6d4811ef736240897b89820433dc47101ddecedc80e8f676840717b3b220373d9d790195ddeac80c4eef44405c7707f202cbb83b90159dc1c880a6ee0d040507705e
        else
          0x2115485271089240b50844320594421b8ffec210c47ff11084a27e30841f13f04420989c04210344e011080226e0083fb136fc41f78995820fa44cab107c62653083dd1329241e88890820f2c44831077e2153083b910a8441d68850420e9c427d106a616a90834d0b53441a085a9820cec2d471065e0f880832907c3c418e83dfc20c5c1efd106160e7ac8305073c6417c822d820bcc116b105c20845082db0421441678205f20b24102b905860815082bd04094415881f1b20aac0f8990532078b0829303c44413d81d54209d40ea9904de07548826903a94412e81cd8
      else
        if x < 15 then
          0x217cd44a910bce9fca485e14fe4a42eaa15e42173d0aed10b868483085bd4240442d89f960216acfcaf10b3e7e4f085993f27442c69e7632161cf3ad90af679cfc85753ce6e42b49e71c2158cf38910aae78ac485513c55a42a59e2a421514f15110a7278a6485333c52a42939dcc021484ee5b10a36772d085153b95442849d9692140cecb2909ee75a7084f13ad2442729789c2137cbc4d109b25e24084d32f11c4266978842131cbc41109765de2c84b52ef064254943802128ca1bf1092e50dd08491286e4424292704211fc937d108da42ca084672164c422d90a50
        else
          0x21eed865310f46c2bd0879d615d443cbb0ae821e45856f10efec2b708779615a443b9b0ad021db5856310ec2c2a50875b6151443aab0a8821d3d853f10e86c2920873d6148a439bb0a3c21cc5851d10e4ac28d0871f61454438cb0a2721c4d850f90e0ec274087016139a437db09c421bd584e110dbac269086d7613424368b099d21b2d84cd10d7ec265486b9613224356b098c21a9d84c110d36c25708695612a44344b095021a0d84a310c9abe30086475f17c431daf69b218d57b4990c52bc27086235e124430baef792184577ba90c0aa258085ff512bc42fca8954

private def refPage1 (x : Nat) : Nat :=
  if x < 20 then
    if x < 18 then
      if x < 17 then
        0x2257ddbeb112a6ecb10894d7657444a3bb2b822505d9571126aec350892f761a24491bb0bc22475d85c91222ec264890b7612a4473b689c22385b449111aada24088cf6d10c4461b4e74222f5a7351116ed399888ab69cb84452b4e522227da72711126d32a4888d6994a4443b4c9d22205a64c910ead1da0886f68ecc442eb3e832215d9f3d11096cec90884567634441fb3b18220e59d871105acdc0c882766df64410b36f82206d9b771102acdbb0880f66dc44401b0f7121ff587b690fe2c347087eb61a2443f2b0d1021f7d868310fa6c32f087cd6196443e0b0cb0
      else
        0x22c56185a1161f0c2c88b0986160457ec2eb322bde1755915e30ba9c8aeb85d3e456fc2e3b22b661719915a70b8bc8acd85c4e4560c294422aee149d1152f03c9c8a9181e3e4536bca7b2299de539914c2f29c08a5b794cc4527bc8b422925e45511462f1f608a2b78fac450fbc7cc22865e3e51141aef1f08a07778ea4500bbc71227d5de34113deef19889e9778c244eebbc532275dde25913a2ef11889c57786844dfbbc2d226e5de149135aeefc089a7777dc44d0bbbe52266dddf09131eeeea089897774c44c1bbb9d225f5ddcc912e2edfac896b76fc444b2bb7e0
    else
      if x < 19 then
        0x2326e6e389191f36e108c899b704463ecda65231de6d30918cb28a808c5f9452c462cca2942314e51451189b28a208c47944fc4620ca27c230ee51391185f289608c299449c4611ca24c2307651211182f289008c119446c4602ca0bc22ffe505c917f3282c08bf39415c45f3ca04822f86501f117ab280f08bcf9406445e4ca03022f0e50131176f274608bb193a1c45d5c9d0c22e964e8111733273108b939397445c6c9cb822e1e4e57116f7184f08b758c26445b4c613022d8e3093116a3175b48b4b8bad2459fc375122ce61ba6916670dd008b2186180458dc30be
      else
        0x2389ef41a11c437a0c88e0fbce884704de742237f6f33811bef799988debae41846f2d72022377eb90011bb35c7d88dd3ae3e846e6d71ea23706b8ee11b775c7488db5ae3a046d7d71c62368eb6fc11b3b5b7b88d97adbd846c8d6de2236169f8a11aff4fc488d73a7db046b6d3ed6235867dca11ab73ee488d559f71046a7cfb86234f67ba411a6f3dcf88d259c070468fce02e2344e701611a1b380888d079c0404680ce016233d66fe0119df37ed88ce99bf684671cdfaa2335e6fd4119a337e788ccb9bf384662cdf92232fe6fc81197337e188cad9bd184650cdc75
  else
    if x < 22 then
      if x < 21 then
        0x23f2f854411f8bc2a1c8fb9df1c647d9ef8db23e877c5f91f37be2f08f95df17447c7ef8b723df77c3b91eefbe1cc8f71df0de47afef82f23d677c1611ea7be0a88f4ddf04e479def37f23cd779bb91e5fbcdcc8f29de6de4791ef36b23c5f40ef11e23a074c8f0bd0396477fe76c023be73b5f11de79dad08eedced644773e76a823b873b5311dab9ce1c8ecfce6fe4764e737e23adf2ede11d63976c88ea5cb4e8474fe5a6a23a4f2d3411d1b969788e81c1cf0473de0e6e239d7073611cdf839888e63c1ca2472ee0e4d23947057211c9782b888e3fbe05e471cdf027
      else
        0x24639677112304b3b80917c59dac48ac209db2454904e99228c4958c914024ab6489711d78244a08eb71222c29480911014a3c48820831b243f84189921e41d4f090ec0ea6448730752f243803a93921a81b69090ce0db34486106aa4242f0354d1215409b0090a404d7c484c01e8c242480f451210c05d50908002ea4483a0161f241b80b0b920c40575c905c02b9e482801577241280ab79207be6d009037f367c4818f9b34240afcd991204be6ca0901ff364c4809f90c424037c85d1200fe42e09001f215c47faf0ad423fbf856911fd3c2b208fe3e158c47e8f0a8f
    else
      if x < 23 then
        0x24c69c70e12628e3868930871566498138aab24bd9c468125e0e233892e4671e8496f338ea24b3194141258cca09892c065038495d3281a24ad194081255cca038929c65008494b3280224a4193fc12514c9fd8927e64fd8493c327ea249c993f0124d8c9f78926664fa84930327d22495193019249cc97ec924264158491e320a2248d9905012460c8258922a6412849123208a248618f3c12424c79b8920c63cd8490331e62247e98820123e8c40f891e86028048f13013e247718098123a0bfbac91ca5fdc648e22fedf246f97f6b92358b4f2c91a65a78648ca2ceec
      else
        if x < 24 then
          0x25282b41a129355a0c8948eaa3884a44551ba2520aa8dc128f9546b89470902884a354813a25192409b128b11f00494528f7fa4a2647bf52511a3df8928751646094348b21c4a174590c250a22c811283910a509416885244a08442882502a2143127f0fc02093f27e00c49f03ec0324f69f600127a8faff893ce7d7f649e13c62024ef1e30f12760f185c93aa78c1e49cf3c20424e61e0fd12718f07d49386783e249c03c1e824de9e0f3126dcea65093687532449ae3a58324d59d2bd92694e3990934471cc4499f38e5824ce1c72b12658e38d0932671c64499038e24
        else
          0x12a85bbedc953cddf5e4a986deb3254ab6f5592a3db5f049518daf7a4a866d7912541b6bc812a01b5e3494f4d10804a776883e2538b35e2129b99aee894d0c31aa4a65618d1252faf02012971780f894acad0804a535683e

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

def db : Database := MinorProducts.database 62558 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1171).map item

theorem count : rows.length = 1171 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 2,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4575,[(62602,false),(60504,true)]) ∧
    item 1 = (4576,[(62605,false)]) ∧
    item 7 = (4588,[(63605,false),(62130,true)]) ∧
    item 14 = (4601,[(64635,true),(60646,false),(62133,false)]) ∧
    item 319 = (5098,[(103112,false),(2,true)]) ∧
    item 1170 = (6368,[(501053,false)]) := by decide +kernel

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
    MinorLinks.extend,MinorDictionary2021.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62558 := by
    by_contra! h
    rw [MinorDictionary2021.outside _ (Or.inr (show 62556 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts2021

-- cert35 section ProductTrace2021
-- Generated by generate.py from 2021 and model.py.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts2021

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4575. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace2021
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts2021 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 7 then
    if x < 3 then
      if x < 1 then
        0x14c4be12f40520144050013c4bc013804d013004b12ec4ba012804912e4048011c4b801180450110043010804112dc04000fc03e00f403c00ec4b612d44b400e803912cc03800dc4b200d803500d04b112c003300c84af12b84ad12b003100c002f00b84ab00b402c12a802b12a44a800a802900a0027129c0260094024008c4a60088021008001f129401e007401c006c4a4128c01a00644a2006001700580151284014004c01200444a0004000f127c00e003400c127849d127049b002c00a12680090020499001c00612600050010497000c002125849512504930004000
      else
        if x < 2 then
          0x13d409c026c09a02644f4026009713cc4f213c409602544f013bc094024c4ee024809113b4090023c4ec023808d13ac08c022c4ea022808913a4088021c4e80218085139c084020c4e60208081139408001fc4e401f807d138c07c01ec4e201e8079138407801dc4e001d8075137c4de13744dc136c4da13644d8135c4d613544d4134c4d213444d0133c4ce133407401cc4cc01c8071132c07001bc4ca01b806d132406c01ac06a01a44c801a0067131c06601944c6019006301880611314060017c4c4130c4c2017805d017005b01680591304058015c4c012fc0560154054
        else
          0x3840e0037c0de14c052f03740dc036c0da03640d814b80d7035852d03540d414b00d303480d1034052b033c0ce14a852903340cc032c0ca14a00c903200c7031852703140c414980c30308525149052303040c014880bf02f852102f40bc14800bb02e851f02e40b8147851d02dc0b6147051b02d40b4146851902cc0b202c451802c00af145c0ae02b451602b00ab1454514144c5121444510143c50e143450c142c50a1424508141c5061414504140c502140450013fc4fe13f44fc02a80a913ec0a8029c4fa02980a502900a313e40a202844f813dc0a0027c09e02744f6
    else
      if x < 5 then
        if x < 4 then
          0x4d855b156855904d4134156013304c855704c4130155812f04b812d04b055504ac12a155055304a4128049c12615481250490551048c122154054f0484120047c11e153854d153011d047054b152811b04681190460549045c116152054715185450454114044c1120444110151010f043810d0430543042c10a0424108150810704185410414104040c102040410015000ff03f80fd03f053f03ec0fa14f853d03e40f803dc0f614f00f503d053b14e80f303c80f103c053903bc0ee03b40ec14e00eb03a853714d80e903a00e7039853514d053314c80e50390531038c0e2
        else
          0x638583063418c062c18a1608189062018706181851604184060c1820604580060017f05f817d15fc57e05f017b15f457c05e817915ec17805dc57a05d817515e417405cc57815dc17205c457605c016f05b816d15d416c05ac57405a857305a416815c81670598165059057115c01630588161058056f15b815f057856d057415c15b015b056856b0564158055c156055415415a8569054c152054415015a0567053c14e053414c1598565052c14a1590149052014705185630514144050c14215885610504140158055f04fc13e157813d04f055d04ec13a04e41381570137
      else
        if x < 6 then
          0x7945ac07901e316ac1e207841e016a81df07785a907741dc16a01db07685a707641d816981d707585a516901d507501d307481d107401cf07381cd168c1cc072c1ca07245a207201c707185a107141c4070c1c216801c1070059f06fc1be16781bd06f059d06ec1ba16701b906e059b06dc1b616681b506d059906cc1b216601b106c01af06b859706b41ac16581ab06a859506a41a81650593069c1a6164859106941a4164058f068c1a2068458e068019f163419e067458c067019b0668199162c1981628197065858916201950650587161819306481910640585161018f
        else
          0x8c85df08c4230177822f08b85dd08b422c17705db08ac22a176822908a022708985d90894224088c222176022108805d717585d5087c21e175021d08705d3086c21a08642181748217085821508505d1084c21208445d0084020f083820d08305cf082c20a08245ce082020717345cc08182050810203172c20208045ca172420007fc5c807f81fd07f01fb171c1fa07e41f807dc5c607d81f517141f407cc1f207c45c407c01ef170c5c217045c016fc5be16f45bc07b81ed16ec1ec07ac5ba16e45b807a81e916dc1e8079c5b616d45b416cc5b216c45b016bc5ae16b41e6
  else
    if x < 11 then
      if x < 9 then
        if x < 8 then
          0x182c2860a1460a0a1028318242820a046080a0027f181c60609f827d181427c09ec27a09e460409e0277180c60209d8275180460017fc27409cc27209c45fe09c026f09b826d17f426c09ac26a09a45fc17ec268099c26609945fa17e4264098c26209845f8098025f17dc5f6097825d17d425c096c5f40968259096025717cc25609545f2095025317c45f0094825117bc5ee17b4250093c5ec093824d17ac24c092c5ea17a45e8179c24a0924248091c5e6179424609145e40910243090824109005e308fc23e08f45e208f023b08e8239178423808dc23608d42341780233
        else
          0xb5c63a0b582d518e42d40b4c6380b482d10b402cf18dc2ce0b346360b302cb18d42ca0b246340b202c718cc2c60b146320b102c318c42c20b046300b002bf18bc2be0af42bc0aec62e0ae82b918b42b80adc2b60ad462c0ad02b318ac2b20ac462a0ac02af0ab82ad0ab02ab18a42aa0aa46280aa02a7189c2a60a946260a902a318946240a882a1188c2a00a7c6220a7829d188429c0a6c6200a68299187c2980a5c61e0a5829518742940a4c2920a4461c0a4028f186c28e0a3461a0a3028b1864618185c6161854614184c6121844610183c60e183428a0a2460c0a20287
      else
        if x < 10 then
          0xca8329199c3280c9c6660c983251994664198c66219843240c8c6600c88321197c3200c7c31e197831d0c7031b197431a0c643180c5c65c0c58315196c65a0c5031319643120c443100c3c6580c3830d0c3030b0c28309195c3080c1c6560c183050c1030319543020c046540c002ff194c65219442fe0bf42fc0bec650193c2fa0be42f80bdc64e0bd82f50bd02f319342f20bc42f00bbc64c0bb82ed0bb02eb192c2ea0ba42e80b9c64a19246480b982e50b902e3191c2e20b846460b802df19142de0b746440b702db190c642190464018fc63e18f463c0b682d918ec2d8
        else
          0x1a3c3820e043800dfc37e0df468e0df037b0de83791a343780ddc68c0dd83750dd03731a2c3720dc43700dbc68a0db836d0db036b1a2436a0da46880da03671a1c6860d983651a143640d8c3621a106830d843600d7c35e0d746820d7035b0d683591a043580d5c3560d546800d5035319fc67e19f467c19ec3520d4467a19e467819dc6760d4034f0d3834d19d434c0d2c67419cc6720d2834919c43480d1c6700d183450d1066f0d0c3420d0466e0d0033f0cf866d0cf433c0cec66c0ce83390ce033719ac3360cd43340ccc66a0cc83310cc032f19a432e0cb432c0cac668
    else
      if x < 13 then
        if x < 12 then
          0xf7c3de0f743dc1ac83db0f683d91ac43d80f5c3d60f543d40f4c6b00f483d10f406af1ab83cf0f386ad0f343cc1ab03cb0f286ab0f243c80f1c3c61aa83c50f106a90f0c3c21aa03c10f006a71a983bf0ef86a51a903bd0ef06a30eec3ba1a883b90ee03b70ed83b50ed06a10ecc3b20ec43b01a803af0eb83ad0eb069f0eac3aa1a783a90ea069d0e9c3a60e943a41a7069b0e8c3a21a686990e843a01a6039f0e7839d0e706970e6c39a0e643981a583970e583950e503930e486950e446940e4038f1a4c38e0e346920e3038b1a446900e283890e203870e183850e10383
        else
          0x10cc43210c44301b7842f10b842d10b06dd10ac42a1b7042910a04271b6c4261094424108c6da1b6442210846d81b5c420107c6d6107841d1b546d41b4c6d21b4441c106c6d010684191b3c6ce10604171b346cc10584151b2c414104c6ca1048411104040f1b2440e10346c8103040b1b1c6c610284091b14408101c6c410184051b0c404100c6c210084011b044000ffc6c00ff83fd0ff03fb0fe83f91afc3f80fdc3f60fd46be0fd03f30fc83f11af46bc0fc03ef0fb86bb0fb43ec1ae86b90fac3ea0fa43e81ae06b70f9c3e60f946b61ad43e40f8c3e20f846b41acc3e0
      else
        if x < 14 then
          0x1c04490123c700123848d1bfc48c122c48a1bf848912206fd121c4861bf048512106fb120c4821be8481120047f11f86f911f447c11ec47a1be047911e04771bdc47611d447411cc6f611c847111c046f1bd446e11b446c11ac6f41bcc46a11a46f21bc4468119c46611946f011904631bbc46211846ee118045f1bb445e117445c116c6ec11684591bac458115c6ea115845511504531ba44521144450113c44e1ba044d11306e7112c44a1b9844911206e51b904471118445111044311086e31b88441110043f10f86e110f443c10ec43a10e44381b8043710d86df10d4434
        else
          0x7021248491

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 3 then
    if x < 1 then
      0x518814240500813c404e10134404c1012c404a1012440481011c40461011440441010c4042101044040100fe203f080fa203e080f6203d080f2203c080ee203b080ea203a080e62039080e22038080de2037080d84035100d04033100c66030900be402e180b4402c880b0202a200a440288809c6026880946023d408d202250085401f60075801cc8071201b8c06b301a0c0662018cc0612017c805d2015d8054301488050201298044600fd4039600dc8033400b5802760090c0213007c801d2006c801830054c01140035000a3002080062001080004
    else
      if x < 2 then
        0xa81029c40a61029440a48829020a31028840a110280409f88279509d50271409b142675098d025b80955825140935024940915023f608e58233608bd022b4089d02252088c82212087502158083602058080501fd407dd81f3407bd01eb4079581e14077501db2076481d54074501cd4072501c54070501bd406e501b5406c501ae306a901a64068901a020678819c20668819820658819420648819020638818c206288188206188184206088180205f8817c205e88178205d88174205c88170205b1016840589815e40569015640549014e4052901482
      else
        0x1120844621110844221100843c410e10433510bd042b4109d04234107d04169103a040951015040050ff103f840fd103f040fb103e840f9103e040f6983d640f4903ce40f2903c640f0903be40ee903b730ecd03af40ea583a630e89039e40e69039460e39838a40e19038150ded837560dbd836b40d9d036340d7d035b40d5d035340d3d034b40d15834140cf8c33a40cd1832e60ca1832440c81031c40c61031080c29830460bf982f860bd102f040ba982e460b8102dc40b6102d440b4102ca60b1902c420b0882be40ae902b640ac182ac40aa102a44
  else
    if x < 5 then
      if x < 4 then
        0x16b485ab216a485a72169485a141675059941655059141635058941615057f615ed0577415cd056f415ad056831589855c615598550615310548415110540414f10538414c9852e414a9052821491052221480851c414610514414488510214310508414188502413f184f8413cd44ed613a504e54138504dd4136c84d74134584cb6131d04c52130c84bf412ed04b6512c544ad4129d84a34127d049d2125d849341244848d412214482611f90478611d10472211c0846e211b0846a211a0846621189045e41170845a21159045241140844e21130844a2
      else
        0x1ca1072441c81071c41c61071441c3d470a51c1546ff61bed06f741bcd06f121bbc86ed21bac86e741b8d06df41b6d06d651b4906d021b3106c661afa06ba41ad186b041ab106aa21aa086a261a71869661a41868a61a11867e619e90676419c9066e419a9066641989066021978865c21968865821958865421941064c419210644418fd463b418dd0633418bd062b4189d06234187d061961855060f6182d0607417fe05fb417dd05f3417bd05eb4179d05e34177d05db4175d05d34173d05c96171505c1416f505bb216e485b7216d485b3216c485af2
    else
      if x < 6 then
        0x22f488b9422d508b3222bd08ad222a508a542281489c42261089622249088e42229088642209087e421ddc871621ad886742190c8604217108584215108513213508494210d883e520e90832820b9082c220a1082442081081a62059081242039080c2202108044200107fc41fd207ee61fa187e441f8107da61f5907d241f3907ca41f1187be61eda07b331ebd07ab41e9d07a521e6e879381e35878941e0d877d61ddd877341dbd076d21da5076541d81475c41d5d475251d39074c21d28874821d18874241d00873e21cf0873a21cd1873041cb8872c2
      else
        0x2641098c42621098442601097c425e10974425b9896862591095f52565895362544894d42525094542505093d424e50933624bd092b42495891e724690916424490910224220902623f188f4823c108e88238988de4236908d55234c88cf4233488c94231508c32230488bf2

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0xeeae88a74c4539a229cb114e28769e03b89a212a910953884a844253e1dbe81094c884a5c425222128f0edd8076e0c412622092f1049488249c3b23c1da830ed4b0769e43fb421fd9f0ec840769ec3f9c21fcdf0fe6c87f35c3b3d01da790fe6987f3343f9961fcc50ecc307f2ac3f94a1da400fc7987e3b43f1ec1d8e90ed0d07685c3b1c81e5f70f2cb07cda43e6ce1e5f20f91887c8bc3b3981f0eb0f8728763143b30c1d91f0f62d87b1543b1541eadb0f56a8763f83b1ca1d8c60ec588763783cad61e5860ec5f87a46c3d22a1d8aa
        else
          0x148438a4204520fe1deb00f16b876d103c4ce27cf913e7b89f3c44f9de1e14213e7489f39c4f9c227cdf0f12e0777ac3c4201e0db135f889afbc3b4f01e0db133d9899eb43bcc01e0e11335d899ad44cd66266ad13355899a943c0481e0db13350899a7c4cd322669713348899a3c3beec1da1b0f0430767343c010251191288b8780204a1b6250d50eff1091d6c48eaa2475e0ef5487645846cc22365f0ef3b0763fc3bcac1de2f0ec72079d743cad41de23118c888c63c46312231870eec808c5e4462ee1de0c0f3a588bcf83bbbe1d8c6
      else
        if x < 3 then
          0xec588001a8000be1d8b00ec58800178000a61d8b00ec588001483b162000460ec588000e83b1620002e0ec588000883b162000160ec558b69445b49e000d8000248b668c5b33a1d8aa0001e8b666c5b32a1d8aa000668b612c5b08a1d8aa000548b604c5b01a2d80b16c028762a8000f22d7d316be68762a8000da2d7cb16be28762a8000aa2d7b316bd68b5eac5af4a1d8aa0001e8b5e6c5af2a1d8aa0000c8762a83b156000180f27f8b03c4581de2c0e9160738b0384581be1e3a80f1088acfcc567da1e49e0f4408795a83c6a629089
        else
          0xec588b71cc5b8da002260ec588b71ac5b8ca0021a0ec588b718c5b8ba0020e0ec588b716c5b8aa002020ec588b714c5b89a001f60ec588b70cc5b85a001c60ec588b702c5b80a0018a0ec588b700c5b7fa0023e0ec588b6fec5b7ea002320ec588b6fcc5b7da002260ec588b6fac5b7ca0021a0ec588b6f8c5b7ba0020e0ec588b6f6c5b7aa002020ec588b6f4c5b79a001f60ec588b6f0c5b77a001de0ec588b6eec5b76a001d20ec588002f8001661d8b00ec588002c83b162000a60ec588002683b1620008e0ec588002083b16200076
    else
      if x < 6 then
        if x < 5 then
          0xec64800f80001aa1d8c6000648763183b192003c80002e876318000a21d8c60ec64800d400008a1d8c60ec64800d10000721d8c60ec64800ce00005a1d8c6000108763183b192003200000a8763183b19200314000fb8bb4445da1e1d8c4000f58bb4245da0e1d8c4000e98bb3c45d9de2ece9176738763100038e2ece11766f876310003762ecd91766b8763103b18a2ecdb1766a8006e80038e2ec211760f8763103b18a2ec231760e8007183b18a2ec1b1760a8006e80032e1d8c40ec628006580025a2e70b173828762f83b17e000d8
        else
          0x17a8c8bd45c3b1a8000790ec6a076354000f01d8d517a498bd234000301d8c7177408bb9fc005382edfb176fa8007443b18c2edeb176f28006e43b18c2edd3176e68006543b18c2edc3176de8007743b18c1d8c9176e18bb6f4009b82edbb176da8007443b18c1d8c9176dd8bb6d4009a02edb3176d68007143b18c1d8c9000e28bb6b85db562eda5000dc8763185db262ed8d000ca8763185db162ed85000c48763180023a1d8c6000888763183b19200410000828763183b192004040007c8763183b192003f800076876318001c21d8c6
      else
        if x < 7 then
          0xec6d0006e45fc362fe150ec6d07636c5fc322fe17000dc0006543b1b41d8dd0024a07636c003281d8db17e088bf03c000281d8db17e008beffc5f7f22fbf717df88befbc000b82fbe917df3800d445f7c22fbdf17dec8bef5c3b1b81d8db17df48bef9c5f7c22fbdf17dec8bef5c000a01d8db17dc88bee3c000281d8d517c058be01400258000b517b988bdcbc5ee522f7270ec6a0763545ee462f71d000540002745ee322f7170ec6a0763545ee362f7150004e0002d45ea622f52f17a948bd49c3b1a8000a917a908bd47c3b1a80009d
        else
          0x9c87640860b023057f182bc8c15dc3b1d01d8e7182bc8c15dc60af81d8e7182c08c15fc60ae8304231820e8c106c6082a1d8e6181e98c0f3460796303c50ec7307637c600022ffff0011f07636c5fdd22fee717f708bfb7c5fdb22fed70014807636c5fce22fe6f17f348bf99c003a0001c517f318bf9743b1b4001b917f2d8bf9543b1b41d8db17f2c8bf95c00370001a117f258bf9143b1b4004dd17f208bf8fc5fc722fe370ec6e07636c5fc822fe3f17f1c8bf8dc003b81d8db17f188bf8bc5fc522fe27000e80007145fc462fe1d
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xec858c960464afe32579192bb800a70004f23255b192aa876428004aa1d90a0ec868015506491632485000c4876428648263240d000ca8764286481632405000c48764280046632171190b78c85a4642ce1d908001138c8584642be1d9080010d8c8564642ae1d9080ec848c856c642aa0021a0ec848c834c6419a001960ec848c832c6418a0018a0010d8c82646412e1d9080ec848c826c6412a0021a000fb8764203b212001f6000cb8c80446401e1d908000ae8c756c63aaa1d9020ec818c756463aae0015c000b48c6d8c636ba1d902
        else
          0x248cdf2c66f8a1d91e0ec8f8cde2466f0e0000c0ec888ca58c652ba3295b194aa8ca54c6529a0025e194998ca4b46525632925002a38764383b22232933194968ca4ac6524a00246193f58c9f940093e327e3193ee8764383b222327eb193f28c9f8c64fba0019e193e58c9f140090e1d90e0ec888c9f2c64f8a00186193688c9b3c64d92326c7000938764403b21e325e9192f38c978464bbe0037e192e48c971c000ce1d9100ec878c972464b8e003660000f8c964464b1e1d9100ec878c964464b1e0031e000098c962464b0e1d910
      else
        if x < 11 then
          0x12f0d76246bb0e005470eca607652c6bb1235d87001230d6c2c6b60a001270eca50765346b61635b050021307652c6b5e235aef0006f0765146ac06355fd0011f00064c69b5234da70ec9c000ff4676d233b670ec9007647c676d233b670007e07647c6762233b0f19d848cec1c001981d91f19d648ceb1c001381d9210002a8ce9400009233a4b19d22876478002ba339b319cd68ce6ac6734a1d91e000548ce16c670aa3385319c268764783b2423385b19c2a8ce14c6709a003a80004e8ce12c6708a1d91e0ec908ce12c6708a0039c
        else
          0x1d5c3800f18003a639ad31cd668766183b312001d31cd6800071c7359639ac50ecc307661c7349239a470010d0007ac733e6399ed1ccf58e67943b30c1d989000e98e67383b30e399c91cce38007180007a394691ca338766103b306394691ca33800cf0002d2393d91c9eb8e4f447279e1d9840ecc18e4f64727ae393d11c9e78011a0002ba393c91c9e38766103b306393c91c9e38011706c8623642f1b2148d909c3b2a01d9511b1518d8a746c5263628d1b14c0d774c6bb9a35dcb1aee2800a9c3b2941d94b1aed48d769c6bb4235d9f
    else
      if x < 14 then
        if x < 13 then
          0x2193f90ca10862264310d2188590c4143b4441da1d213bd909dd484f00426112130790982484c0e1da1c000f99014ac80a4a1d9f20ecfa90144c80a1a004fe000f990142c80a0a1d9f21fcd48fe69c004f21d9e8000e28fe4a47f24e1d9e80ecf48fe3ac7f1ca00188000e28fe3247f18e1d9e80ecef8fc9247e48e0015c0ecef8fc7c47e3de3f1e91f8f38004b0002ba3efcb1f7e2876778001523ee6b1f732876778004a63ade91d6f3876660004be3add11d6e78766603b32e3add11d6e7801578757123ab87000638766603b32e3ab89
        else
          0x24a138008503b506001f00ed418007903b5064941924a0b8006d03b5064940924a038006d03b506001900ed418006103b506001300ed418004903b506000d00ed418003103b506000700ed418001903b506000100ed3f924d449269e005be0ed3d9233a4919ce001b80ed3c80134c9121648905244800769e4910e64886d001190769e4910d648865001130007ac91052488270ed3c0006ec90fd2487e70ed3c0005a4903d6481e50ed3910ca648652e432912194790ca248650e432812193f8768903b446432992194b90ca448651e43281
      else
        if x < 15 then
          0x264cc93265c993381dac32648493241c992024c8ff26486076b0c990124c8072640600074c974724ba370ed5c0006bc3b5704b84125c1f80020c970724b8370ed5c00048496e064b6fd0ed59076acc001e01da97252b89295bc005c0498a124c4f9262649312e1da8c0ed44925ecc92f5a497ab24bd2800450000aa496b924b5b876a200016a4953124a979254a492a4e1da880002a9252e49296e1da8800018876a203b5120003000158876a083b506002b00ed41800a903b506002500ed418009103b5064943124a178008803b50649429
        else
          0x27ad293d66c9eb2a4f5a00ed7e93d3ac9e9ca4f4f027a3093d17c9e8b24f4570ed7e076bf49e2564f1252788d93c4549e2401daef27394939c9c004c01daef2733c9399dc003a0004dd273209398fc3b5e01daef2731c9398dc003a0001ad0ed77076bbc9c8524e42700010076bbc9c8024e3ff271fc938fdc000b81dae9270399381b49c0d64e065000ba0002d49be724df370ed740002443b5d01dae900048076ba49b9564dca500012076b3c9a2e24d16f0017013270c9937a4c9bb264da876b08993664c9ad264d59326943b5841dac3

private def payloadPage1 (x : Nat) : Nat :=
  if x < 23 then
    if x < 19 then
      if x < 17 then
        0x2a3f8951fbc0036a1db600edb0951fcca8fda001b40edb0951f6ca8faa001b42a30c95185c0012a1db600edaf951864a8c2e0039400020951704a8b7e1db600edad9511a4a88ce544612a22f8009783b6b6542f12a177800678a81e6540ed0003f876d683b6a6000040eda294aa0ca54fa0029c00136876d103b6860056c294d894a6bc0035a1db440ed9f9499e4a4cee00232001199496eca4b6a1db3e00107876cf83b67e0020e000ba9489e4a44ee1db3c0ed9e9489eca44ea00174000a8876cf03b60a4fa7327d36800b803b5fa4f5ab
      else
        if x < 18 then
          0x2c8dd9646d43b764001ab2bf6095fafc3b7381db9b2bf5495fa9c0090c57bf32bdf6800c7c3b7341db832b64895b23c00228000612b5b195ad743b7041db852b5b195ad74006c0001752b57595ab94ad5c656add0edc1000454ad42656a0d0edc10002d4ad2e65696d0edc1076e14ad2e65696d001da000184ad1c6568dd0edc1076e14ad1c6568dd001b0076e14000c2568e00edc195a244ad11e568892b4438000303b6c25496b2a4b295258ca92ba002742a4a19524f4a927654935002ba876d783b6c2549432a49e9524eca926a00274
        else
          0xee1d0008ccc0ee26076f0ee160770acc0ee26076f0029900077cc0dc2606df0ee16000484c03c6601dd0ee130005d4bffe65ffed0ee13076fa4b7f665bfad0013a16f564b7aae001550edf4000404b7a025bcff0edf416ee44b771e5bb892ddc38000143b7d01dbdb2d85896c2bc004bc5ae332d7168004fc3b7b4000eb2d70196b7f43b7b41dbd50005f076f54001641dbd500053076f54001341dbd50003b076f54000d41dbd50002f076f540008c1dbd50001d076f540002c1dbd500005076f4c00614001c12c8e19646f43b764001c1
    else
      if x < 21 then
        if x < 20 then
          0xee921bfdc4dfede002d50ee90000884d72866b93d0ee6b1adaccd6d5a000950ee6b00082cd4c826a63f0ee6400079cd4c526a6270ee64000774d348669a3d0ee5d0006e4d345669a250ee5d000684d342669a0d0ee5d0772ecd2e426971f34b8c9a5c5c000b81dcbb34b889a5c3c000a01dcb5349959a4c94d26466931d000a20005d4d21e2690ef0ee5a0772d4d1e2668f0d0002a0771ccca0d2650673283099417cca0b2650570013a193eccc9f5a002150ee39000a04c5a0262cff0ee26000a04c59f262cf70ee260009acc3406619fd
        else
          0x3ae189d70bceb85275c27001158775b0eb84675c1d3ae0d9d705400a261dd6a3adf09d6f7ceb7b275bd7000f18775b0eb78675bbd002658775a8eb78275bbf000e58775b03bada75bc33adde800728eb77275bb7000e58775b03bada75bb33add68006c8eb72675b8d002418775a83bada75b8b3adc2800608000961dd6c0eeb68001283bad60034a000198775b03bada000320eeb5800cc8000361dd6c0eeaf9d4204ea0fe0029c3a7899d3c34003a21dd5e0eeae9d2c4ce961a001d2001019d2944e949e1dd5c383209c18fce0c7270637
      else
        if x < 22 then
          0x3c4cc077684f13267898d3c4c41e21c4f10de788693c4338776803bb36784f13c2778009c8002161dd9a0eeca9dfc0cefdfa0023e0eec89df30cef97a77cbb3be5a8007283bb2277a033bcfe9de7ecef3ea779f33bcf68001283bade75fa13afcf8001200015275e133af069d782cebc0a1dd6e0003c9d774cebb9a1dd6e000369d772cebb8a1dd6e000068775b83bade0000c0eeb69d728ceb93a75c9b3ae4a8009c8eb92675c8d3ae459d721400ae61dd6a0eeb69d724ceb91a75c8b3ae428009c83bada75c633ae2e9d716ceb8aa00242
        else
          0x368777d83bbee0006c0eefb9f6a44fb51e000180eefb9f6a24fb50e0000c0eef59f4be4fa5ee7d2fc0eef59f4bc4fa5de7d2ea0eef69f4b8cfa5ba7d2d80eef59f4b24fa58e7d2cc3e9509f4a7cfa5327d2970eef61f49c4fa4de7d2693e9338777b0f9fe67cfed3e7f59f3f943bbd41dde53e6419f31f4f98f67cc75001751f2ce4f966e0022b0eef21f2ca4f964e002130eef21f2c44f961e001e30eef20002ac3bbc8000930eef207778c007240007b0eef20007dcf362679b0d0eed90007acf361679b050eed9077684f13467899d
  else
    if x < 27 then
      if x < 25 then
        if x < 24 then
          0x43459a1a2b40003c1de8143441a1a1f50d0f68687500175077985081a6840cd000cb07798508196840c5000c5077984003d483e4941f238001ac3bcc01de3f41270a0937d049a8820814103fa081e5040ee1de3c0ef1da08205040fe8207440f91a07c7503e3681f150ef1d207b4d03d9a81ecb40f628778e83bc7281b8340dbe800ba8002d61de38000a98778e03bc6e004520009d8778e10143680a15001098778880032a1de00000c48778003bc02001880eeff801220002d27dc533ee269f712cfb88a1ddf6000549f6c8cfb63a1ddf6
        else
          0x44aba877ab83bd628957b44aba8004203bd628957344ab6a255ad12aca000fc0ef58a254ad12a4a8952344a8e8003603bd628951b44a8aa2544d12a1a8950b44a828003303bd5e0006144a2e000425125f2892f70ef580002a5124b2892570ef5800006512332891970ef5800012c3bd141de8543635a1b1950d8c686c5d4362da1b1550d8a686c4d0012f077a150d87686c3543619a1b0b50d85686c250012321aca50d64e86b214358f8007cc3bd081de854356da1ab54003241de8543569a1ab350d59686ac5000c3077a150d176868b5
      else
        if x < 26 then
          0xefc4a57bed2bdea95ef34af76800978004d695ee14af6f877e212b93295c9700069877e200037694acb4a562877dd8002121df7400024a515e528aee1df74000b4a51365289ae1df740efb9a51365289ae004680efbaa5112d2888a000fc0ef94a3dacd1ed5a8f6ab47b52a3da8d1ed3a0025e0ef94a3da4d1ed1a8f68b47b428009183be528f3fb479faa3cfcd1e7da000de46a5ca352dc003961df0846a48a3523c003061df080ef63a29ee514f6e8a7b1453d7800679149b68a4d500009877b183bd928a4db4526a800c48008128957b
        else
          0x5039ca81cdd40e62a072f000ff00079d40e16a07050f0170780bc009cea07040f012a7ed0d3f67a001dc000dca7eca53f64e1e0240f012a7ecad3f64a001b80f012a7ebed3f5ea001940f0128012553f5ec001b94fd64a7eb1c3c0481e0254fd65a7eb14003701e0254fbd5a7de953ef469f79d0000a0780953ef569f7a50018aa7de783bfb29abe34d5eea6afa03bf9e9a4814d23fa691e5348ee9a4714d237800b29344b69a255000f9877f3800ae61dfc04c9e9a64f34004861dfbe4c8d1a64674001e61dfbe0efe0a6466d3232a003f2
    else
      if x < 29 then
        if x < 28 then
          0x281000ac43c4981e24d60349b01a34000801e1ad5b721adb8f4003bc000f10f0d30004556d1f6b68f50f0d307869c001c81e14358c60ac62fc003941e12958109ac083400380af8d357c66abe32d5f18a1e11a00030abcf0d5e77a1e11600030abc70d5e37a1e116000258784103c1c6ac4815623f800b28004f2abf0955f838783803c1b6aba3955d1b8007d800436ab96b55cb2878368003eeab93b55c9a8783680038eab8fb55c7a8783694cf02a677f533bca99ddd4cee2a676f0f0480782354c106a607d5303da981d4005941e02f
        else
          0xf181b315c598adecc569662b3b3158598abe00274662acb3155d98aa2cc54f002c0878c103c606cc559662abb3154598a9e002800f181b3152598a8ecc5416629fb314e598a6e0027466201b30ff4003821e3020f180b301cd980dacc06b66032b3018d980ba0025e0f180b2fbed97deacbef365f768006783c5eecb58165abf800ba83c5decab81655bfb2add1953e6ca9ed654f5b2a7943c5dc1e2e9000023234cd91a5a001ad0f16b00083c3c5a81e2d5644f9b227b40035c1e2d5644f5b2279400344002030f16a078b54004041e2d3
      else
        if x < 30 then
          0xf200078f95b2176d90b56c859b642b4004e81e3d76c0dcb606ddb0362d81af0012f078f440017cd4ab16a55780066c3c750d48016a3ff80012c3c7501e3a96a401b51ff4000941e38369760b4bafc00368001b56975db4bad43c704d2c03695fe8001043c7041e383695fcb4afdda57e2d2bef0001a00064da3772d1bb70f1b6078db5a3206d18fd00015078d4da1332d0997684c8b4263c002281e353001feb425e5a12eed0969684b3b425b000242d07236838e878d483c6a6d05e1682ef8001503c62acd0a36684e8006683c62a00002
        else
          0x16abd29ede94ea1e55a79f91bcfc74003ba1e55200119bcea05e74fe1e55000107bce985e74be1e5500f293bc1605e0afe002e00f28ebbca0dde4fa002ca0010abaece5d766e1e4ec0f263ba5605d2afe001800f23fb91605c8afee4579722bb800b803c8eae368371b3eb8d9edc6cea002ca0f200b6ae0db56fadab786d400b69ffdb4ff2da7f7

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

def leftover : Clauses := (List.range 624).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1171 then (item (selector i)).2
  else remaining ((selector i - 1171) % 624)

def suffix : Clauses := (List.range 1795).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 624 ∧ suffix.length = 1795 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1171) % 624,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 624)),rfl⟩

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
    [[(62602,false),(60504,true)],
     [(62605,false)],
     [(60501,false),(62602,true),(62605,true),(60511,true)],
     [(62147,false),(62133,true)],
     [(60527,false),(60504,true)],
     [(60515,false),(60530,true)],
     [(62826,false)],
     [(62829,false),(60532,true)],
     [(60543,false),(62826,true),(62829,true)],
     [(63018,false)],
     [(63021,false),(60551,true)],
     [(60501,false),(63018,true),(63021,true),(60559,true)],
     [(63602,false)],
     [(63605,false),(62130,true)],
     [(60611,false),(60514,true),(63602,true),(63605,true)],
     [(63767,false)],
     [(63768,false),(60555,true)],
     [(60646,false),(63767,true),(63768,true)],
     [(63923,false),(62155,true)],
     [(63924,false)],
     [(62201,false),(63923,true),(63924,true)],
     [(62155,false),(62203,true)],
     [(60530,false),(60683,true)],
     [(60685,false),(60532,true)],
     [(64630,false),(60598,true)],
     [(64633,false)],
     [(64635,true),(60646,false),(62133,false)],
     [(64635,false),(64630,true),(64633,true)],
     [(65106,false)],
     [(65109,false),(60543,true)],
     [(60704,false),(65106,true),(65109,true)],
     [(65122,false)],
     [(65125,false),(60543,true)],
     [(65126,false)],
     [(65129,false),(60685,true)],
     [(60611,false),(65122,true),(65125,true),(65126,true),(65129,true),(60732,true)],
     [(65131,false)],
     [(65132,false),(60543,true)],
     [(65135,false)],
     [(65136,false),(60685,true)],
     [(60660,false),(65131,true),(65132,true),(65135,true),(65136,true),(60733,true)],
     [(65231,false),(60690,true)],
     [(65232,false)],
     [(60548,false),(65231,true),(65232,true),(60732,true)],
     [(60747,false),(60737,true)],
     [(66707,false)],
     [(66708,false),(60742,true)],
     [(66711,false),(60847,true)],
     [(66712,false)],
     [(60559,false),(66707,true),(66708,true),(66711,true),(66712,true),(60865,true)],
     [(67911,false)],
     [(67912,false),(60768,true)],
     [(67915,false)],
     [(67916,false),(60915,true)],
     [(60888,false),(67911,true),(67912,true),(67915,true),(67916,true)],
     [(67919,false)],
     [(67920,false),(60768,true)],
     [(67923,false),(60888,true)],
     [(67924,false)],
     [(60916,false),(67919,true),(67920,true),(67923,true),(67924,true),(60966,true)],
     [(70882,false),(60837,true)],
     [(70885,false)],
     [(70886,false)],
     [(70889,false),(61074,true)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace2021

-- cert35 section SumBatch2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-2021 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
open Maths.Counterexample
open MinorDictionary2021 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts2021 (db)
open ProductTrace2021 (selector remaining)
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
  4575 ≤ q.core ∧ q.core ≤ 6369 ∧ q.index < 624 ∧
    selector (q.core - 4575) = 1171 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4575 ≤ n ∧ n ≤ 6369 ∧ selector (n - 4575) = 1171 + k ∧
    ProductTrace2021.row (n - 4575) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace2021.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 624))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts2021.truth base B r) ProductTrace2021.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts2021.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts2021.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumOrder2021
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch2021

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 2)) ++ (List.range' 4 1 ++ (List.range' 5 1 ++ List.range' 6 1))) ++ ((List.range' 7 1 ++ (List.range' 8 1 ++ List.range' 9 1)) ++ (List.range' 10 1 ++ (List.range' 11 1 ++ List.range' 12 1)))) ++ (((List.range' 13 3 ++ (List.range' 16 1 ++ List.range' 17 1)) ++ (List.range' 18 1 ++ (List.range' 19 2 ++ List.range' 21 1))) ++ ((List.range' 22 1 ++ (List.range' 23 1 ++ List.range' 24 2)) ++ (List.range' 26 1 ++ (List.range' 27 1 ++ List.range' 28 1)))))

def packet1 : List Nat :=
  ((((List.range' 29 1 ++ (List.range' 30 1 ++ List.range' 31 1)) ++ (List.range' 32 1 ++ (List.range' 33 1 ++ List.range' 34 1))) ++ ((List.range' 35 1 ++ (List.range' 36 2 ++ List.range' 38 1)) ++ (List.range' 39 1 ++ (List.range' 40 1 ++ List.range' 41 2)))) ++ (((List.range' 43 1 ++ (List.range' 44 1 ++ List.range' 45 1)) ++ (List.range' 46 1 ++ (List.range' 47 1 ++ List.range' 48 11))) ++ ((List.range' 59 34 ++ (List.range' 93 2 ++ List.range' 95 11)) ++ (List.range' 106 38 ++ (List.range' 144 11 ++ List.range' 155 20)))))

def packet2 : List Nat :=
  ((((List.range' 175 1 ++ (List.range' 176 5 ++ List.range' 181 4)) ++ (List.range' 185 11 ++ (List.range' 196 7 ++ List.range' 203 14))) ++ ((List.range' 217 13 ++ (List.range' 230 1 ++ List.range' 231 1)) ++ (List.range' 232 7 ++ (List.range' 239 2 ++ List.range' 241 6)))) ++ (((List.range' 247 7 ++ (List.range' 254 5 ++ List.range' 259 4)) ++ (List.range' 263 4 ++ (List.range' 267 3 ++ List.range' 270 2))) ++ ((List.range' 272 3 ++ (List.range' 275 1 ++ List.range' 276 5)) ++ (List.range' 281 1 ++ (List.range' 282 1 ++ List.range' 283 20)))))

def packet3 : List Nat :=
  ((((List.range' 303 6 ++ (List.range' 309 1 ++ List.range' 310 1)) ++ (List.range' 311 2 ++ (List.range' 313 3 ++ List.range' 316 5))) ++ ((List.range' 321 1 ++ (List.range' 322 5 ++ List.range' 327 7)) ++ (List.range' 334 4 ++ (List.range' 338 1 ++ List.range' 339 3)))) ++ (((List.range' 342 4 ++ (List.range' 346 4 ++ List.range' 350 1)) ++ (List.range' 351 3 ++ (List.range' 354 9 ++ List.range' 363 11))) ++ ((List.range' 374 3 ++ (List.range' 377 2 ++ List.range' 379 12)) ++ (List.range' 391 3 ++ (List.range' 394 4 ++ List.range' 398 2)))))

def packet4 : List Nat :=
  ((((List.range' 400 3 ++ (List.range' 403 1 ++ List.range' 404 2)) ++ (List.range' 406 2 ++ (List.range' 408 3 ++ List.range' 411 5))) ++ ((List.range' 416 2 ++ (List.range' 418 2 ++ List.range' 420 1)) ++ (List.range' 421 1 ++ (List.range' 422 2 ++ List.range' 424 2)))) ++ (((List.range' 426 21 ++ (List.range' 447 6 ++ List.range' 453 2)) ++ (List.range' 455 1 ++ (List.range' 456 2 ++ List.range' 458 3))) ++ ((List.range' 461 2 ++ (List.range' 463 8 ++ List.range' 471 7)) ++ (List.range' 478 6 ++ (List.range' 484 4 ++ List.range' 488 1)))))

def packet5 : List Nat :=
  ((((List.range' 489 5 ++ (List.range' 494 4 ++ List.range' 498 1)) ++ (List.range' 499 4 ++ (List.range' 503 1 ++ List.range' 504 6))) ++ ((List.range' 510 1 ++ (List.range' 511 9 ++ List.range' 520 3)) ++ (List.range' 523 2 ++ (List.range' 525 3 ++ List.range' 528 5)))) ++ (((List.range' 533 1 ++ (List.range' 534 3 ++ List.range' 537 4)) ++ (List.range' 541 2 ++ (List.range' 543 1 ++ List.range' 544 9))) ++ ((List.range' 553 3 ++ (List.range' 556 1 ++ List.range' 557 1)) ++ (List.range' 558 4 ++ (List.range' 562 1 ++ List.range' 563 1)))))

def packet6 : List Nat :=
  ((((List.range' 564 1 ++ (List.range' 565 2 ++ List.range' 567 1)) ++ (List.range' 568 1 ++ (List.range' 569 1 ++ List.range' 570 3))) ++ ((List.range' 573 1 ++ (List.range' 574 2 ++ List.range' 576 6)) ++ (List.range' 582 1 ++ (List.range' 583 1 ++ List.range' 584 2)))) ++ (((List.range' 586 1 ++ (List.range' 587 2 ++ List.range' 589 5)) ++ (List.range' 594 2 ++ (List.range' 596 4 ++ List.range' 600 2))) ++ ((List.range' 602 4 ++ (List.range' 606 3 ++ List.range' 609 1)) ++ (List.range' 610 1 ++ (List.range' 611 1 ++ List.range' 612 2)))))

def packet7 : List Nat :=
  (((List.range' 614 1 ++ List.range' 615 1) ++ (List.range' 616 1 ++ List.range' 617 1)) ++ ((List.range' 618 1 ++ List.range' 619 1) ++ (List.range' 620 2 ++ (List.range' 622 1 ++ List.range' 623 1))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ packet7)))

theorem partition : ordered = List.range 624 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumColumns2021
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch2021

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62156,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62227,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62337,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨62157,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62338,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨62158,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62132,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨62339,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨62159,![0,1,5,2,3,4]⟩,⟨62140,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumPilot2021
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns2021

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,3,5,4]⟩,⟨60503,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60505,![0,1,2,3,5,4]⟩,⟨60507,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,5,4]⟩,⟨60504,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60506,![0,1,2,3,5,4]⟩,⟨60508,![0,1,2,3,5,4]⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 4,[⟨0,4577,4,true,true,60501⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,4,5]⟩,⟨60528,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60527,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 5,[⟨1,4578,6,false,false,62147⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def groups48 : List Group :=
  [⟨.face 47,[⟨175,5014,4,false,false,287⟩]⟩]

theorem match48 : passed cols frame1 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 175 1) :=
  (batch columns_checked frame1_checked match48).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,2,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,2,4,5,3]⟩,⟨60516,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨60531,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,4,5,3]⟩,⟨60515,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨60532,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 3,[⟨2,4579,6,false,false,60527⟩]⟩,
   ⟨.column 4,[⟨3,4580,4,false,false,60515⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 2) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,2,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,2,4,5,3]⟩,⟨60526,![0,1,2,4,5,3]⟩,⟨60532,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60538,![0,1,2,4,5,3]⟩,⟨60544,![0,1,2,4,5,3]⟩,⟨60548,![0,1,2,4,5,3]⟩,⟨60550,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,2,4,5,3]⟩,⟨60525,![0,1,2,4,5,3]⟩,⟨60531,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60537,![0,1,2,4,5,3]⟩,⟨60543,![0,1,2,4,5,3]⟩,⟨60547,![0,1,2,4,5,3]⟩,⟨60549,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 2,[⟨4,4583,6,true,true,60543⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 4 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,2,3,4,5]⟩,⟨62130,![0,1,2,3,4,5]⟩,⟨62131,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.face 1,[⟨48,4718,5,false,false,12⟩,⟨49,4719,6,true,true,60501⟩]⟩,
   ⟨.face 4,[⟨50,4722,6,true,true,60501⟩]⟩,
   ⟨.face 6,[⟨51,4727,6,true,true,60501⟩]⟩,
   ⟨.face 8,[⟨52,4730,6,true,true,60501⟩]⟩,
   ⟨.face 9,[⟨53,4733,6,true,true,60501⟩]⟩,
   ⟨.face 13,[⟨54,4738,6,true,true,60501⟩]⟩,
   ⟨.face 16,[⟨55,4741,6,true,true,60501⟩]⟩,
   ⟨.face 36,[⟨56,4744,6,true,true,60501⟩]⟩,
   ⟨.face 37,[⟨57,4747,6,true,true,60501⟩]⟩,
   ⟨.face 49,[⟨58,4750,5,false,false,108⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 48 11) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover48, ``cover2, ``cover3, ``cover41] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumStress2021
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns2021

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame45 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,4,5]⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.face 1,[⟨106,4852,3,true,false,394⟩,⟨107,4853,6,true,true,60515⟩]⟩,
   ⟨.face 2,[⟨108,4854,3,true,false,400⟩,⟨109,4855,6,true,true,60515⟩]⟩,
   ⟨.face 3,[⟨110,4856,6,true,true,60515⟩]⟩,
   ⟨.face 4,[⟨111,4857,3,true,false,412⟩,⟨112,4858,6,true,true,60515⟩]⟩,
   ⟨.face 5,[⟨113,4859,3,true,false,418⟩,⟨114,4860,6,true,true,60515⟩]⟩,
   ⟨.face 6,[⟨115,4861,3,true,false,424⟩,⟨116,4862,6,true,true,60515⟩]⟩,
   ⟨.face 7,[⟨117,4863,6,true,true,60515⟩]⟩,
   ⟨.face 16,[⟨118,4864,3,true,false,484⟩,⟨119,4865,6,true,true,60515⟩]⟩,
   ⟨.face 17,[⟨120,4866,6,true,true,60515⟩]⟩,
   ⟨.face 18,[⟨121,4867,3,true,false,496⟩,⟨122,4868,6,true,true,60515⟩]⟩,
   ⟨.face 19,[⟨123,4869,6,true,true,60515⟩]⟩,
   ⟨.face 20,[⟨124,4870,3,true,false,508⟩,⟨125,4871,6,true,true,60515⟩]⟩,
   ⟨.face 21,[⟨126,4872,3,true,false,514⟩,⟨127,4873,6,true,true,60515⟩]⟩,
   ⟨.face 22,[⟨128,4874,3,true,false,520⟩,⟨129,4875,6,true,true,60515⟩]⟩,
   ⟨.face 23,[⟨130,4876,6,true,true,60515⟩]⟩,
   ⟨.face 32,[⟨131,4879,6,true,true,60515⟩]⟩,
   ⟨.face 33,[⟨132,4882,6,true,true,60515⟩]⟩,
   ⟨.face 36,[⟨133,4885,6,true,true,60515⟩]⟩,
   ⟨.face 37,[⟨134,4889,5,true,false,95959⟩,⟨135,4890,6,true,true,60515⟩]⟩,
   ⟨.face 38,[⟨136,4893,3,true,false,616⟩,⟨137,4894,6,true,true,60515⟩]⟩,
   ⟨.face 39,[⟨138,4897,3,true,false,622⟩,⟨139,4898,6,true,true,60515⟩]⟩,
   ⟨.face 41,[⟨140,4901,6,true,true,60515⟩]⟩,
   ⟨.face 44,[⟨141,4904,6,true,true,60515⟩]⟩,
   ⟨.face 46,[⟨142,4907,6,true,true,60515⟩]⟩,
   ⟨.face 63,[⟨143,4910,3,false,false,334⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 106 38) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61985,![1,2,3,4,5,0]⟩,⟨62065,![1,2,3,4,5,0]⟩,⟨62555,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,4,5]⟩]
        else ![⟨62336,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62515,![1,2,3,4,5,0]⟩,⟨61986,![1,2,3,4,5,0]⟩,⟨62066,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 60,[⟨623,6369,6,true,true,62125⟩]⟩]

theorem match176 : passed cols frame171 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 623 1) :=
  (batch columns_checked frame171_checked match176).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover45, ``cover176] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumPacked2021_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns2021

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,3,5,4]⟩,⟨60553,![0,1,2,3,5,4]⟩,⟨60557,![0,1,2,3,5,4]⟩,⟨60559,![0,1,2,3,5,4]⟩,⟨60565,![0,1,2,3,5,4]⟩,⟨60569,![0,1,2,3,5,4]⟩,⟨60571,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60552,![0,1,2,3,5,4]⟩,⟨60554,![0,1,2,3,5,4]⟩,⟨60558,![0,1,2,3,5,4]⟩,⟨60560,![0,1,2,3,5,4]⟩,⟨60566,![0,1,2,3,5,4]⟩,⟨60570,![0,1,2,3,5,4]⟩,⟨60572,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 2,[⟨5,4586,2,true,true,60501⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 5 1) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60572,![0,1,2,4,5,3]⟩,⟨60584,![0,1,2,4,5,3]⟩,⟨60594,![0,1,2,4,5,3]⟩,⟨60606,![0,1,2,4,5,3]⟩,⟨60612,![0,1,2,4,5,3]⟩,⟨60618,![0,1,2,4,5,3]⟩,⟨60620,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60571,![0,1,2,4,5,3]⟩,⟨60583,![0,1,2,4,5,3]⟩,⟨60593,![0,1,2,4,5,3]⟩,⟨60605,![0,1,2,4,5,3]⟩,⟨60611,![0,1,2,4,5,3]⟩,⟨60617,![0,1,2,4,5,3]⟩,⟨60619,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 2,[⟨6,4589,6,true,true,60611⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 6 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60555,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60644,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60646,![0,1,2,3,4,5]⟩,⟨60648,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60556,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60643,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60645,![0,1,2,3,4,5]⟩,⟨60647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 5,[⟨7,4592,6,false,false,60646⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 7 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,4,5,3]⟩,⟨60646,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60660,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62194,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60645,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62209,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60659,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 0,[⟨8,4595,6,false,false,62201⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 8 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def groups63 : List Group :=
  [⟨.face 37,[⟨263,5276,6,false,false,60660⟩]⟩,
   ⟨.face 40,[⟨264,5279,3,true,true,196⟩]⟩,
   ⟨.face 45,[⟨265,5282,6,false,false,60660⟩]⟩,
   ⟨.face 52,[⟨266,5285,6,false,false,60660⟩]⟩]

theorem match63 : passed cols frame7 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 263 4) :=
  (batch columns_checked frame7_checked match63).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62196,![0,1,2,4,5,3]⟩,⟨62203,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60661,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60564,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62206,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨60662,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 0,[⟨9,4596,2,true,false,62155⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 9 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def groups64 : List Group :=
  [⟨.face 41,[⟨267,5288,6,true,true,60665⟩]⟩,
   ⟨.face 42,[⟨268,5291,2,true,false,639⟩]⟩,
   ⟨.face 45,[⟨269,5294,6,true,true,60665⟩]⟩]

theorem match64 : passed cols frame8 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 267 3) :=
  (batch columns_checked frame8_checked match64).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,5,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,3,4,5,2]⟩,⟨60581,![0,1,3,4,5,2]⟩,⟨60629,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60672,![0,1,2,4,5,3]⟩,⟨60678,![0,1,2,4,5,3]⟩,⟨60684,![0,1,2,4,5,3]⟩,⟨60688,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60691,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,3,4,5,2]⟩,⟨60582,![0,1,3,4,5,2]⟩,⟨60630,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60671,![0,1,2,4,5,3]⟩,⟨60677,![0,1,2,4,5,3]⟩,⟨60683,![0,1,2,4,5,3]⟩,⟨60687,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60692,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 2,[⟨10,4597,2,false,false,60530⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 10 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60531,![0,1,3,4,5,2]⟩,⟨60583,![0,1,3,4,5,2]⟩,⟨60631,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60674,![0,1,2,4,5,3]⟩,⟨60680,![0,1,2,4,5,3]⟩,⟨60686,![0,1,2,4,5,3]⟩,⟨60690,![0,1,2,4,5,3]⟩,⟨60692,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,3,4,5,2]⟩,⟨60584,![0,1,3,4,5,2]⟩,⟨60632,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60673,![0,1,2,4,5,3]⟩,⟨60679,![0,1,2,4,5,3]⟩,⟨60685,![0,1,2,4,5,3]⟩,⟨60689,![0,1,2,4,5,3]⟩,⟨60691,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 2,[⟨11,4598,6,true,true,60685⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 11 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60597,![0,1,3,4,5,2]⟩,⟨60645,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60713,![0,1,2,3,5,4]⟩,⟨60717,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60598,![0,1,3,4,5,2]⟩,⟨60646,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60714,![0,1,2,3,5,4]⟩,⟨60718,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 5,[⟨12,4602,4,true,false,64635⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 12 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,1,8,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60543,![0,1,3,4,5,2]⟩,⟨60611,![0,1,3,4,5,2]⟩,⟨60659,![0,1,3,4,5,2]⟩,⟨60685,![0,1,3,4,5,2]⟩,⟨60703,![0,1,3,4,5,2]⟩,⟨60721,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60732,![0,1,2,4,5,3]⟩,⟨60734,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60544,![0,1,3,4,5,2]⟩,⟨60612,![0,1,3,4,5,2]⟩,⟨60660,![0,1,3,4,5,2]⟩,⟨60686,![0,1,3,4,5,2]⟩,⟨60704,![0,1,3,4,5,2]⟩,⟨60722,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60731,![0,1,2,4,5,3]⟩,⟨60733,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 0,[⟨13,4605,6,true,true,60704⟩]⟩,
   ⟨.column 3,[⟨14,4610,3,true,true,60611⟩]⟩,
   ⟨.column 4,[⟨15,4615,4,false,false,60660⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 13 3) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,1,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60547,![0,1,3,4,5,2]⟩,⟨60617,![0,1,3,4,5,2]⟩,⟨60665,![0,1,3,4,5,2]⟩,⟨60689,![0,1,3,4,5,2]⟩,⟨60707,![0,1,3,4,5,2]⟩,⟨60725,![0,1,3,4,5,2]⟩,⟨60731,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60736,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60548,![0,1,3,4,5,2]⟩,⟨60618,![0,1,3,4,5,2]⟩,⟨60666,![0,1,3,4,5,2]⟩,⟨60690,![0,1,3,4,5,2]⟩,⟨60708,![0,1,3,4,5,2]⟩,⟨60726,![0,1,3,4,5,2]⟩,⟨60732,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60735,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 2,[⟨16,4618,2,false,false,60548⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 16 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,3,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60737,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60739,![0,1,2,3,5,4]⟩,⟨60741,![0,1,2,3,5,4]⟩,⟨60743,![0,1,2,3,5,4]⟩,⟨60745,![0,1,2,3,5,4]⟩,⟨60747,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60738,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60740,![0,1,2,3,5,4]⟩,⟨60742,![0,1,2,3,5,4]⟩,⟨60744,![0,1,2,3,5,4]⟩,⟨60746,![0,1,2,3,5,4]⟩,⟨60748,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 5,[⟨17,4619,6,false,false,60747⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 17 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,3,4,8,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60560,![0,2,3,4,5,1]⟩,⟨60742,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60848,![0,1,2,4,5,3]⟩,⟨60858,![0,1,2,4,5,3]⟩,⟨60866,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60883,![0,1,2,3,5,4]⟩,⟨60887,![0,1,2,3,5,4]⟩,⟨60889,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60559,![0,2,3,4,5,1]⟩,⟨60741,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60847,![0,1,2,4,5,3]⟩,⟨60857,![0,1,2,4,5,3]⟩,⟨60865,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60884,![0,1,2,3,5,4]⟩,⟨60888,![0,1,2,3,5,4]⟩,⟨60890,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 1,[⟨18,4624,1,false,false,60559⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 18 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,3,8,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60610,![0,2,3,4,5,1]⟩,⟨60768,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60887,![0,1,3,4,5,2]⟩,⟨60915,![0,1,3,4,5,2]⟩,⟨60935,![0,1,3,4,5,2]⟩,⟨60947,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60962,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60965,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60609,![0,2,3,4,5,1]⟩,⟨60767,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60888,![0,1,3,4,5,2]⟩,⟨60916,![0,1,3,4,5,2]⟩,⟨60936,![0,1,3,4,5,2]⟩,⟨60948,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60961,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60966,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 4,[⟨19,4629,4,false,false,60888⟩]⟩,
   ⟨.column 5,[⟨20,4634,5,false,false,60916⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 19 2) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,8,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60732,![0,2,3,4,5,1]⟩,⟨60838,![0,2,3,4,5,1]⟩,⟨60964,![0,2,3,4,5,1]⟩,⟨61036,![0,2,3,4,5,1]⟩,⟨61074,![0,2,3,4,5,1]⟩,⟨61094,![0,2,3,4,5,1]⟩,⟨61102,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61108,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60731,![0,2,3,4,5,1]⟩,⟨60837,![0,2,3,4,5,1]⟩,⟨60963,![0,2,3,4,5,1]⟩,⟨61035,![0,2,3,4,5,1]⟩,⟨61073,![0,2,3,4,5,1]⟩,⟨61093,![0,2,3,4,5,1]⟩,⟨61101,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61107,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 1,[⟨21,4639,1,true,true,60732⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 21 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![1,2,4,5,12],
   fun i b => (if b then ![⟨60515,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61109,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61167,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61169,![0,1,2,3,5,4]⟩,⟨61171,![0,1,2,3,5,4]⟩,⟨61173,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60516,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61110,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61168,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61170,![0,1,2,3,5,4]⟩,⟨61172,![0,1,2,3,5,4]⟩,⟨61174,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 0,[⟨22,4640,0,true,true,60515⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 22 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨62373,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61184,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61183,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 2,[⟨23,4642,5,true,false,71583⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 23 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def groups118 : List Group :=
  [⟨.face 32,[⟨484,5908,3,false,true,580⟩,⟨485,5909,3,true,true,196⟩,⟨486,5910,6,false,false,61184⟩]⟩,
   ⟨.face 41,[⟨487,5911,6,false,false,61184⟩]⟩]

theorem match118 : passed cols frame19 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 484 4) :=
  (batch columns_checked frame19_checked match118).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![1,2,4,11,12],
   fun i b => (if b then ![⟨60525,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61174,![0,1,2,4,5,3]⟩,⟨61184,![0,1,2,4,5,3]⟩,⟨61190,![0,1,2,4,5,3]⟩,⟨61196,![0,1,2,4,5,3]⟩,⟨61202,![0,1,2,4,5,3]⟩,⟨61204,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60526,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61173,![0,1,2,4,5,3]⟩,⟨61183,![0,1,2,4,5,3]⟩,⟨61189,![0,1,2,4,5,3]⟩,⟨61195,![0,1,2,4,5,3]⟩,⟨61201,![0,1,2,4,5,3]⟩,⟨61203,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 1,[⟨24,4645,6,false,false,61190⟩]⟩,
   ⟨.column 3,[⟨25,4650,3,false,false,61128⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 24 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![1,2,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61206,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62382,![0,1,2,3,4,5]⟩,⟨61205,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 5,[⟨26,4651,4,false,true,62133⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 26 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![1,2,5,10,12],
   fun i b => (if b then ![⟨60529,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61133,![0,1,3,4,5,2]⟩,⟨61171,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61208,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61212,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61215,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60530,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61134,![0,1,3,4,5,2]⟩,⟨61172,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61207,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61211,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61216,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 0,[⟨27,4652,0,false,false,60530⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 27 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![1,2,8,11,12],
   fun i b => (if b then ![⟨60543,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61157,![0,1,3,4,5,2]⟩,⟨61195,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61227,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61244,![0,1,2,4,5,3]⟩,⟨61246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60544,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61158,![0,1,3,4,5,2]⟩,⟨61196,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61228,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61243,![0,1,2,4,5,3]⟩,⟨61245,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 0,[⟨28,4653,6,false,false,61227⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 28 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,2,9,11,12],
   fun i b => (if b then ![⟨60547,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61163,![0,1,3,4,5,2]⟩,⟨61201,![0,1,3,4,5,2]⟩,⟨61213,![0,1,3,4,5,2]⟩,⟨61231,![0,1,3,4,5,2]⟩,⟨61237,![0,1,3,4,5,2]⟩,⟨61243,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60548,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61164,![0,1,3,4,5,2]⟩,⟨61202,![0,1,3,4,5,2]⟩,⟨61214,![0,1,3,4,5,2]⟩,⟨61232,![0,1,3,4,5,2]⟩,⟨61238,![0,1,3,4,5,2]⟩,⟨61244,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61247,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 2,[⟨29,4656,6,false,false,61243⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 29 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,3,4,7,8],
   fun i b => (if b then ![⟨60555,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61268,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61286,![0,1,2,3,4,5]⟩,⟨61288,![0,1,2,3,4,5]⟩,⟨61290,![0,1,2,3,4,5]⟩,⟨61292,![0,1,2,3,4,5]⟩]
        else ![⟨60556,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61267,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61285,![0,1,2,3,4,5]⟩,⟨61287,![0,1,2,3,4,5]⟩,⟨61289,![0,1,2,3,4,5]⟩,⟨61291,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨30,4657,0,true,true,60555⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 30 1) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,3,7,8,11],
   fun i b => (if b then ![⟨60597,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61289,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61357,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61383,![0,1,2,3,5,4]⟩,⟨61387,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61392,![0,1,2,3,4,5]⟩]
        else ![⟨60598,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61358,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61384,![0,1,2,3,5,4]⟩,⟨61388,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61391,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 5,[⟨31,4661,4,true,false,74671⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 31 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,4,5,11,12],
   fun i b => (if b then ![⟨60631,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61174,![0,2,3,4,5,1]⟩,⟨61266,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61420,![0,1,2,4,5,3]⟩,⟨61426,![0,1,2,4,5,3]⟩,⟨61432,![0,1,2,4,5,3]⟩,⟨61438,![0,1,2,4,5,3]⟩,⟨61440,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60632,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61173,![0,2,3,4,5,1]⟩,⟨61265,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61419,![0,1,2,4,5,3]⟩,⟨61425,![0,1,2,4,5,3]⟩,⟨61431,![0,1,2,4,5,3]⟩,⟨61437,![0,1,2,4,5,3]⟩,⟨61439,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 1,[⟨32,4664,6,true,true,61425⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 32 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61268,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61442,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61444,![0,1,2,3,4,5]⟩,⟨61446,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61267,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61441,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61443,![0,1,2,3,4,5]⟩,⟨61445,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 5,[⟨33,4667,6,false,false,61444⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 33 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,4,7,8,11],
   fun i b => (if b then ![⟨60645,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61290,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61443,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61469,![0,1,2,3,5,4]⟩,⟨61473,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61478,![0,1,2,3,4,5]⟩]
        else ![⟨60646,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61289,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61444,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61470,![0,1,2,3,5,4]⟩,⟨61474,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61477,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 0,[⟨34,4668,6,true,true,61444⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 34 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,5,8,11,12],
   fun i b => (if b then ![⟨60685,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61346,![0,2,3,4,5,1]⟩,⟨61432,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61507,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61524,![0,1,2,4,5,3]⟩,⟨61526,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60686,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61345,![0,2,3,4,5,1]⟩,⟨61431,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61508,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61523,![0,1,2,4,5,3]⟩,⟨61525,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨35,4669,6,false,false,61507⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 35 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,6,8,11,12],
   fun i b => (if b then ![⟨60703,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61228,![0,2,3,4,5,1]⟩,⟨61372,![0,2,3,4,5,1]⟩,⟨61458,![0,2,3,4,5,1]⟩,⟨61508,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61539,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61550,![0,1,2,4,5,3]⟩,⟨61552,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60704,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61227,![0,2,3,4,5,1]⟩,⟨61371,![0,2,3,4,5,1]⟩,⟨61457,![0,2,3,4,5,1]⟩,⟨61507,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61540,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61549,![0,1,2,4,5,3]⟩,⟨61551,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 3,[⟨36,4676,3,false,false,61371⟩]⟩,
   ⟨.column 4,[⟨37,4683,4,true,true,61458⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 36 2) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,6,9,11,12],
   fun i b => (if b then ![⟨60707,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61232,![0,2,3,4,5,1]⟩,⟨61378,![0,2,3,4,5,1]⟩,⟨61464,![0,2,3,4,5,1]⟩,⟨61512,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61543,![0,1,3,4,5,2]⟩,⟨61549,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61554,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60708,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61231,![0,2,3,4,5,1]⟩,⟨61377,![0,2,3,4,5,1]⟩,⟨61463,![0,2,3,4,5,1]⟩,⟨61511,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61544,![0,1,3,4,5,2]⟩,⟨61550,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61553,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 2,[⟨38,4686,2,true,true,61232⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 38 1) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,8,9,11,12],
   fun i b => (if b then ![⟨60731,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61244,![0,2,3,4,5,1]⟩,⟨61406,![0,2,3,4,5,1]⟩,⟨61492,![0,2,3,4,5,1]⟩,⟨61524,![0,2,3,4,5,1]⟩,⟨61550,![0,2,3,4,5,1]⟩,⟨61560,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60732,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61243,![0,2,3,4,5,1]⟩,⟨61405,![0,2,3,4,5,1]⟩,⟨61491,![0,2,3,4,5,1]⟩,⟨61523,![0,2,3,4,5,1]⟩,⟨61549,![0,2,3,4,5,1]⟩,⟨61559,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61565,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 0,[⟨39,4689,0,false,false,60732⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 39 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![2,4,5,11,12],
   fun i b => (if b then ![⟨60783,![1,2,3,4,5,0]⟩,⟨61173,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61578,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61698,![0,1,2,4,5,3]⟩,⟨61704,![0,1,2,4,5,3]⟩,⟨61710,![0,1,2,4,5,3]⟩,⟨61714,![0,1,2,4,5,3]⟩,⟨61716,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60784,![1,2,3,4,5,0]⟩,⟨61174,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61577,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61697,![0,1,2,4,5,3]⟩,⟨61703,![0,1,2,4,5,3]⟩,⟨61709,![0,1,2,4,5,3]⟩,⟨61713,![0,1,2,4,5,3]⟩,⟨61715,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 1,[⟨40,4690,6,false,false,61704⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 40 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![2,4,7,11,12],
   fun i b => (if b then ![⟨60791,![1,2,3,4,5,0]⟩,⟨61189,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61602,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61703,![0,1,3,4,5,2]⟩,⟨61723,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61742,![0,1,2,4,5,3]⟩,⟨61748,![0,1,2,4,5,3]⟩,⟨61750,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60792,![1,2,3,4,5,0]⟩,⟨61190,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61601,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61704,![0,1,3,4,5,2]⟩,⟨61724,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61741,![0,1,2,4,5,3]⟩,⟨61747,![0,1,2,4,5,3]⟩,⟨61749,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 2,[⟨41,4695,6,false,false,61742⟩]⟩,
   ⟨.column 3,[⟨42,4700,3,false,false,61601⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 41 2) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![2,7,10,11,12],
   fun i b => (if b then ![⟨60833,![1,2,3,4,5,0]⟩,⟨61239,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61680,![0,2,3,4,5,1]⟩,⟨61750,![0,2,3,4,5,1]⟩,⟨61784,![0,2,3,4,5,1]⟩,⟨61804,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61817,![0,1,3,4,5,2]⟩,⟨61819,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60834,![1,2,3,4,5,0]⟩,⟨61240,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61679,![0,2,3,4,5,1]⟩,⟨61749,![0,2,3,4,5,1]⟩,⟨61783,![0,2,3,4,5,1]⟩,⟨61803,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61818,![0,1,3,4,5,2]⟩,⟨61820,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 0,[⟨43,4701,0,false,false,60834⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 43 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![3,4,6,8,12],
   fun i b => (if b then ![⟨60857,![1,2,3,4,5,0]⟩,⟨61271,![1,2,3,4,5,0]⟩,⟨61581,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61825,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61866,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61883,![0,1,2,3,5,4]⟩,⟨61887,![0,1,2,3,5,4]⟩,⟨61889,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60858,![1,2,3,4,5,0]⟩,⟨61272,![1,2,3,4,5,0]⟩,⟨61582,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61826,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61865,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61884,![0,1,2,3,5,4]⟩,⟨61888,![0,1,2,3,5,4]⟩,⟨61890,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 1,[⟨44,4706,1,false,false,61272⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 44 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![3,5,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61928,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62528,![0,1,2,3,4,5]⟩,⟨61927,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 5,[⟨45,4707,4,false,true,62133⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 45 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def groups164 : List Group :=
  [⟨.face 15,[⟨609,6315,4,true,true,95⟩]⟩]

theorem match164 : passed cols frame38 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 609 1) :=
  (batch columns_checked frame38_checked match164).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![4,5,7,11,12],
   fun i b => (if b then ![⟨60983,![1,2,3,4,5,0]⟩,⟨61425,![1,2,3,4,5,0]⟩,⟨61703,![1,2,3,4,5,0]⟩,⟨61845,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62013,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62032,![0,1,2,4,5,3]⟩,⟨62038,![0,1,2,4,5,3]⟩,⟨62040,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60984,![1,2,3,4,5,0]⟩,⟨61426,![1,2,3,4,5,0]⟩,⟨61704,![1,2,3,4,5,0]⟩,⟨61846,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62014,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62031,![0,1,2,4,5,3]⟩,⟨62037,![0,1,2,4,5,3]⟩,⟨62039,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 2,[⟨46,4710,6,true,true,62031⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 46 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![4,7,8,11,12],
   fun i b => (if b then ![⟨61021,![1,2,3,4,5,0]⟩,⟨61477,![1,2,3,4,5,0]⟩,⟨61741,![1,2,3,4,5,0]⟩,⟨61907,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62032,![0,2,3,4,5,1]⟩,⟨62056,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,4,5,3]⟩,⟨62082,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61022,![1,2,3,4,5,0]⟩,⟨61478,![1,2,3,4,5,0]⟩,⟨61742,![1,2,3,4,5,0]⟩,⟨61908,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62031,![0,2,3,4,5,1]⟩,⟨62055,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62079,![0,1,2,4,5,3]⟩,⟨62081,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 3,[⟨47,4717,3,false,false,61908⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 47 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover7, ``cover63, ``cover8, ``cover64, ``cover9, ``cover10, ``cover11, ``cover12, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover118, ``cover20, ``cover21, ``cover22, ``cover23, ``cover24, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover32, ``cover33, ``cover34, ``cover35, ``cover36, ``cover37, ``cover38, ``cover164, ``cover39, ``cover40] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame42 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,3,4,5]⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.face 1,[⟨59,4751,4,true,true,11⟩]⟩,
   ⟨.face 2,[⟨60,4752,4,true,true,17⟩]⟩,
   ⟨.face 3,[⟨61,4753,4,true,true,23⟩]⟩,
   ⟨.face 4,[⟨62,4754,4,true,true,29⟩]⟩,
   ⟨.face 5,[⟨63,4755,4,true,true,35⟩]⟩,
   ⟨.face 6,[⟨64,4756,4,true,true,41⟩,⟨65,4757,6,false,false,60504⟩]⟩,
   ⟨.face 7,[⟨66,4758,4,true,true,47⟩,⟨67,4759,6,false,false,60504⟩]⟩,
   ⟨.face 8,[⟨68,4760,4,true,true,53⟩]⟩,
   ⟨.face 9,[⟨69,4761,4,true,true,59⟩]⟩,
   ⟨.face 10,[⟨70,4762,4,true,true,65⟩]⟩,
   ⟨.face 11,[⟨71,4763,4,true,true,71⟩]⟩,
   ⟨.face 12,[⟨72,4764,4,true,true,77⟩]⟩,
   ⟨.face 13,[⟨73,4765,4,true,true,83⟩]⟩,
   ⟨.face 14,[⟨74,4766,4,true,true,89⟩,⟨75,4767,6,false,false,60504⟩]⟩,
   ⟨.face 15,[⟨76,4768,4,true,true,95⟩]⟩,
   ⟨.face 38,[⟨77,4771,4,true,true,233⟩]⟩,
   ⟨.face 39,[⟨78,4774,4,true,true,239⟩]⟩,
   ⟨.face 41,[⟨79,4777,4,true,true,251⟩]⟩,
   ⟨.face 42,[⟨80,4780,4,true,true,257⟩]⟩,
   ⟨.face 43,[⟨81,4783,4,true,true,263⟩]⟩,
   ⟨.face 44,[⟨82,4786,4,true,true,269⟩]⟩,
   ⟨.face 45,[⟨83,4789,4,true,true,275⟩]⟩,
   ⟨.face 46,[⟨84,4792,4,true,true,281⟩]⟩,
   ⟨.face 47,[⟨85,4795,4,true,true,287⟩]⟩,
   ⟨.face 48,[⟨86,4798,4,true,true,197⟩]⟩,
   ⟨.face 53,[⟨87,4801,4,true,true,227⟩]⟩,
   ⟨.face 57,[⟨88,4804,4,true,true,251⟩]⟩,
   ⟨.face 58,[⟨89,4807,4,true,true,257⟩]⟩,
   ⟨.face 59,[⟨90,4810,4,true,true,263⟩]⟩,
   ⟨.face 60,[⟨91,4813,4,true,true,269⟩]⟩,
   ⟨.face 61,[⟨92,4816,4,true,true,275⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 59 34) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,3,5,4]⟩,⟨62136,![0,1,2,3,5,4]⟩,⟨62138,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.face 17,[⟨93,4817,5,false,false,108⟩]⟩,
   ⟨.face 24,[⟨94,4820,6,true,true,60511⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 93 2) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62133,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60514,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62135,![0,1,2,3,5,4]⟩,⟨62137,![0,1,2,3,5,4]⟩,⟨62139,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.face 33,[⟨95,4821,4,true,true,203⟩,⟨96,4822,6,false,false,60514⟩]⟩,
   ⟨.face 36,[⟨97,4825,4,true,true,221⟩]⟩,
   ⟨.face 37,[⟨98,4830,4,true,true,227⟩,⟨99,4831,6,false,false,60514⟩]⟩,
   ⟨.face 52,[⟨100,4836,4,true,true,221⟩,⟨101,4837,6,false,false,60514⟩]⟩,
   ⟨.face 53,[⟨102,4840,6,false,false,60514⟩]⟩,
   ⟨.face 54,[⟨103,4845,6,false,false,60514⟩]⟩,
   ⟨.face 56,[⟨104,4848,6,false,false,60514⟩]⟩,
   ⟨.face 57,[⟨105,4851,6,false,false,60514⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 95 11) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62131,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62141,![0,1,2,3,5,4]⟩,⟨62143,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.face 1,[⟨144,4913,5,true,true,12⟩]⟩,
   ⟨.face 9,[⟨145,4914,5,true,true,60⟩,⟨146,4915,6,false,false,60522⟩]⟩,
   ⟨.face 12,[⟨147,4918,6,false,false,60522⟩]⟩,
   ⟨.face 13,[⟨148,4921,6,false,false,60522⟩]⟩,
   ⟨.face 14,[⟨149,4926,6,false,false,60522⟩]⟩,
   ⟨.face 44,[⟨150,4931,5,true,true,78⟩,⟨151,4932,6,false,false,60522⟩]⟩,
   ⟨.face 45,[⟨152,4935,5,true,true,84⟩]⟩,
   ⟨.face 46,[⟨153,4940,6,false,false,60522⟩]⟩,
   ⟨.face 56,[⟨154,4943,5,true,true,150⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 144 11) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,3,5,4]⟩,⟨62144,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.face 1,[⟨155,4946,3,false,false,10⟩]⟩,
   ⟨.face 6,[⟨156,4953,3,false,false,40⟩,⟨157,4954,6,false,false,60526⟩]⟩,
   ⟨.face 7,[⟨158,4961,3,false,false,46⟩]⟩,
   ⟨.face 9,[⟨159,4964,3,false,false,10⟩]⟩,
   ⟨.face 33,[⟨160,4965,3,false,false,202⟩,⟨161,4966,3,true,false,586⟩,⟨162,4967,6,true,true,60525⟩]⟩,
   ⟨.face 36,[⟨163,4972,3,false,false,220⟩,⟨164,4973,6,true,true,60525⟩]⟩,
   ⟨.face 37,[⟨165,4976,6,true,true,60525⟩]⟩,
   ⟨.face 38,[⟨166,4981,3,false,false,232⟩]⟩,
   ⟨.face 39,[⟨167,4986,3,false,false,238⟩,⟨168,4987,6,false,false,60526⟩]⟩,
   ⟨.face 42,[⟨169,4990,6,true,true,60525⟩]⟩,
   ⟨.face 44,[⟨170,4995,3,false,false,220⟩,⟨171,4996,6,true,true,60525⟩]⟩,
   ⟨.face 45,[⟨172,4999,6,true,true,60525⟩]⟩,
   ⟨.face 46,[⟨173,5004,3,false,false,232⟩]⟩,
   ⟨.face 54,[⟨174,5011,3,false,false,328⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 155 20) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![0,1,2,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60532,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,2,4,5,3]⟩,⟨62140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,3,5,4]⟩,⟨62148,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60531,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.face 36,[⟨176,5019,6,true,true,60531⟩]⟩,
   ⟨.face 41,[⟨177,5024,6,true,true,60531⟩]⟩,
   ⟨.face 63,[⟨178,5031,3,false,false,99002⟩,⟨179,5032,4,false,false,99006⟩,⟨180,5033,6,false,false,60532⟩]⟩]

theorem match49 : passed cols frame48 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 176 5) :=
  (batch columns_checked frame48_checked match49).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨62152,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60546,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62138,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60545,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 25,[⟨181,5034,6,true,true,60545⟩]⟩,
   ⟨.face 29,[⟨182,5037,6,true,true,60545⟩]⟩,
   ⟨.face 60,[⟨183,5042,5,false,false,174⟩,⟨184,5043,6,true,true,60545⟩]⟩]

theorem match50 : passed cols frame49 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 181 4) :=
  (batch columns_checked frame49_checked match50).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62139,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62147,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60548,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62150,![0,1,2,4,5,3]⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60547,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 33,[⟨185,5046,6,false,false,60548⟩]⟩,
   ⟨.face 41,[⟨186,5047,4,true,true,251⟩,⟨187,5048,6,false,false,60548⟩]⟩,
   ⟨.face 44,[⟨188,5053,4,true,true,269⟩,⟨189,5054,6,false,false,60548⟩]⟩,
   ⟨.face 48,[⟨190,5057,4,true,true,197⟩]⟩,
   ⟨.face 49,[⟨191,5060,4,true,true,203⟩]⟩,
   ⟨.face 60,[⟨192,5065,4,true,true,269⟩,⟨193,5066,6,false,false,60548⟩]⟩,
   ⟨.face 61,[⟨194,5069,6,false,false,60548⟩]⟩,
   ⟨.face 62,[⟨195,5074,6,false,false,60548⟩]⟩]

theorem match51 : passed cols frame50 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 185 11) :=
  (batch columns_checked frame50_checked match51).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60550,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62146,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,4,5,3]⟩,⟨62154,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 32,[⟨196,5077,6,true,true,60549⟩]⟩,
   ⟨.face 33,[⟨197,5080,6,true,true,60549⟩]⟩,
   ⟨.face 40,[⟨198,5083,6,true,true,60549⟩]⟩,
   ⟨.face 49,[⟨199,5084,3,true,false,682⟩,⟨200,5085,6,true,true,60549⟩]⟩,
   ⟨.face 60,[⟨201,5088,6,true,true,60549⟩]⟩,
   ⟨.face 63,[⟨202,5093,3,false,false,334⟩]⟩]

theorem match52 : passed cols frame51 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 196 7) :=
  (batch columns_checked frame51_checked match52).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62156,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨62158,![0,1,2,3,4,5]⟩,⟨62159,![0,1,2,3,4,5]⟩,⟨60552,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 1,[⟨203,5096,6,false,false,60552⟩]⟩,
   ⟨.face 2,[⟨204,5099,2,false,true,399⟩,⟨205,5100,6,false,false,60552⟩]⟩,
   ⟨.face 8,[⟨206,5103,2,false,true,435⟩,⟨207,5104,6,false,false,60552⟩]⟩,
   ⟨.face 10,[⟨208,5109,2,false,true,447⟩]⟩,
   ⟨.face 24,[⟨209,5114,6,false,false,60552⟩]⟩,
   ⟨.face 36,[⟨210,5117,2,true,true,195⟩,⟨211,5118,6,true,true,60551⟩]⟩,
   ⟨.face 38,[⟨212,5123,2,true,true,207⟩,⟨213,5124,6,true,true,60551⟩]⟩,
   ⟨.face 52,[⟨214,5129,2,true,true,291⟩,⟨215,5130,6,true,true,60551⟩]⟩,
   ⟨.face 54,[⟨216,5137,2,true,true,303⟩]⟩]

theorem match53 : passed cols frame52 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 203 14) :=
  (batch columns_checked frame52_checked match53).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62161,![0,1,2,3,5,4]⟩,⟨60555,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62168,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60560,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60556,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60559,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 0,[⟨217,5140,5,false,false,6⟩]⟩,
   ⟨.face 5,[⟨218,5143,6,true,true,60559⟩]⟩,
   ⟨.face 12,[⟨219,5146,5,true,false,462⟩,⟨220,5147,6,true,true,60559⟩]⟩,
   ⟨.face 13,[⟨221,5152,5,true,false,468⟩,⟨222,5153,6,true,true,60559⟩]⟩,
   ⟨.face 28,[⟨223,5158,6,true,true,60559⟩]⟩,
   ⟨.face 37,[⟨224,5161,6,true,true,60559⟩]⟩,
   ⟨.face 38,[⟨225,5163,1,true,true,105768⟩]⟩,
   ⟨.face 44,[⟨226,5166,5,false,false,78⟩]⟩,
   ⟨.face 48,[⟨227,5171,5,false,false,102⟩]⟩,
   ⟨.face 52,[⟨228,5174,5,false,false,126⟩,⟨229,5175,6,false,false,60560⟩]⟩]

theorem match54 : passed cols frame53 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 217 13) :=
  (batch columns_checked frame53_checked match54).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62167,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨60563,![0,1,2,3,5,4]⟩,⟨60567,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60572,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62159,![0,1,2,3,5,4]⟩,⟨62164,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60564,![0,1,2,3,5,4]⟩,⟨60568,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60571,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 37,[⟨230,5178,6,false,false,60572⟩]⟩]

theorem match55 : passed cols frame54 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 230 1) :=
  (batch columns_checked frame54_checked match55).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,2,3,4,5]⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 47,[⟨231,5181,4,true,true,287⟩]⟩]

theorem match56 : passed cols frame55 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 231 1) :=
  (batch columns_checked frame55_checked match56).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62177,![0,1,2,3,4,5]⟩,⟨60581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 22,[⟨232,5184,2,false,false,111⟩]⟩,
   ⟨.face 24,[⟨233,5187,2,true,false,531⟩,⟨234,5188,6,true,true,60581⟩]⟩,
   ⟨.face 52,[⟨235,5191,2,false,false,291⟩,⟨236,5192,6,false,false,60582⟩]⟩,
   ⟨.face 54,[⟨237,5197,2,false,false,303⟩]⟩,
   ⟨.face 56,[⟨238,5202,6,true,true,60581⟩]⟩]

theorem match57 : passed cols frame56 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 232 7) :=
  (batch columns_checked frame56_checked match57).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62133,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62159,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62173,![0,1,2,3,5,4]⟩,⟨62174,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62177,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60584,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62171,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60583,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 38,[⟨239,5208,2,true,true,110924⟩]⟩,
   ⟨.face 52,[⟨240,5213,6,false,false,60584⟩]⟩]

theorem match58 : passed cols frame57 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 239 2) :=
  (batch columns_checked frame57_checked match58).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62136,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60596,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60610,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62180,![0,1,2,4,5,3]⟩,⟨60595,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62188,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60609,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 28,[⟨241,5216,5,false,true,558⟩,⟨242,5217,6,false,false,60610⟩]⟩,
   ⟨.face 29,[⟨243,5222,5,false,true,564⟩,⟨244,5223,6,false,false,60610⟩]⟩,
   ⟨.face 36,[⟨245,5226,5,false,true,414⟩,⟨246,5227,6,false,false,60610⟩]⟩]

theorem match59 : passed cols frame58 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 241 6) :=
  (batch columns_checked frame58_checked match59).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62181,![0,1,2,4,5,3]⟩,⟨60598,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62189,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60597,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 37,[⟨247,5230,4,false,false,227⟩]⟩,
   ⟨.face 38,[⟨248,5232,1,true,false,117991⟩]⟩,
   ⟨.face 40,[⟨249,5237,6,true,true,60611⟩]⟩,
   ⟨.face 44,[⟨250,5240,4,false,false,269⟩]⟩,
   ⟨.face 53,[⟨251,5243,6,true,true,60611⟩]⟩,
   ⟨.face 54,[⟨252,5247,1,true,true,118120⟩,⟨253,5248,6,true,true,60611⟩]⟩]

theorem match60 : passed cols frame59 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 247 7) :=
  (batch columns_checked frame59_checked match60).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60568,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62187,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60614,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,2,4,5,3]⟩,⟨62177,![0,1,2,4,5,3]⟩,⟨62184,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60613,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 20,[⟨254,5251,2,false,true,483⟩,⟨255,5252,6,false,false,60620⟩]⟩,
   ⟨.face 50,[⟨256,5255,2,false,true,687⟩,⟨257,5256,6,false,false,60620⟩]⟩,
   ⟨.face 53,[⟨258,5259,6,false,false,60620⟩]⟩]

theorem match61 : passed cols frame60 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 254 5) :=
  (batch columns_checked frame60_checked match61).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62200,![0,1,2,4,5,3]⟩,⟨60644,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60656,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62143,![0,1,3,4,5,2]⟩,⟨62168,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60643,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60655,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 13,[⟨259,5262,6,true,true,60655⟩]⟩,
   ⟨.face 28,[⟨260,5265,6,true,true,60655⟩]⟩,
   ⟨.face 56,[⟨261,5270,5,false,false,150⟩]⟩,
   ⟨.face 60,[⟨262,5273,5,false,false,174⟩]⟩]

theorem match62 : passed cols frame61 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 259 4) :=
  (batch columns_checked frame61_checked match62).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover42, ``cover43, ``cover44, ``cover46, ``cover47, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61, ``cover62] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame62 : Frame :=
  ⟨![0,1,5,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62174,![0,1,3,4,5,2]⟩,⟨62194,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62216,![0,1,2,3,5,4]⟩,⟨62217,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60686,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60685,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 40,[⟨270,5299,6,false,false,60686⟩]⟩,
   ⟨.face 63,[⟨271,5303,4,true,true,136128⟩]⟩]

theorem match65 : passed cols frame62 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 270 2) :=
  (batch columns_checked frame62_checked match65).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60690,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,3,4,5,2]⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨62196,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62214,![0,1,2,4,5,3]⟩,⟨62216,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62218,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60689,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 40,[⟨272,5308,6,true,true,60689⟩]⟩,
   ⟨.face 54,[⟨273,5318,2,false,false,137538⟩,⟨274,5319,6,false,false,60690⟩]⟩]

theorem match66 : passed cols frame63 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 272 3) :=
  (batch columns_checked frame63_checked match66).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62208,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62222,![0,1,3,4,5,2]⟩,⟨60711,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60730,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨62188,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60712,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60729,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 29,[⟨275,5322,6,true,true,60729⟩]⟩]

theorem match67 : passed cols frame64 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 275 1) :=
  (batch columns_checked frame64_checked match67).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,3,4,5,2]⟩,⟨62189,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62216,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60713,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60732,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨60714,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60731,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 36,[⟨276,5325,6,false,false,60732⟩]⟩,
   ⟨.face 40,[⟨277,5328,6,false,false,60732⟩]⟩,
   ⟨.face 45,[⟨278,5331,4,true,true,275⟩]⟩,
   ⟨.face 46,[⟨279,5334,4,true,true,281⟩]⟩,
   ⟨.face 54,[⟨280,5338,1,true,true,148608⟩]⟩]

theorem match68 : passed cols frame65 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 276 5) :=
  (batch columns_checked frame65_checked match68).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62154,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60717,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62209,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62224,![0,1,3,4,5,2]⟩,⟨60718,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 36,[⟨281,5341,3,false,false,220⟩]⟩]

theorem match69 : passed cols frame66 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 281 1) :=
  (batch columns_checked frame66_checked match69).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60613,![0,1,3,4,5,2]⟩,⟨60661,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60736,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60614,![0,1,3,4,5,2]⟩,⟨60662,![0,1,3,4,5,2]⟩,⟨62218,![0,1,3,4,5,2]⟩,⟨62225,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60735,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 58,[⟨282,5344,2,false,true,735⟩]⟩]

theorem match70 : passed cols frame67 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 282 1) :=
  (batch columns_checked frame67_checked match70).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62227,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60738,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60737,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 1,[⟨283,5345,1,false,false,8⟩]⟩,
   ⟨.face 8,[⟨284,5346,1,false,false,50⟩]⟩,
   ⟨.face 9,[⟨285,5347,1,false,false,56⟩]⟩,
   ⟨.face 16,[⟨286,5348,1,false,false,98⟩]⟩,
   ⟨.face 17,[⟨287,5349,1,false,false,104⟩]⟩,
   ⟨.face 24,[⟨288,5350,1,false,false,146⟩]⟩,
   ⟨.face 25,[⟨289,5351,1,false,false,152⟩]⟩,
   ⟨.face 32,[⟨290,5352,1,false,false,194⟩]⟩,
   ⟨.face 33,[⟨291,5353,1,false,false,200⟩]⟩,
   ⟨.face 36,[⟨292,5356,1,false,false,218⟩]⟩,
   ⟨.face 38,[⟨293,5359,1,false,false,218⟩]⟩,
   ⟨.face 40,[⟨294,5360,1,false,false,242⟩]⟩,
   ⟨.face 41,[⟨295,5361,1,false,false,248⟩]⟩,
   ⟨.face 44,[⟨296,5364,1,false,false,266⟩]⟩,
   ⟨.face 45,[⟨297,5367,1,false,false,272⟩]⟩,
   ⟨.face 48,[⟨298,5368,1,false,false,290⟩]⟩,
   ⟨.face 49,[⟨299,5369,1,false,false,296⟩]⟩,
   ⟨.face 56,[⟨300,5370,1,false,false,338⟩]⟩,
   ⟨.face 57,[⟨301,5371,1,false,false,344⟩,⟨302,5372,6,true,true,60737⟩]⟩]

theorem match71 : passed cols frame68 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 283 20) :=
  (batch columns_checked frame68_checked match71).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62129,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60740,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,4,5]⟩,⟨62229,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60739,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 3,[⟨303,5373,5,true,true,24⟩,⟨304,5374,6,false,false,60740⟩]⟩,
   ⟨.face 6,[⟨305,5377,6,false,false,60740⟩]⟩,
   ⟨.face 14,[⟨306,5382,6,false,false,60740⟩]⟩,
   ⟨.face 38,[⟨307,5385,6,false,false,60740⟩]⟩,
   ⟨.face 54,[⟨308,5390,5,true,true,138⟩]⟩]

theorem match72 : passed cols frame69 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 303 6) :=
  (batch columns_checked frame69_checked match72).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,2,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62130,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62231,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60742,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62227,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩,⟨62233,![0,1,2,3,4,5]⟩,⟨60741,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 1,[⟨309,5395,6,false,false,60742⟩]⟩]

theorem match73 : passed cols frame70 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 309 1) :=
  (batch columns_checked frame70_checked match73).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60748,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60747,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 61,[⟨310,5398,1,false,false,368⟩]⟩]

theorem match74 : passed cols frame71 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 310 1) :=
  (batch columns_checked frame71_checked match74).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62237,![0,1,2,3,5,4]⟩,⟨62239,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60762,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62134,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60761,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 19,[⟨311,5399,5,false,false,120⟩]⟩,
   ⟨.face 55,[⟨312,5402,6,true,true,60761⟩]⟩]

theorem match75 : passed cols frame72 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 311 2) :=
  (batch columns_checked frame72_checked match75).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62135,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62234,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60764,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,5,4]⟩,⟨62240,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60763,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 10,[⟨313,5407,6,false,false,60764⟩]⟩,
   ⟨.face 35,[⟨314,5408,6,false,false,60764⟩]⟩,
   ⟨.face 38,[⟨315,5411,6,false,false,60764⟩]⟩]

theorem match76 : passed cols frame73 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 313 3) :=
  (batch columns_checked frame73_checked match76).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,2,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62137,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62242,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60770,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62233,![0,1,2,4,5,3]⟩,⟨62236,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 32,[⟨316,5415,4,false,false,156678⟩]⟩,
   ⟨.face 45,[⟨317,5421,4,false,false,156806⟩]⟩,
   ⟨.face 53,[⟨318,5425,4,false,false,156878⟩]⟩,
   ⟨.face 54,[⟨319,5430,6,true,true,60769⟩]⟩,
   ⟨.face 55,[⟨320,5435,6,true,true,60769⟩]⟩]

theorem match77 : passed cols frame74 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 316 5) :=
  (batch columns_checked frame74_checked match77).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60776,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60775,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 61,[⟨321,5438,1,false,false,368⟩]⟩]

theorem match78 : passed cols frame75 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 321 1) :=
  (batch columns_checked frame75_checked match78).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62141,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60788,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60787,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 2,[⟨322,5441,5,true,true,18⟩]⟩,
   ⟨.face 11,[⟨323,5442,5,true,true,72⟩,⟨324,5443,6,false,false,60788⟩]⟩,
   ⟨.face 46,[⟨325,5446,6,false,false,60788⟩]⟩,
   ⟨.face 62,[⟨326,5451,5,true,true,186⟩]⟩]

theorem match79 : passed cols frame76 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 322 5) :=
  (batch columns_checked frame76_checked match79).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62142,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62244,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60792,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 7,[⟨327,5456,3,false,false,46⟩]⟩,
   ⟨.face 10,[⟨328,5459,3,false,false,16⟩]⟩,
   ⟨.face 35,[⟨329,5460,6,true,true,60791⟩]⟩,
   ⟨.face 38,[⟨330,5463,3,false,false,232⟩]⟩,
   ⟨.face 39,[⟨331,5466,6,false,false,60792⟩]⟩,
   ⟨.face 46,[⟨332,5469,3,false,false,232⟩]⟩,
   ⟨.face 58,[⟨333,5472,3,false,false,304⟩]⟩]

theorem match80 : passed cols frame77 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 327 7) :=
  (batch columns_checked frame77_checked match80).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,2,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62144,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62233,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60798,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62246,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60797,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups81 : List Group :=
  [⟨.face 6,[⟨334,5478,3,true,true,161936⟩]⟩,
   ⟨.face 37,[⟨335,5483,6,false,false,60798⟩]⟩,
   ⟨.face 46,[⟨336,5487,3,true,true,162424⟩]⟩,
   ⟨.face 54,[⟨337,5493,3,true,true,162512⟩]⟩]

theorem match81 : passed cols frame78 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 334 4) :=
  (batch columns_checked frame78_checked match81).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 61,[⟨338,5496,1,true,true,368⟩]⟩]

theorem match82 : passed cols frame79 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 338 1) :=
  (batch columns_checked frame79_checked match82).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62149,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62239,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60830,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62259,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60829,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 27,[⟨339,5497,6,false,false,60830⟩]⟩,
   ⟨.face 62,[⟨340,5502,5,true,true,186⟩,⟨341,5503,6,false,false,60830⟩]⟩]

theorem match83 : passed cols frame80 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 339 3) :=
  (batch columns_checked frame80_checked match83).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60832,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62150,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62240,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60831,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 43,[⟨342,5504,4,false,false,263⟩,⟨343,5505,6,true,true,60831⟩]⟩,
   ⟨.face 46,[⟨344,5508,6,true,true,60831⟩]⟩,
   ⟨.face 62,[⟨345,5511,4,false,false,281⟩]⟩]

theorem match84 : passed cols frame81 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 342 4) :=
  (batch columns_checked frame81_checked match84).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60834,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62151,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60833,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 43,[⟨346,5514,6,false,false,60834⟩]⟩,
   ⟨.face 51,[⟨347,5515,3,false,true,694⟩,⟨348,5516,6,false,false,60834⟩]⟩,
   ⟨.face 63,[⟨349,5519,3,true,true,334⟩]⟩]

theorem match85 : passed cols frame82 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 346 4) :=
  (batch columns_checked frame82_checked match85).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60842,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60841,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 0,[⟨350,5520,1,false,false,2⟩]⟩]

theorem match86 : passed cols frame83 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 350 1) :=
  (batch columns_checked frame83_checked match86).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62156,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60846,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62266,![0,1,2,3,4,5]⟩,⟨62267,![0,1,2,3,4,5]⟩,⟨60845,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 10,[⟨351,5523,6,true,true,60845⟩]⟩,
   ⟨.face 38,[⟨352,5526,2,false,false,207⟩]⟩,
   ⟨.face 54,[⟨353,5531,2,false,false,303⟩]⟩]

theorem match87 : passed cols frame84 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 351 3) :=
  (batch columns_checked frame84_checked match87).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62227,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,2,3,4,5]⟩,⟨62270,![0,1,2,3,4,5]⟩,⟨60848,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62264,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60847,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 7,[⟨354,5534,6,false,false,60848⟩]⟩,
   ⟨.face 12,[⟨355,5537,1,false,true,458⟩,⟨356,5538,6,false,false,60848⟩]⟩,
   ⟨.face 36,[⟨357,5541,1,true,true,218⟩]⟩,
   ⟨.face 38,[⟨358,5546,1,true,true,218⟩,⟨359,5547,6,false,false,60848⟩]⟩,
   ⟨.face 52,[⟨360,5552,1,true,true,314⟩,⟨361,5553,6,true,true,60847⟩]⟩,
   ⟨.face 54,[⟨362,5558,1,true,true,314⟩]⟩]

theorem match88 : passed cols frame85 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 354 9) :=
  (batch columns_checked frame85_checked match88).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨60556,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨60866,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60555,![0,2,3,4,5,1]⟩,⟨62228,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62279,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨60865,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 0,[⟨363,5563,5,false,false,6⟩]⟩,
   ⟨.face 7,[⟨364,5568,0,true,true,177264⟩,⟨365,5569,5,true,false,432⟩,⟨366,5570,6,true,true,60865⟩]⟩,
   ⟨.face 14,[⟨367,5573,5,true,false,474⟩,⟨368,5574,6,true,true,60865⟩]⟩,
   ⟨.face 22,[⟨369,5577,6,true,true,60865⟩]⟩,
   ⟨.face 30,[⟨370,5582,6,true,true,60865⟩]⟩,
   ⟨.face 39,[⟨371,5585,5,true,false,432⟩,⟨372,5586,6,true,true,60865⟩]⟩,
   ⟨.face 54,[⟨373,5589,5,false,false,138⟩]⟩]

theorem match89 : passed cols frame86 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 363 11) :=
  (batch columns_checked frame86_checked match89).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60869,![0,1,2,3,5,4]⟩,⟨60873,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60878,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62167,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62267,![0,1,2,4,5,3]⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60870,![0,1,2,3,5,4]⟩,⟨60874,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60877,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 6,[⟨374,5592,6,true,true,60877⟩]⟩,
   ⟨.face 36,[⟨375,5595,2,false,true,579⟩]⟩,
   ⟨.face 39,[⟨376,5598,6,false,false,60878⟩]⟩]

theorem match90 : passed cols frame87 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 374 3) :=
  (batch columns_checked frame87_checked match90).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,2,4,5,3]⟩,⟨62277,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60881,![0,1,2,3,5,4]⟩,⟨60885,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60890,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62233,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60882,![0,1,2,3,5,4]⟩,⟨60886,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60889,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 37,[⟨377,5601,6,true,true,60889⟩]⟩,
   ⟨.face 39,[⟨378,5604,6,true,true,60889⟩]⟩]

theorem match91 : passed cols frame88 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 377 2) :=
  (batch columns_checked frame88_checked match91).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover65, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover71, ``cover72, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover81, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover90, ``cover91] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumPacked2021_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns2021

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame89 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60906,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,4,5]⟩,⟨60905,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 0,[⟨379,5605,4,false,true,389⟩,⟨380,5606,4,true,true,5⟩]⟩,
   ⟨.face 1,[⟨381,5607,4,true,true,11⟩]⟩,
   ⟨.face 4,[⟨382,5608,4,true,true,29⟩]⟩,
   ⟨.face 5,[⟨383,5609,4,true,true,35⟩]⟩,
   ⟨.face 7,[⟨384,5610,4,true,true,47⟩]⟩,
   ⟨.face 8,[⟨385,5611,4,true,true,53⟩]⟩,
   ⟨.face 9,[⟨386,5612,4,true,true,59⟩]⟩,
   ⟨.face 12,[⟨387,5613,4,true,true,77⟩]⟩,
   ⟨.face 13,[⟨388,5614,4,true,true,83⟩]⟩,
   ⟨.face 14,[⟨389,5615,4,true,true,89⟩]⟩,
   ⟨.face 15,[⟨390,5616,4,true,true,95⟩]⟩]

theorem match92 : passed cols frame89 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 379 12) :=
  (batch columns_checked frame89_checked match92).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62172,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62280,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60910,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,4,5]⟩,⟨60909,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 23,[⟨391,5619,6,true,true,60909⟩]⟩,
   ⟨.face 26,[⟨392,5622,6,true,true,60909⟩]⟩,
   ⟨.face 54,[⟨393,5625,2,false,false,303⟩]⟩]

theorem match93 : passed cols frame90 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 391 3) :=
  (batch columns_checked frame90_checked match93).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62235,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,3,4,5]⟩,⟨60916,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62269,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62282,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60915,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 0,[⟨394,5630,6,false,false,60916⟩]⟩,
   ⟨.face 23,[⟨395,5633,6,false,false,60916⟩]⟩,
   ⟨.face 28,[⟨396,5636,6,false,false,60916⟩]⟩,
   ⟨.face 54,[⟨397,5639,1,true,true,314⟩]⟩]

theorem match94 : passed cols frame91 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 394 4) :=
  (batch columns_checked frame91_checked match94).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨60596,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62291,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60948,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60595,![0,2,3,4,5,1]⟩,⟨62237,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60947,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 30,[⟨398,5642,6,true,true,60947⟩]⟩,
   ⟨.face 55,[⟨399,5645,6,true,true,60947⟩]⟩]

theorem match95 : passed cols frame92 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 398 2) :=
  (batch columns_checked frame92_checked match95).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60598,![0,2,3,4,5,1]⟩,⟨62238,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62284,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60950,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60597,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60949,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 55,[⟨400,5648,6,false,false,60950⟩]⟩,
   ⟨.face 62,[⟨401,5651,4,false,true,665⟩,⟨402,5652,6,false,false,60950⟩]⟩]

theorem match96 : passed cols frame93 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 400 3) :=
  (batch columns_checked frame93_checked match96).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62187,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60873,![0,1,3,4,5,2]⟩,⟨62287,![0,1,3,4,5,2]⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60952,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60958,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60874,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60951,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 55,[⟨403,5655,6,true,true,60957⟩]⟩]

theorem match97 : passed cols frame94 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 403 1) :=
  (batch columns_checked frame94_checked match97).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62243,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60885,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60960,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60886,![0,1,3,4,5,2]⟩,⟨62290,![0,1,3,4,5,2]⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60959,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 53,[⟨404,5658,6,false,false,60966⟩]⟩,
   ⟨.face 55,[⟨405,5661,6,false,false,60966⟩]⟩]

theorem match98 : passed cols frame95 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 404 2) :=
  (batch columns_checked frame95_checked match98).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,4,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60986,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62245,![0,2,3,4,5,1]⟩,⟨62268,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,3,4,5]⟩,⟨62310,![0,1,2,3,4,5]⟩,⟨60985,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 46,[⟨406,5664,6,true,true,60985⟩]⟩,
   ⟨.face 52,[⟨407,5671,1,false,false,314⟩]⟩]

theorem match99 : passed cols frame96 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 406 2) :=
  (batch columns_checked frame96_checked match99).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,4,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨60644,![0,2,3,4,5,1]⟩,⟨62247,![0,2,3,4,5,1]⟩,⟨62278,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62320,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61018,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60643,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61017,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 6,[⟨408,5674,5,true,true,42⟩]⟩,
   ⟨.face 30,[⟨409,5677,6,false,false,61018⟩]⟩,
   ⟨.face 58,[⟨410,5682,5,true,true,162⟩]⟩]

theorem match100 : passed cols frame97 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 408 3) :=
  (batch columns_checked frame97_checked match100).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60646,![0,2,3,4,5,1]⟩,⟨62248,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60645,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 6,[⟨411,5685,3,false,false,40⟩]⟩,
   ⟨.face 7,[⟨412,5690,3,false,false,46⟩]⟩,
   ⟨.face 42,[⟨413,5693,6,true,true,61021⟩]⟩,
   ⟨.face 44,[⟨414,5696,6,true,true,61021⟩]⟩,
   ⟨.face 47,[⟨415,5699,6,true,true,61021⟩]⟩]

theorem match101 : passed cols frame98 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 411 5) :=
  (batch columns_checked frame98_checked match101).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60870,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61023,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61028,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62206,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60869,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62307,![0,1,3,4,5,2]⟩,⟨62315,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61024,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61027,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 44,[⟨416,5702,6,false,false,61028⟩]⟩,
   ⟨.face 47,[⟨417,5705,6,false,false,61028⟩]⟩]

theorem match102 : passed cols frame99 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 416 2) :=
  (batch columns_checked frame99_checked match102).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60882,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62310,![0,1,3,4,5,2]⟩,⟨62318,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61031,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61036,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62252,![0,2,3,4,5,1]⟩,⟨60881,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61032,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61035,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 14,[⟨418,5708,6,true,true,61035⟩]⟩,
   ⟨.face 47,[⟨419,5711,6,true,true,61035⟩]⟩]

theorem match103 : passed cols frame100 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 418 2) :=
  (batch columns_checked frame100_checked match103).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,4,5]⟩,⟨61072,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62325,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61071,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 62,[⟨420,5714,6,false,false,61072⟩]⟩]

theorem match104 : passed cols frame101 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 420 1) :=
  (batch columns_checked frame101_checked match104).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,5,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62216,![0,2,3,4,5,1]⟩,⟨62257,![0,2,3,4,5,1]⟩,⟨62289,![0,2,3,4,5,1]⟩,⟨62310,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 60,[⟨421,5719,6,false,false,61074⟩]⟩]

theorem match105 : passed cols frame102 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 421 1) :=
  (batch columns_checked frame102_checked match105).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60714,![0,2,3,4,5,1]⟩,⟨62260,![0,2,3,4,5,1]⟩,⟨62300,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62328,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61102,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60713,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61101,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 42,[⟨422,5722,6,false,false,61102⟩]⟩,
   ⟨.face 54,[⟨423,5725,4,true,true,233⟩]⟩]

theorem match106 : passed cols frame103 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 422 2) :=
  (batch columns_checked frame103_checked match106).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60718,![0,2,3,4,5,1]⟩,⟨62261,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61104,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60717,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62321,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62334,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61103,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 38,[⟨424,5728,6,true,true,61103⟩]⟩,
   ⟨.face 63,[⟨425,5731,3,false,false,334⟩]⟩]

theorem match107 : passed cols frame104 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 424 2) :=
  (batch columns_checked frame104_checked match107).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,3,4,5]⟩,⟨62339,![0,1,2,3,4,5]⟩,⟨61110,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61109,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 2,[⟨426,5732,6,false,false,61110⟩]⟩,
   ⟨.face 4,[⟨427,5733,0,false,true,409⟩,⟨428,5734,0,true,true,25⟩,⟨429,5735,6,false,false,61110⟩]⟩,
   ⟨.face 6,[⟨430,5736,0,false,true,421⟩,⟨431,5737,0,true,true,37⟩,⟨432,5738,6,false,false,61110⟩]⟩,
   ⟨.face 32,[⟨433,5741,0,true,true,193⟩]⟩,
   ⟨.face 33,[⟨434,5744,6,true,true,61109⟩]⟩,
   ⟨.face 37,[⟨435,5747,0,true,true,217⟩]⟩,
   ⟨.face 38,[⟨436,5750,6,false,false,61110⟩]⟩,
   ⟨.face 39,[⟨437,5755,0,true,true,229⟩,⟨438,5756,6,false,false,61110⟩,⟨439,5757,6,true,true,61109⟩]⟩,
   ⟨.face 41,[⟨440,5762,6,false,false,61110⟩]⟩,
   ⟨.face 45,[⟨441,5767,6,true,true,61109⟩]⟩,
   ⟨.face 46,[⟨442,5772,6,false,false,61110⟩]⟩,
   ⟨.face 49,[⟨443,5777,0,true,true,289⟩]⟩,
   ⟨.face 52,[⟨444,5782,0,true,true,313⟩,⟨445,5783,6,true,true,61109⟩]⟩,
   ⟨.face 53,[⟨446,5788,0,true,true,313⟩]⟩]

theorem match108 : passed cols frame105 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 426 21) :=
  (batch columns_checked frame105_checked match108).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62340,![0,1,2,3,4,5]⟩,⟨62341,![0,1,2,3,4,5]⟩,⟨62342,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61112,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62343,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61111,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 0,[⟨447,5789,5,false,false,6⟩,⟨448,5790,6,true,true,61111⟩]⟩,
   ⟨.face 8,[⟨449,5793,6,true,true,61111⟩]⟩,
   ⟨.face 9,[⟨450,5796,6,true,true,61111⟩]⟩,
   ⟨.face 13,[⟨451,5801,6,true,true,61111⟩]⟩,
   ⟨.face 37,[⟨452,5804,5,false,false,36⟩]⟩]

theorem match109 : passed cols frame106 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 447 6) :=
  (batch columns_checked frame106_checked match109).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62346,![0,1,2,3,5,4]⟩,⟨62349,![0,1,2,3,5,4]⟩,⟨61119,![0,1,2,3,5,4]⟩,⟨61123,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61128,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,2,3,5,4]⟩,⟨61124,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61127,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 7,[⟨453,5811,0,true,true,37⟩]⟩,
   ⟨.face 39,[⟨454,5816,0,true,true,229⟩]⟩]

theorem match110 : passed cols frame107 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 453 2) :=
  (batch columns_checked frame107_checked match110).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,3,4,5]⟩,⟨61129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 47,[⟨455,5819,4,true,true,287⟩]⟩]

theorem match111 : passed cols frame108 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 455 1) :=
  (batch columns_checked frame108_checked match111).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61134,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,2,3,4,5]⟩,⟨61133,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 22,[⟨456,5820,6,true,true,61133⟩]⟩,
   ⟨.face 53,[⟨457,5823,0,false,false,313⟩]⟩]

theorem match112 : passed cols frame109 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 456 2) :=
  (batch columns_checked frame109_checked match112).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨62133,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62350,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61136,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62352,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61135,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 38,[⟨458,5828,6,false,false,61136⟩]⟩,
   ⟨.face 52,[⟨459,5832,0,true,true,246980⟩]⟩,
   ⟨.face 53,[⟨460,5836,0,true,true,246988⟩]⟩]

theorem match113 : passed cols frame110 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 458 3) :=
  (batch columns_checked frame110_checked match113).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62355,![0,1,2,3,5,4]⟩,⟨62357,![0,1,2,3,5,4]⟩,⟨62359,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61146,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61145,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 56,[⟨461,5839,6,true,true,61145⟩]⟩,
   ⟨.face 57,[⟨462,5842,6,true,true,61145⟩]⟩]

theorem match114 : passed cols frame111 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 461 2) :=
  (batch columns_checked frame111_checked match114).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62337,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,3,4,5]⟩,⟨62368,![0,1,2,3,4,5]⟩,⟨61170,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61169,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 10,[⟨463,5843,6,false,false,61170⟩]⟩,
   ⟨.face 12,[⟨464,5844,0,false,true,457⟩,⟨465,5845,6,false,false,61170⟩]⟩,
   ⟨.face 14,[⟨466,5846,6,false,false,61170⟩]⟩,
   ⟨.face 41,[⟨467,5849,6,false,false,61170⟩]⟩,
   ⟨.face 44,[⟨468,5852,6,false,false,61170⟩]⟩,
   ⟨.face 46,[⟨469,5855,6,false,false,61170⟩]⟩,
   ⟨.face 63,[⟨470,5860,0,true,true,373⟩]⟩]

theorem match115 : passed cols frame112 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 463 8) :=
  (batch columns_checked frame112_checked match115).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![1,2,4,5,11],
   fun i b => (if b then ![⟨62140,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62369,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61174,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62339,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62368,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61173,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 6,[⟨471,5865,6,true,true,61173⟩]⟩,
   ⟨.face 38,[⟨472,5870,6,false,false,61174⟩]⟩,
   ⟨.face 41,[⟨473,5875,6,false,false,61174⟩]⟩,
   ⟨.face 44,[⟨474,5879,3,false,false,256358⟩]⟩,
   ⟨.face 45,[⟨475,5883,0,true,true,256364⟩]⟩,
   ⟨.face 46,[⟨476,5887,0,false,true,256373⟩]⟩,
   ⟨.face 47,[⟨477,5891,3,false,false,256382⟩]⟩]

theorem match116 : passed cols frame113 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 471 7) :=
  (batch columns_checked frame113_checked match116).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62370,![0,1,2,3,5,4]⟩,⟨62372,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61180,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62342,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61179,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 0,[⟨478,5894,5,false,false,6⟩]⟩,
   ⟨.face 1,[⟨479,5897,5,false,false,12⟩]⟩,
   ⟨.face 8,[⟨480,5898,5,false,false,54⟩,⟨481,5899,6,true,true,61179⟩]⟩,
   ⟨.face 13,[⟨482,5902,6,true,true,61179⟩]⟩,
   ⟨.face 29,[⟨483,5907,6,true,true,61179⟩]⟩]

theorem match117 : passed cols frame114 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 478 6) :=
  (batch columns_checked frame114_checked match117).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62368,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61197,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61202,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨62380,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61198,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61201,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 44,[⟨488,5914,6,true,true,61201⟩]⟩]

theorem match119 : passed cols frame115 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 488 1) :=
  (batch columns_checked frame115_checked match119).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62351,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,3,4,5]⟩,⟨61212,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61211,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 26,[⟨489,5915,6,false,false,61212⟩]⟩,
   ⟨.face 28,[⟨490,5916,0,false,true,553⟩,⟨491,5917,6,false,false,61212⟩]⟩,
   ⟨.face 30,[⟨492,5918,6,false,false,61212⟩]⟩,
   ⟨.face 63,[⟨493,5921,0,true,true,373⟩]⟩]

theorem match120 : passed cols frame116 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 489 5) :=
  (batch columns_checked frame116_checked match120).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![1,2,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61214,![0,1,2,3,4,5]⟩]
        else ![⟨62147,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62352,![0,1,3,4,5,2]⟩,⟨62368,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62382,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61213,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 40,[⟨494,5926,6,true,true,61213⟩]⟩,
   ⟨.face 45,[⟨495,5931,6,true,true,61213⟩]⟩,
   ⟨.face 63,[⟨496,5937,0,false,false,266298⟩,⟨497,5938,6,false,false,61214⟩]⟩]

theorem match121 : passed cols frame117 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 494 4) :=
  (batch columns_checked frame117_checked match121).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover119, ``cover120, ``cover121] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame118 : Frame :=
  ⟨![1,2,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62353,![0,1,3,4,5,2]⟩,⟨62369,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61216,![0,1,2,3,4,5]⟩]
        else ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62383,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61215,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 53,[⟨498,5942,0,false,false,266858⟩]⟩]

theorem match122 : passed cols frame118 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 498 1) :=
  (batch columns_checked frame118_checked match122).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62382,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61232,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,4,5,3]⟩,⟨62389,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61231,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 8,[⟨499,5945,6,false,false,61232⟩]⟩,
   ⟨.face 40,[⟨500,5946,4,true,true,245⟩]⟩,
   ⟨.face 48,[⟨501,5949,4,true,true,197⟩]⟩,
   ⟨.face 49,[⟨502,5952,4,true,true,203⟩]⟩]

theorem match123 : passed cols frame119 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 499 4) :=
  (batch columns_checked frame119_checked match123).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,3,4,5,2]⟩,⟨61197,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62391,![0,1,3,4,5,2]⟩,⟨62392,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61248,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61160,![0,1,3,4,5,2]⟩,⟨61198,![0,1,3,4,5,2]⟩,⟨62384,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61247,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 63,[⟨503,5957,0,true,true,373⟩]⟩]

theorem match124 : passed cols frame120 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 503 1) :=
  (batch columns_checked frame120_checked match124).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨62155,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62393,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,4,5]⟩,⟨62396,![0,1,2,3,4,5]⟩,⟨61250,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62394,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61249,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 6,[⟨504,5962,2,true,true,15⟩]⟩,
   ⟨.face 36,[⟨505,5967,2,true,true,195⟩]⟩,
   ⟨.face 37,[⟨506,5970,2,true,true,201⟩]⟩,
   ⟨.face 41,[⟨507,5975,6,false,false,61250⟩]⟩,
   ⟨.face 52,[⟨508,5982,2,true,true,291⟩]⟩,
   ⟨.face 54,[⟨509,5991,2,true,true,303⟩]⟩]

theorem match125 : passed cols frame121 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 504 6) :=
  (batch columns_checked frame121_checked match125).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62400,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61254,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,1,2,3,4,5]⟩,⟨62402,![0,1,2,3,4,5]⟩,⟨61253,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 6,[⟨510,5992,6,true,true,61253⟩]⟩]

theorem match126 : passed cols frame122 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 510 1) :=
  (batch columns_checked frame122_checked match126).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨62161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62341,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61267,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61272,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61268,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62406,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61271,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 1,[⟨511,5995,6,false,false,61272⟩]⟩,
   ⟨.face 13,[⟨512,5998,6,false,false,61272⟩]⟩,
   ⟨.face 21,[⟨513,6001,6,false,false,61272⟩]⟩,
   ⟨.face 39,[⟨514,6003,1,false,false,281134⟩]⟩,
   ⟨.face 48,[⟨515,6010,5,true,true,102⟩]⟩,
   ⟨.face 49,[⟨516,6015,5,true,true,108⟩]⟩,
   ⟨.face 52,[⟨517,6020,5,true,true,126⟩]⟩,
   ⟨.face 53,[⟨518,6023,5,true,true,132⟩,⟨519,6024,6,true,true,61271⟩]⟩]

theorem match127 : passed cols frame123 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 511 9) :=
  (batch columns_checked frame123_checked match127).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61275,![0,1,2,3,5,4]⟩,⟨61279,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61284,![0,1,2,3,4,5]⟩]
        else ![⟨62164,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62405,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨61276,![0,1,2,3,5,4]⟩,⟨61280,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61283,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 5,[⟨520,6027,2,true,false,393⟩,⟨521,6028,6,true,true,61283⟩]⟩,
   ⟨.face 38,[⟨522,6033,2,false,false,207⟩]⟩]

theorem match128 : passed cols frame124 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 520 3) :=
  (batch columns_checked frame124_checked match128).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61290,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61307,![0,1,2,3,5,4]⟩,⟨61311,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61316,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62349,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61289,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61308,![0,1,2,3,5,4]⟩,⟨61312,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61315,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 33,[⟨523,6036,6,false,false,61316⟩]⟩,
   ⟨.face 38,[⟨524,6039,6,false,false,61316⟩]⟩]

theorem match129 : passed cols frame125 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 523 2) :=
  (batch columns_checked frame125_checked match129).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨62170,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62408,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,3,4,5]⟩,⟨61332,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62411,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61331,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 22,[⟨525,6044,2,true,true,111⟩]⟩,
   ⟨.face 52,[⟨526,6049,2,true,true,291⟩]⟩,
   ⟨.face 54,[⟨527,6056,2,true,true,303⟩]⟩]

theorem match130 : passed cols frame126 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 525 3) :=
  (batch columns_checked frame126_checked match130).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62180,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62356,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61356,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61370,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62407,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61355,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62423,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61369,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 20,[⟨528,6059,5,true,true,126⟩]⟩,
   ⟨.face 29,[⟨529,6062,5,false,true,564⟩,⟨530,6063,6,false,false,61370⟩]⟩,
   ⟨.face 37,[⟨531,6066,6,false,false,61370⟩]⟩,
   ⟨.face 53,[⟨532,6067,6,false,false,61370⟩]⟩]

theorem match131 : passed cols frame127 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 528 5) :=
  (batch columns_checked frame127_checked match131).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61358,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61372,![0,1,2,3,4,5]⟩]
        else ![⟨62181,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62357,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62410,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61371,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 36,[⟨533,6070,6,true,true,61371⟩]⟩]

theorem match132 : passed cols frame128 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 533 1) :=
  (batch columns_checked frame128_checked match132).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨62184,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨61374,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61380,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61280,![0,1,3,4,5,2]⟩,⟨62413,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61373,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61379,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 21,[⟨534,6073,6,false,false,61380⟩]⟩,
   ⟨.face 51,[⟨535,6076,6,false,false,61380⟩]⟩,
   ⟨.face 54,[⟨536,6081,2,true,true,303⟩]⟩]

theorem match133 : passed cols frame129 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 534 3) :=
  (batch columns_checked frame129_checked match133).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62365,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61311,![0,1,3,4,5,2]⟩,⟨62419,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61387,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61402,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61408,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61312,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61388,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61401,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61407,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 20,[⟨537,6084,0,true,false,505⟩]⟩,
   ⟨.face 21,[⟨538,6087,6,true,true,61407⟩]⟩,
   ⟨.face 49,[⟨539,6090,6,true,true,61407⟩]⟩,
   ⟨.face 53,[⟨540,6091,6,false,false,61408⟩]⟩]

theorem match134 : passed cols frame130 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 537 4) :=
  (batch columns_checked frame130_checked match134).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61416,![0,1,2,3,4,5]⟩]
        else ![⟨62190,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62394,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62428,![0,1,2,3,4,5]⟩,⟨62429,![0,1,2,3,4,5]⟩,⟨61415,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 41,[⟨541,6095,6,true,true,61415⟩]⟩,
   ⟨.face 63,[⟨542,6102,2,false,false,357⟩]⟩]

theorem match135 : passed cols frame131 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 541 2) :=
  (batch columns_checked frame131_checked match135).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,4,5,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62429,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61420,![0,1,2,3,4,5]⟩]
        else ![⟨62191,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62366,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,5,4]⟩,⟨62427,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62430,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61419,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 41,[⟨543,6106,3,true,true,316916⟩]⟩]

theorem match136 : passed cols frame132 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 543 1) :=
  (batch columns_checked frame132_checked match136).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61444,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61458,![0,1,2,3,4,5]⟩]
        else ![⟨62201,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62373,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61443,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62441,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61457,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 1,[⟨544,6112,2,true,false,326607⟩,⟨545,6113,3,true,true,10⟩]⟩,
   ⟨.face 36,[⟨546,6118,3,true,true,220⟩,⟨547,6119,6,false,false,61458⟩]⟩,
   ⟨.face 41,[⟨548,6123,2,true,false,327035⟩,⟨549,6124,3,true,true,202⟩]⟩,
   ⟨.face 44,[⟨550,6129,3,true,true,220⟩,⟨551,6130,6,false,false,61458⟩]⟩,
   ⟨.face 47,[⟨552,6133,3,true,true,238⟩]⟩]

theorem match137 : passed cols frame133 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 544 9) :=
  (batch columns_checked frame133_checked match137).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61276,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62429,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61459,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61464,![0,1,2,3,4,5]⟩]
        else ![⟨62203,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61275,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨61460,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61463,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 40,[⟨553,6137,0,false,false,328578⟩,⟨554,6138,6,true,true,61463⟩]⟩,
   ⟨.face 46,[⟨555,6143,2,false,false,255⟩]⟩]

theorem match138 : passed cols frame134 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 553 3) :=
  (batch columns_checked frame134_checked match138).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨62210,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62411,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,1,2,3,4,5]⟩,⟨61510,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61509,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 63,[⟨556,6148,2,true,true,357⟩]⟩]

theorem match139 : passed cols frame135 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 556 1) :=
  (batch columns_checked frame135_checked match139).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,5,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61512,![0,1,2,3,4,5]⟩]
        else ![⟨62211,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62382,![0,2,3,4,5,1]⟩,⟨62412,![0,2,3,4,5,1]⟩,⟨62429,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62443,![0,1,2,4,5,3]⟩,⟨62445,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62447,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 63,[⟨557,6155,6,false,false,61512⟩]⟩]

theorem match140 : passed cols frame136 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 557 1) :=
  (batch columns_checked frame136_checked match140).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61531,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61550,![0,1,2,3,4,5]⟩]
        else ![⟨62223,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62389,![0,2,3,4,5,1]⟩,⟨62424,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62445,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61532,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61549,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 37,[⟨558,6158,6,true,true,61549⟩]⟩,
   ⟨.face 41,[⟨559,6161,6,true,true,61549⟩]⟩,
   ⟨.face 44,[⟨560,6164,6,true,true,61549⟩]⟩,
   ⟨.face 57,[⟨561,6167,4,false,false,251⟩]⟩]

theorem match141 : passed cols frame137 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 558 4) :=
  (batch columns_checked frame137_checked match141).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62441,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61535,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61552,![0,1,2,3,4,5]⟩]
        else ![⟨62224,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62390,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61536,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61551,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 52,[⟨562,6170,6,false,false,61552⟩]⟩]

theorem match142 : passed cols frame138 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 562 1) :=
  (batch columns_checked frame138_checked match142).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61374,![0,2,3,4,5,1]⟩,⟨61460,![0,2,3,4,5,1]⟩,⟨62447,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61554,![0,1,2,3,4,5]⟩]
        else ![⟨62225,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61373,![0,2,3,4,5,1]⟩,⟨61459,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61553,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 63,[⟨563,6173,2,false,false,357⟩]⟩]

theorem match143 : passed cols frame139 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 563 1) :=
  (batch columns_checked frame139_checked match143).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![2,3,4,5,7],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62453,![0,1,2,3,4,5]⟩,⟨62454,![0,1,2,3,4,5]⟩,⟨61570,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62452,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61569,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 6,[⟨564,6174,6,false,false,61570⟩]⟩]

theorem match144 : passed cols frame140 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 564 1) :=
  (batch columns_checked frame140_checked match144).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,2,3,4,5]⟩,⟨62459,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62340,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62460,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 7,[⟨565,6177,6,true,true,61579⟩]⟩,
   ⟨.face 39,[⟨566,6180,6,true,true,61579⟩]⟩]

theorem match145 : passed cols frame141 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 565 2) :=
  (batch columns_checked frame141_checked match145).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![2,3,4,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62451,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62462,![0,1,2,3,4,5]⟩,⟨62463,![0,1,2,3,4,5]⟩,⟨61582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62341,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62461,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 36,[⟨567,6185,6,true,true,61581⟩]⟩]

theorem match146 : passed cols frame142 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 567 1) :=
  (batch columns_checked frame142_checked match146).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61588,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62463,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 37,[⟨568,6188,1,true,true,224⟩]⟩]

theorem match147 : passed cols frame143 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 568 1) :=
  (batch columns_checked frame143_checked match147).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62346,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62454,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61593,![0,1,2,3,5,4]⟩,⟨61597,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61602,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62466,![0,1,2,3,5,4]⟩,⟨61594,![0,1,2,3,5,4]⟩,⟨61598,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61601,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 39,[⟨569,6191,0,false,false,229⟩]⟩]

theorem match148 : passed cols frame144 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 569 1) :=
  (batch columns_checked frame144_checked match148).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62460,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62476,![0,1,2,3,5,4]⟩,⟨62478,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61652,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62354,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61651,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 18,[⟨570,6192,5,false,false,114⟩]⟩,
   ⟨.face 22,[⟨571,6195,6,true,true,61651⟩]⟩,
   ⟨.face 51,[⟨572,6196,6,true,true,61651⟩]⟩]

theorem match149 : passed cols frame145 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 570 3) :=
  (batch columns_checked frame145_checked match149).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62355,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62467,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62477,![0,1,2,3,5,4]⟩,⟨62479,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 39,[⟨573,6199,4,true,true,239⟩]⟩]

theorem match150 : passed cols frame146 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 573 1) :=
  (batch columns_checked frame146_checked match150).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61734,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61733,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 5,[⟨574,6202,1,true,true,32⟩]⟩,
   ⟨.face 57,[⟨575,6203,6,false,false,61734⟩]⟩]

theorem match151 : passed cols frame147 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 574 2) :=
  (batch columns_checked frame147_checked match151).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62386,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62479,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62505,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62513,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 42,[⟨576,6204,4,false,true,641⟩,⟨577,6205,4,true,true,257⟩,⟨578,6206,6,false,false,61802⟩]⟩,
   ⟨.face 50,[⟨579,6209,4,true,true,209⟩]⟩,
   ⟨.face 51,[⟨580,6212,4,true,true,215⟩]⟩,
   ⟨.face 59,[⟨581,6213,6,false,false,61802⟩]⟩]

theorem match152 : passed cols frame148 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 576 6) :=
  (batch columns_checked frame148_checked match152).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62387,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61804,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62498,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62514,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61803,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 35,[⟨582,6216,6,true,true,61803⟩]⟩]

theorem match153 : passed cols frame149 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 582 1) :=
  (batch columns_checked frame149_checked match153).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61812,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61811,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 0,[⟨583,6217,1,true,true,2⟩]⟩]

theorem match154 : passed cols frame150 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 583 1) :=
  (batch columns_checked frame150_checked match154).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![2,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61816,![0,1,2,3,4,5]⟩]
        else ![⟨62260,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62484,![0,2,3,4,5,1]⟩,⟨62503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62513,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62516,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61815,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 42,[⟨584,6222,6,true,true,61815⟩]⟩,
   ⟨.face 63,[⟨585,6226,0,false,false,415162⟩]⟩]

theorem match155 : passed cols frame151 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 584 2) :=
  (batch columns_checked frame151_checked match155).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137, ``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame152 : Frame :=
  ⟨![2,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62391,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61674,![0,2,3,4,5,1]⟩,⟨61744,![0,2,3,4,5,1]⟩,⟨62510,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61820,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61673,![0,2,3,4,5,1]⟩,⟨61743,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62516,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61819,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 63,[⟨586,6229,0,false,false,373⟩]⟩]

theorem match156 : passed cols frame152 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 586 1) :=
  (batch columns_checked frame152_checked match156).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![3,4,5,6,7],
   fun i b => (if b then ![⟨62263,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62518,![0,1,2,3,4,5]⟩,⟨62519,![0,1,2,3,4,5]⟩,⟨61824,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62393,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61823,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 38,[⟨587,6234,2,true,true,207⟩]⟩,
   ⟨.face 54,[⟨588,6241,2,true,true,303⟩]⟩]

theorem match157 : passed cols frame153 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 587 2) :=
  (batch columns_checked frame153_checked match157).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![3,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62520,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61826,![0,1,2,3,4,5]⟩]
        else ![⟨62264,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62451,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62521,![0,1,2,3,4,5]⟩,⟨62522,![0,1,2,3,4,5]⟩,⟨61825,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 39,[⟨589,6244,6,true,true,61825⟩]⟩,
   ⟨.face 52,[⟨590,6251,1,false,false,314⟩]⟩,
   ⟨.face 53,[⟨591,6256,1,false,false,320⟩,⟨592,6257,6,false,false,61826⟩]⟩,
   ⟨.face 54,[⟨593,6264,1,false,false,314⟩]⟩]

theorem match158 : passed cols frame154 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 589 5) :=
  (batch columns_checked frame154_checked match158).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![3,4,5,7,8],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62524,![0,1,2,3,4,5]⟩,⟨62525,![0,1,2,3,4,5]⟩,⟨61834,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62523,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61833,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 0,[⟨594,6265,0,true,true,1⟩]⟩,
   ⟨.face 35,[⟨595,6268,0,true,true,205⟩]⟩]

theorem match159 : passed cols frame155 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 594 2) :=
  (batch columns_checked frame155_checked match159).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨61267,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62526,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨61866,![0,1,2,3,4,5]⟩]
        else ![⟨62271,![1,2,3,4,5,0]⟩,⟨61268,![1,2,3,4,5,0]⟩,⟨62458,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62527,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨61865,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 6,[⟨596,6271,5,false,false,42⟩]⟩,
   ⟨.face 23,[⟨597,6274,6,true,true,61865⟩]⟩,
   ⟨.face 52,[⟨598,6280,1,false,false,427190⟩]⟩,
   ⟨.face 54,[⟨599,6285,5,false,false,138⟩]⟩]

theorem match160 : passed cols frame156 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 596 4) :=
  (batch columns_checked frame156_checked match160).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨62274,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61869,![0,1,2,3,5,4]⟩,⟨61873,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61878,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62405,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61870,![0,1,2,3,5,4]⟩,⟨61874,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61877,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 7,[⟨600,6288,2,true,true,21⟩]⟩,
   ⟨.face 37,[⟨601,6291,6,false,false,61878⟩]⟩]

theorem match161 : passed cols frame157 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 600 2) :=
  (batch columns_checked frame157_checked match161).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62522,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61881,![0,1,2,3,5,4]⟩,⟨61885,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61890,![0,1,2,3,4,5]⟩]
        else ![⟨62277,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62463,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61882,![0,1,2,3,5,4]⟩,⟨61886,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61889,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 6,[⟨602,6296,1,false,false,26⟩]⟩,
   ⟨.face 7,[⟨603,6299,6,true,true,61889⟩]⟩,
   ⟨.face 36,[⟨604,6302,6,true,true,61889⟩]⟩,
   ⟨.face 38,[⟨605,6305,1,false,false,218⟩]⟩]

theorem match162 : passed cols frame158 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 602 4) :=
  (batch columns_checked frame158_checked match162).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61289,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61899,![0,1,2,3,5,4]⟩,⟨61903,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61908,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61290,![1,2,3,4,5,0]⟩,⟨62466,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62525,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61900,![0,1,2,3,5,4]⟩,⟨61904,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61907,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 7,[⟨606,6310,0,true,true,37⟩,⟨607,6311,6,false,false,61908⟩]⟩,
   ⟨.face 35,[⟨608,6314,6,false,false,61908⟩]⟩]

theorem match163 : passed cols frame159 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 606 3) :=
  (batch columns_checked frame159_checked match163).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62408,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62518,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62529,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61932,![0,1,2,3,4,5]⟩]
        else ![⟨62280,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62531,![0,1,2,3,4,5]⟩,⟨61931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 54,[⟨610,6320,2,false,false,303⟩]⟩]

theorem match165 : passed cols frame160 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 610 1) :=
  (batch columns_checked frame160_checked match165).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![3,5,6,8,10],
   fun i b => (if b then ![⟨62282,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62468,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62534,![0,1,2,3,4,5]⟩,⟨61938,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62521,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61937,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 54,[⟨611,6325,1,true,true,314⟩]⟩]

theorem match166 : passed cols frame161 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 611 1) :=
  (batch columns_checked frame161_checked match166).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![3,5,7,8,11],
   fun i b => (if b then ![⟨62284,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62525,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62528,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62537,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61952,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62536,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61951,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 7,[⟨612,6330,6,false,false,61952⟩]⟩,
   ⟨.face 51,[⟨613,6334,0,true,true,447932⟩]⟩]

theorem match167 : passed cols frame162 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 612 2) :=
  (batch columns_checked frame162_checked match167).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![4,5,6,7,9],
   fun i b => (if b then ![⟨62301,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62541,![0,1,2,3,4,5]⟩,⟨62542,![0,1,2,3,4,5]⟩,⟨62010,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62425,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62009,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 63,[⟨614,6339,2,true,true,357⟩]⟩]

theorem match168 : passed cols frame163 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 614 1) :=
  (batch columns_checked frame163_checked match168).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![4,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62016,![0,1,2,3,4,5]⟩]
        else ![⟨62303,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62487,![1,2,3,4,5,0]⟩,⟨62520,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![0,1,2,3,4,5]⟩,⟨62545,![0,1,2,3,4,5]⟩,⟨62015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 63,[⟨615,6344,1,false,false,368⟩]⟩]

theorem match169 : passed cols frame164 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 615 1) :=
  (batch columns_checked frame164_checked match169).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![4,6,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨61441,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨62312,![1,2,3,4,5,0]⟩,⟨61442,![1,2,3,4,5,0]⟩,⟨62495,![1,2,3,4,5,0]⟩,⟨62526,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62550,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 63,[⟨616,6347,5,false,false,192⟩]⟩]

theorem match170 : passed cols frame165 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 616 1) :=
  (batch columns_checked frame165_checked match170).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![4,6,8,9,11],
   fun i b => (if b then ![⟨62318,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62500,![1,2,3,4,5,0]⟩,⟨61881,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62065,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62070,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61882,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62545,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62069,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 44,[⟨617,6350,6,false,false,62070⟩]⟩]

theorem match171 : passed cols frame166 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 617 1) :=
  (batch columns_checked frame166_checked match171).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![5,6,7,9,10],
   fun i b => (if b then ![⟨62322,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62529,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,3,4,5]⟩,⟨62094,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62442,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62541,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 63,[⟨618,6353,2,true,true,357⟩]⟩]

theorem match172 : passed cols frame167 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 618 1) :=
  (batch columns_checked frame167_checked match172).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![5,6,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,2,3,4,5]⟩]
        else ![⟨62325,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62507,![1,2,3,4,5,0]⟩,⟨62532,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,1,2,3,4,5]⟩,⟨62099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 63,[⟨619,6356,1,false,false,368⟩]⟩]

theorem match173 : passed cols frame168 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 619 1) :=
  (batch columns_checked frame168_checked match173).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨62333,![1,2,3,4,5,0]⟩,⟨61531,![1,2,3,4,5,0]⟩,⟨62513,![1,2,3,4,5,0]⟩,⟨62539,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62552,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61532,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 43,[⟨620,6360,6,false,false,62120⟩]⟩,
   ⟨.face 46,[⟨621,6363,6,false,false,62120⟩]⟩]

theorem match174 : passed cols frame169 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 620 2) :=
  (batch columns_checked frame169_checked match174).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨62334,![1,2,3,4,5,0]⟩,⟨61535,![1,2,3,4,5,0]⟩,⟨62514,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61536,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62551,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 39,[⟨622,6366,6,true,true,62121⟩]⟩]

theorem match175 : passed cols frame170 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 622 1) :=
  (batch columns_checked frame170_checked match175).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover156, ``cover157, ``cover158, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section SumComplete2021
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumStress2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked2021_00
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked2021_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch2021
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
  (Covers.append (Covers.append (Covers.append cover168 cover169) (Covers.append cover170 cover171)) (Covers.append (Covers.append cover172 cover173) (Covers.append cover174 (Covers.append cover175 cover176))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered packet7_covered)))

theorem complete : Covers (List.range 624) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch2021

-- cert35 section MultiArith2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete2021

/-! Interpret the four determinant blocks of the point 2021 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary2021 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup2021.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup2021.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace2021.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts2021.bindings base B r
  have low' : Trace414.Low (MinorProducts2021.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts2021.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts2021.truth base B r,MinorProducts2021.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts2021.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace2021.sound prod
    (SumBatch2021.all SumBatch2021.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section MultiEnd2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith2021

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace2021
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x765962904,0x365000100) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace2021

-- cert35 section Point2021Section
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio2021Keys
-- cert35 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd2021

/-! Qualitative permanence for all 26 signed applications of point 2021.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point2021Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio2021Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace2021.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem twenty_six :
    keys.length = 26 ∧ keys.Nodup ∧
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
  for decl in #[``resolved, ``end_to_end, ``twenty_six, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point2021Section

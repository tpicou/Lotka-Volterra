import Maths.SixSpeciesClassification.Hybrid.DirectRefute1355
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.PortfolioDirectKeys

-- cert36 section MultiRefute1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 1355 reverse unit propagation certificate.
Both branches of the original query remain. There is no portfolio premise. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section MultiPrefix1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 4009
def cramer : Clauses := (raw.drop 4009).take 204
def walls : Clauses := (raw.drop 4213).take 175
def columns : Clauses := (raw.drop 4388).take 237
def incidence : Clauses := (raw.drop 4625).take 1608
def gains : Clauses := (raw.drop 6233).take 805
def ordered : Clauses := raw.drop 7038
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 7248 ∧
    weak.length = 4009 ∧
    cramer.length = 204 ∧
    walls.length = 175 ∧
    columns.length = 237 ∧
    incidence.length = 1608 ∧
    gains.length = 805 ∧
    ordered.length = 210 := by
  have total : raw.length = 7248 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,total]

theorem assemble {v : Nat → Prop}
    (h0 : All v weak)
    (h1 : All v cramer)
    (h2 : All v walls)
    (h3 : All v columns)
    (h4 : All v incidence)
    (h5 : All v gains)
    (h6 : All v ordered) : All v raw := by
  refine join 4009 h0 ?_
  refine join 204 h1 ?_
  rw [List.drop_drop]
  refine join 175 h2 ?_
  rw [List.drop_drop]
  refine join 237 h3 ?_
  rw [List.drop_drop]
  refine join 1608 h4 ?_
  rw [List.drop_drop]
  refine join 805 h5 ?_
  rw [List.drop_drop]
  exact h6

open Lean Elab Command in
run_cmd do
  for decl in #[``sizes,``assemble] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section MultiGraph1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/1355.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section MultiDirect1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

/-! The retained weak, strict, arithmetic and prefix clauses already exclude
both alternatives of the failed wall test. There is no portfolio premise. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiDirect1355
open Maths.Counterexample
open ProfileAFormalFaces (formalFace_unique_of_principal)
open TraceBlocks (Clauses All)
open LastThree.Masks

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem required (d : Core.Layout)
    {raw weak gains initial arithmetic : Clauses}
    {table : MinorLinks.Dictionary}
    (graph : ∀ {v}, Trace414.GraphRules v → All v weak)
    (strict : ∀ {v}, PortfolioPredecessor.Strict v → All v gains)
    (short : ((weak ++ gains).all fun c => c.all fun l => decide (l.1 < 60501)) = true)
    (prefix_ok : Core.sub (Core.ordered d) initial = true)
    (space : (arithmetic.all fun c => c.all fun l => Core.freeSlot d l.1) = true)
    (assemble : ∀ {v}, All v (weak ++ gains) → All v initial → All v arithmetic → All v raw)
    (arith : Core.Arithmetic (0x5e9c72c20,0x440430c00) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (0x5e9c72c20,0x440430c00) := by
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
    obtain ⟨z,ok,p,aux⟩ := Core.extend_aux d ((Core.primaries pp).of_agree keep)
    apply impossible z
    refine assemble ?_ (Core.sub_sound prefix_ok (Core.ordered_sound d e p aux))
      (Core.free_sound d space ok ar)
    exact Core.preserve (fun n hn => (ok n (Core.below_free d hn)).trans (keep n hn))
      (Core.bounded_of_all short) (Core.all_append (graph (Core.primary_graph e pp full))
        (strict (Core.primary_strict e pp)))
  exact ⟨Classical.byContradiction fun cyc => no (.inl cyc),fun comp => no (.inr comp)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiDirect1355

-- cert36 section MultiTrace1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiDirect1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph1355

/-! Direct wall proof at point 1355. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62672,544809,592692,by decide,by decide,by decide⟩

theorem blocks_checked : Core.sub (Core.ordered layout) ordered = true := by decide +kernel

theorem short : ((weak ++ gains).all fun c => c.all fun l => decide (l.1 < 60501)) = true := by
  decide +kernel

theorem free : (arithmetic.all fun c => c.all fun l => Core.freeSlot layout l.1) = true := by
  decide +kernel

theorem join_rest {v : Nat → Prop} (graph : All v (weak ++ gains))
    (ord : All v ordered) (ar : All v arithmetic) : All v raw := by
  obtain ⟨w,g⟩ := Core.split_all graph
  unfold arithmetic at ar
  obtain ⟨cr,ar⟩ := Core.split_all ar
  obtain ⟨wa,ar⟩ := Core.split_all ar
  obtain ⟨col,inc⟩ := Core.split_all ar
  exact assemble w cr wa col inc g ord

theorem required_of_arithmetic {t : MinorLinks.Dictionary}
    (arith : Core.Arithmetic (0x5e9c72c20,0x440430c00) t arithmetic) :
    WallInput.Required (0x5e9c72c20,0x440430c00) :=
  MultiDirect1355.required layout graph_sound gains_sound short blocks_checked free
    join_rest arith impossible

open Lean Elab Command in
run_cmd do
  for decl in #[``blocks_checked,``short,``free,``join_rest,``required_of_arithmetic] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section MultiCramer1355
-- Generated by generate.py from the portfolio core at 1355 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary1355
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x5e9c72c20,0x440430c00)

private def page (p : Nat) : Nat :=
  if p < 17 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x915d0f47b6568608553c619c805df836b73f92a32d48fc7492339c488ce391c40b481d5291547a47adc190e4e9473e30929a9848f3df922b0748844e91bb764814bd914be547a52c90dc5447359b92920348eb4a922272487bb991b2e1480c28914350479c9790d3bf472d0690642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c4803938655923caed9913abb4794028b905e41e9a590cb2a4724718b20cd417a147a21b6307afd905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x915db847b6ff8bb35b420ca292a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd4736449292ac48ebf392231b487c6291b38a480cd19143f9479d4090d468472daf9064d746be1e8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d8c9a6942f3b091d535482e7c8c2ad842841f92abc2490509923c314895788c91d442eb1b91cca04825e78c2243427b8a
        else
          if p < 3 then
            0x923e2c48977391ce9b4827e2915f0a47b85192c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92ad1449065b923d834896ca91cdf2482739915e6147b7a892a47f48fdc69234ee488e3591c55d481ea49155cc47af13929bea48f531922c594885a091bcc848160f914d3747a67e92c62a491f7192bd954916dc924e0448a74b8ca3a742fcee92b500490e4792456f489eb691d5de482f258681243cda6b92ac6b4905b2923cda48962191cd49482690
          else
            0x90d475472dbc9064e446be2b8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a8c9db642f6fd91d8824831c98c2e2542876c92c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092ae664907ad923ed548981c91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd490704
      else
        if p < 6 then
          if p < 5 then
            0x92bda24916e9924e1148a7588ca3b442fcfb92b50d490e5492457c489ec38c9b1f42f46691d5eb482f328c2b8e4284d58681313cda7892ac784905bf923ce748962e91cd5648269d86789c3cd1e3915dc547b70c8bb368420caf92a3e348fd2a923452488d9991c4c1481e0891553047ae778baad342041a90e59f473ee6929b4e48f495922bbd48850491bc2c481573914c9b47a5e28ba23e41fb8590dd0a4736519292b948ec00922328487c6f91b397480cde914406479d4d8b99a941f2f0
          else
            0x92b65f490fa69246ce48a0158c9c7142f5b891d73d4830848c2ce042862792adca490711923e3948978091cea84827ef915f1747b85e92c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c8c9bc842f50f91d694482fdb8c2c3742857e92ad21490668923d904896d791cdff482746915e6e47b7b592a48c48fdd39234fb488e4291c56a481eb19155d947af2090e648473f8f929bf748f53e922c664885ad91bcd548161c914d4447a68b90ddb34736fa92c637491f7e
        else
          if p < 7 then
            0x90e655473f9c929c0448f54b914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d9250b548a9fc92b7b14910f892482048a1678c9dc342f70a91d88f4831d68c2e3242877992c83249217992bf9d4918e492500c48a95392b70849104f92477748a0be8c9d1a42f66191d7e648312d8c2d894286d092ae734907ba923ee248982991cf51482898915fc047b90792c7894920d092bef449183b924f6348a8aa
          else
            0x92482d48a17491d89c4831e38683e23cdd2992c83f49218692bfaa4918f192b71549105c92478448a0cb91d7f348313a92ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf0149184892b66c490fb39246db48a02291d74a48309192add749071e923e4648978d91ceb54827fc915f2447b86b92c6ed49203492be5849179f92b5c3490f0a924632489f7991d6a1482fe892ad2e490675923d9d4896e491ce0c482753915e7b47b7c292a49948fde09155e647af2d
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x9250cf48aa1692b7cb49111292483a48a18191d8a94831f092c84c49219392bfb74918fe92b72249106992479148a0d891d80048314792ae8d4907d4923efc48984391cf6b4828b2915fda47b92192c7a34920ea92bf0e49185592b679490fc09246e848a02f91d75748309e92ade449072b923e5348979a91cec2482809915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa098ca66542ffac92b7be491105
          else
            0x8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad992c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc92c90249224992c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a7
        else
          if p < 11 then
            0x91cd5748269e8c22fa427c4186789d3cd1e4915dc647b70d8bb369420cb086090c3c6253805eaf36b7f692a3e448fd2b923453488d9a91c4c2481e098670083cc94f91553147ae788baad442041b90e5a0473ee78b3b4341948a7a3c2c309573929b4f48f496922bbe48850591bc2d4815748667733cc0ba914c9c47a5e390dd0b473652906d7a46c6c19292ba48ec01922329487c708c78cc42d21391b398480cdf8c093b426282865ede3cb825914407479d4e90d476472dbd9064e546be2c
          else
            0x92c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe924626489f6d91d695482fdc92ad22490669923d914896d891ce0048274792a48d48fdd49234fc488e4391c56b481eb29155da47af2190e649473f90929bf848f53f922c674885ae91bcd648161d906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec48c9b2042f46791d5ec482f338c2b8f4284d68681323cda7992ac794905c0923ce848962f8c928b42ebd2
      else
        if p < 14 then
          if p < 13 then
            0x8c2e3342877a8683d63cdd1d92c83349217a92bf9e4918e592500d48a95492b70949105092477848a0bf8c9d1b42f66291d7e748312e8c2d8a4286d192ae744907bb923ee348982a8c948642edcd91cf524828998c24f5427e3c915fc147b908860b073c644e8060aa36b9f192c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a01691d73e48308592adcb490712923e3a48978191cea94827f092a53648fe7d9235a5488eec91c614481f5b91568347afca90e6f2474039
          else
            0x924633489f7a8c9bd642f51d91d6a2482fe98c2c4542858c8681e83cdb2f92ad2f490676923d9e4896e591ce0d482754915e7c47b7c392a49a48fde1923509488e5091c578481ebf9155e747af2e90e656473f9d929c0548f54c922c744885bb91bce348162a914d5247a699906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b91d8904831d7
        else
          if p < 15 then
            0x8ca5bd42ff0492b71649105d92478548a0cc91d7f448313b86833a3cdc8192ae814907c8923ef048983791cf5f4828a6915fce47b9158bb571420eb892c7974920de92bf02491849924f7148a8b88ca51442fe5b92b66d490fb49246dc48a02391d74b4830928682913cdbd892add849071f923e4748978e91ceb64827fd915f2547b86c92a54348fe8a9235b2488ef991c621481f6891569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f8ca46b42fdb292b5c4490f0b
          else
            if p < 16 then
              0x92ae8e4907d5923efd48984491cf6c4828b3915fdb47b92292c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a03091d75848309f92a55048fe979235bf488f0691c62e481f7591569d47afe492ca3b49238292c9924922d992c0fd491a4492516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a8ca66642ffad92b7bf49110692482e48a1758c9dd142f71891d89d4831e48c2e404287878683e33cdd2a92c84049218792bfab4918f292501a48a961
            else
              0x92c06e4919b59250dd48aa2492b7d949112092484848a18f91d8b74831fe92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e2923f0a48985191cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c8f649223d92c0614919a89250d048aa1792b7cc49111392483b48a18291d8aa4831f192c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d801483148
  else
    if p < 25 then
      if p < 21 then
        if p < 19 then
          if p < 18 then
            0x9155e847af2f8bab8b4204d290e657473f9e929c0648f54d922c754885bc91bce448162b914d5347a69a90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa3192b7e649112d92485548a19c8c9df842f73f91d8c448320b8c2e674287ae92ca5549239c92c9ac4922f392c117491a5e92518648aacd92c90349224a
          else
            0x8682923cdbd992add9490720923e4848978f91ceb74827fe8679fd3cd344915f2647b86d92a54448fe8b9235b3488efa91c622481f6991569147afd88bac3442057b90e70047404792c6ef49203692be5a4917a1924ec948a8108ca46c42fdb392b5c5490f0c924634489f7b8c9bd742f51e91d6a3482fea8c2c4642858d8681e93cdb3092ad30490677923d9f4896e68c934242ec8991ce0e4827558c23b1427cf88679543cd29b915e7d47b7c492a49b48fde292350a488e5191c579481ec0
        else
          if p < 20 then
            0x8ca66742ffae92b7c049110792482f48a1768c9dd242f71991d89e4831e58c2e414287888683e43cdd2b92c84149218892bfac4918f392501b48a9628ca5be42ff0592b71749105e92478648a0cd8c9d2942f67091d7f548313c8c2d984286df86833b3cdc8292ae824907c9923ef148983891cf604828a7867aa63cd3ed915fcf47b9168bb572420eb992c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a0248c9c8042f5c791d74c4830938c2cef428636
          else
            0x92502848a96f92b72449106b92479348a0da8c9d3642f67d91d8024831498c2da54286ec92ae8f4907d6923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692b67b490fc29246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b92a55148fe989235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b
      else
        if p < 23 then
          if p < 22 then
            0x92c90449224b92c06f4919b69250de48aa2592b7da49112192484948a19091d8b84831ff92c85b4921a292bfc649190d92503548a97c92b7314910789247a048a0e78c9d4342f68a91d80f4831568c2db24286f992ae9c4907e3923f0b48985291cf7a4828c1915fe947b93092ca4949239092c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a18391d8ab4831f292c84e49219592bfb9491900
          else
            0x91d75a4830a192ade749072e923e5648979d91cec548280c915f3447b87b92a55248fe9991569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d8c9df942f74091d8c548320c8c2e684287af92ca5649239d92c9ad4922f492c118491a5f92518748aace8ca72a430071
        else
          if p < 24 then
            0x92ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa198ca67542ffbc92b7ce49111592483d48a1848c9de042f72791d8ac4831f38c2e4f4287968683f23cdd3992c84f49219692bfba49190192b72549106c92479448a0db91d80348314a92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92bf1149185892b67c490fc39246eb48a032
          else
            0x8ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c91249225992c07d4919c49250ec48aa338ca68f42ffd692b7e849112f92485748a19e91d8c648320d86840c3cdd5392ca5749239e92c9ae4922f592c119491a6092518848aacf8ca72b43007292c90549224c92c0704919b79250df48aa268ca68242ffc992b7db49112292484a48a19191d8b94832008683ff3cdd4692c85c4921a392bfc749190e92b7324910799247a148a0e891d810483157
    else
      if p < 29 then
        if p < 27 then
          if p < 26 then
            0x92c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a19291d8ba48320192c85d4921a492bfc849190f92b73349107a9247a248a0e991d81148315892ae9e4907e5923f0d48985491cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae9
          else
            0x7398378427bd7e7d602f2c4a2981ed6d7e4992ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb92ca664923ad92c9bd49230492c128491a6f92519748aade92c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc492303
        else
          if p < 28 then
            0x8c2b818c927d8c22ec8608fe805ea142e32f42739e42040d3c59b036af5341947c7a3c1e8c81538c11c28ba231804d778b32a0308cd08c78be8c092d85ef3f8044e24183527a2af48aba7a3014aa40a4303cd9c23cd12d42e2868c19ae866f5185ffc036aeaa85902f363f198c80aa426a603c5072804cce3be0e17fdd3d42d15c3cb76e85ee96369d80857f05362def3b68bb7f6517849fe342593685e601803ba48576707fcc13410a833b602635b5c9300b6c2a610f8a41ab7eecf1794294
          else
            0x85f88a36a7743be240427c4086090b805eae8c89f58c1a643c59bd36af608b3b428590e57fe6887a3c2b42daa7426b1685f7e1804d84418bf436373a308cdd42d21242628185ef4c8044ef3bd902362ea57a2b014113ce3014b77411138a4af6794bdf42ff928683c88ca5a28c9d0d4286c33cdc668c9478427e2e860af936b9e342fe4042f5ab8c2cd342ed168c243e3c6397805ff342fd978c9bbb8681cd8c9326427cdc8609a736b89142e3d88c1b003c5a598056b58c81fc426bb285f87d
      else
        if p < 31 then
          if p < 30 then
            0x8c9d344286ea42ede68c250e3c64678060c342f5d28c2cfa8c93f6427dac860a774287868c9d278c2d9642edd9427e48420eb73c645a36b9fd42f5c54286348c93e98c24588bb4c780600d42f51c42858b8c93408c23af8609c1805f648bab8941953f7a3ce141fc3b8b33638683d542fef63cdc7342edcc8c24f4867a97860b0636b9f08ca5068682838c93dc427d923c63a48060008ca45d8681da42ec7a3cd28c8609b436b89e8c8a9e4274543c5a668056c285918e36407842db508c1278
          else
            0x8c1bb78601c936b0b385923836412242f5108c2c383cdb2242ec7b8c23a33cd28d8c8a9f8670b13c5a678056c33bead67fe73242db518c12793cc1638519698c1a653c59be36af613bea2d363fd042daa8426b1741fb8685f7e2804d85418bf58588517fddf48ac31d7f6e6379c4067419a98b99aa3c4894369e378b2a193bd903362ea685102b7f65ce3014b82a6a5b8a4af73af9e1354f848ca73542ffd342f73e8c2e6686840943006f8ca67f8c9dea4287a04300628ca67242f7243cdd36
        else
          if p < 32 then
            0x8060d18ca67342f7258c2e4d3cdd3742ff118c9d358683478c94a0427e56860b2136ba0b8ca52142f5d38c2cfb3cdbe542e4a98c1bd13c5b2a8c2d978c94938c2502860b148060b742f5c642863542ed31427da08bb4c83c63b236b95542e49c42750b42057a36b0c04195e97a3d8b8c93418c23b0420d668609c2805f6542e3f34274623c5a7436b0178b3bf93096298c82178c128641fc3c85f898804e3b411d1a3cdc743cd3df8ca5078c9c724286288682848c93dd427d938679ef42e48f
          else
            if p < 33 then
              0x42ede83cd3fa860b2236ba0c42fe6942f5d48c2cfc3cdbe68c93f8427dae867a0a8c8b634275193c5b2b805787859253427e4a860b158060b88c93eb8c245a8bb4c93c63b336b9568c8b568c1bc53c5b1e36b0c18b3ca37fe7e97a3d8c420d678609c3805f668c8aad8c1b1c3c5a7536b01885919d7fe74030962a42db5f426bce41fc3d85f899804e3c8b33653be24f3637f28ac3d479c4bd8ca68d3cdd5143007042ffc78c9deb4287a18683fd42ff1e42f6898c2db142edf48c251c3c6475
            else
              0x8ca7478ca73a42ffd842f7438c2e6b8ca73942ffd78c9dfb86840d4300738ca68342f7358c2e5d3cdd4742f68c8c2db48c94b0427e66860b318c2e6942f7344287a342f68b4286fa8c94af8c251e8bb58d8060d342f67e4286ed8c94a28c2511860b238060c68c9c8e8c2cfd42ed40427daf8bb4d73c63c136b9648bac424195f83cdd528ca6818c9dec4287a28683fe8ca5d88683558c94ae427e643c64768060d242f7268c2e4e3cdd388ca5cb868348

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62671 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62671 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary1355

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary1355 (table)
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

theorem cramer_checked : cramer.length = 204 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section WallGroup1355
-- Generated by generate.py from 1355 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1355

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1355
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1355 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 4214 through 4235.
def bundle0 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60525,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60525,false)]⟩,
   ⟨2,[(835,false),(60525,false)]⟩,
   ⟨3,[(836,false),(60525,false)]⟩,
   ⟨4,[(837,false),(60525,false)]⟩,
   ⟨5,[(838,false),(60525,false)]⟩,
   ⟨6,[(839,false),(60525,false)]⟩,
   ⟨7,[(840,false),(60525,false)]⟩,
   ⟨19,[(852,false),(60525,false)]⟩,
   ⟨32,[(865,false),(60525,false)]⟩,
   ⟨33,[(866,false),(60525,false)]⟩,
   ⟨34,[(867,false),(60525,false)]⟩,
   ⟨35,[(868,false),(60525,false)]⟩,
   ⟨36,[(869,false),(60525,false)]⟩,
   ⟨37,[(870,false),(60525,false)]⟩,
   ⟨38,[(871,false),(60525,false)]⟩,
   ⟨39,[(872,false),(60525,false)]⟩,
   ⟨48,[(881,false),(60525,false)]⟩,
   ⟨50,[(883,false),(60525,false)]⟩,
   ⟨51,[(884,false),(60525,false)]⟩,
   ⟨52,[(885,false),(60525,false)]⟩,
   ⟨53,[(886,false),(60525,false)]⟩,
   ⟨54,[(887,false),(60525,false)]⟩]

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 4236 through 4264.
def bundle1 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60592,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨1,[(834,false),(60592,false)]⟩,
   ⟨2,[(835,false),(60592,false)]⟩,
   ⟨3,[(836,false),(60592,false)]⟩,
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
   ⟨57,[(890,false),(60592,false)]⟩,
   ⟨58,[(891,false),(60592,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 4265 through 4265.
def bundle2 : Bundle :=
  ⟨(![0,1,3,5,10],false,2), ⟨60611,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨58,[(891,false),(60611,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 4266 through 4266.
def bundle3 : Bundle :=
  ⟨(![0,1,4,8,11],true,3), ⟨60680,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨52,[(885,false),(60680,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 4267 through 4293.
def bundle4 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60751,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨1,[(834,false),(60751,false)]⟩,
   ⟨4,[(837,false),(60751,false)]⟩,
   ⟨5,[(838,false),(60751,false)]⟩,
   ⟨8,[(841,false),(60751,false)]⟩,
   ⟨9,[(842,false),(60751,false)]⟩,
   ⟨12,[(845,false),(60751,false)]⟩,
   ⟨16,[(849,false),(60751,false)]⟩,
   ⟨17,[(850,false),(60751,false)]⟩,
   ⟨20,[(853,false),(60751,false)]⟩,
   ⟨24,[(857,false),(60751,false)]⟩,
   ⟨25,[(858,false),(60751,false)]⟩,
   ⟨28,[(861,false),(60751,false)]⟩,
   ⟨32,[(865,false),(60751,false)]⟩,
   ⟨33,[(866,false),(60751,false)]⟩,
   ⟨36,[(869,false),(60751,false)]⟩,
   ⟨37,[(870,false),(60751,false)]⟩,
   ⟨40,[(873,false),(60751,false)]⟩,
   ⟨41,[(874,false),(60751,false)]⟩,
   ⟨44,[(877,false),(60751,false)]⟩,
   ⟨45,[(878,false),(60751,false)]⟩,
   ⟨48,[(881,false),(60751,false)]⟩,
   ⟨49,[(882,false),(60751,false)]⟩,
   ⟨52,[(885,false),(60751,false)]⟩,
   ⟨53,[(886,false),(60751,false)]⟩,
   ⟨56,[(889,false),(60751,false)]⟩,
   ⟨57,[(890,false),(60751,false)]⟩,
   ⟨60,[(893,false),(60751,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 4294 through 4294.
def bundle5 : Bundle :=
  ⟨(![0,2,4,5,9],false,1), ⟨60827,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨44,[(877,false),(60827,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 4295 through 4300.
def bundle6 : Bundle :=
  ⟨(![0,2,5,9,10],false,1), ⟨60885,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨32,[(865,false),(60885,false)]⟩,
   ⟨33,[(866,false),(60885,false)]⟩,
   ⟨48,[(881,false),(60885,false)]⟩,
   ⟨49,[(882,false),(60885,false)]⟩,
   ⟨56,[(889,false),(60885,false)]⟩,
   ⟨57,[(890,false),(60885,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 4301 through 4303.
def bundle7 : Bundle :=
  ⟨(![0,3,4,5,7],false,2), ⟨60941,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨42,[(875,false),(60941,false)]⟩,
   ⟨43,[(876,false),(60941,false)]⟩,
   ⟨58,[(891,false),(60941,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 4304 through 4310.
def bundle8 : Bundle :=
  ⟨(![0,3,4,5,11],false,1), ⟨60945,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62266,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨36,[(869,false),(60945,false),(62266,false)]⟩,
   ⟨37,[(870,false),(60945,false),(62266,false)]⟩,
   ⟨44,[(877,false),(60945,false),(62266,false)]⟩,
   ⟨45,[(878,false),(60945,false),(62266,false)]⟩,
   ⟨52,[(885,false),(60945,false),(62266,false)]⟩,
   ⟨53,[(886,false),(60945,false),(62266,false)]⟩,
   ⟨60,[(893,false),(60945,false),(62266,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 4311 through 4317.
def bundle9 : Bundle :=
  ⟨(![0,3,4,5,11],true,2), ⟨60946,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨62266,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨34,[(867,false),(60946,false),(62325,false)]⟩,
   ⟨35,[(868,false),(60946,false),(62325,false)]⟩,
   ⟨42,[(875,false),(60946,false),(62325,false)]⟩,
   ⟨43,[(876,false),(60946,false),(62325,false)]⟩,
   ⟨50,[(883,false),(60946,false),(62325,false)]⟩,
   ⟨51,[(884,false),(60946,false),(62325,false)]⟩,
   ⟨58,[(891,false),(60946,false),(62325,false)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 4318 through 4321.
def bundle10 : Bundle :=
  ⟨(![0,3,4,7,8],false,5), ⟨60953,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩],
   ![⟨0,id⟩,⟨62269,![0,2,3,4,5,1]⟩,⟨62329,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨6,[(839,false),(60953,false)]⟩,
   ⟨7,[(840,false),(60953,false)]⟩,
   ⟨22,[(855,false),(60953,false)]⟩,
   ⟨23,[(856,false),(60953,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 4322 through 4323.
def bundle11 : Bundle :=
  ⟨(![0,3,5,10,11],true,1), ⟨60988,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62280,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62342,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨37,[(870,false),(60988,false),(62280,false)]⟩,
   ⟨52,[(885,false),(60988,false),(62280,false)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 4324 through 4324.
def bundle12 : Bundle :=
  ⟨(![0,3,6,10,11],false,1), ⟨61005,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62287,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62350,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨52,[(885,false),(61005,false),(62287,false)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 4325 through 4325.
def bundle13 : Bundle :=
  ⟨(![0,4,5,9,11],false,1), ⟨61047,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62294,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62357,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨44,[(877,false),(61047,false),(62294,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 4326 through 4326.
def bundle14 : Bundle :=
  ⟨(![0,4,7,8,11],false,3), ⟨61073,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨49,[(882,false),(61073,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 4327 through 4337.
def bundle15 : Bundle :=
  ⟨(![0,5,7,9,10],false,2), ⟨61095,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨8,[(841,false),(61095,false)]⟩,
   ⟨25,[(858,false),(61095,false)]⟩,
   ⟨27,[(860,false),(61095,false)]⟩,
   ⟨33,[(866,false),(61095,false)]⟩,
   ⟨40,[(873,false),(61095,false)]⟩,
   ⟨42,[(875,false),(61095,false)]⟩,
   ⟨48,[(881,false),(61095,false)]⟩,
   ⟨50,[(883,false),(61095,false)]⟩,
   ⟨51,[(884,false),(61095,false)]⟩,
   ⟨56,[(889,false),(61095,false)]⟩,
   ⟨58,[(891,false),(61095,false)]⟩]

theorem verified15 : checked key table bundle15 = true := by decide +kernel

theorem accepts15 : rows15.all (accepts bundle15) = true := by decide +kernel

theorem decoded15 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows15, Satisfied v w :=
  group diag fit bound active verified15 accepts15

-- Optional core positions 4338 through 4338.
def bundle16 : Bundle :=
  ⟨(![0,5,9,10,11],false,1), ⟨61107,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62313,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62376,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows16 : List Row :=
  [⟨52,[(885,false),(61107,false),(62313,false)]⟩]

theorem verified16 : checked key table bundle16 = true := by decide +kernel

theorem accepts16 : rows16.all (accepts bundle16) = true := by decide +kernel

theorem decoded16 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows16, Satisfied v w :=
  group diag fit bound active verified16 accepts16

-- Optional core positions 4339 through 4341.
def bundle17 : Bundle :=
  ⟨(![1,2,3,4,5],true,0), ⟨61140,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,4,5]⟩]⟩

def rows17 : List Row :=
  [⟨36,[(869,false),(61140,false),(62436,true)]⟩,
   ⟨52,[(885,false),(61140,false),(62436,true)]⟩,
   ⟨54,[(887,false),(61140,false),(62436,true)]⟩]

theorem verified17 : checked key table bundle17 = true := by decide +kernel

theorem accepts17 : rows17.all (accepts bundle17) = true := by decide +kernel

theorem decoded17 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows17, Satisfied v w :=
  group diag fit bound active verified17 accepts17

-- Optional core positions 4342 through 4346.
def bundle18 : Bundle :=
  ⟨(![1,2,3,5,11],false,0), ⟨61171,![0,1,2,3,4,5]⟩,
   ![⟨62231,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows18 : List Row :=
  [⟨48,[(881,false),(61171,false),(62231,false)]⟩,
   ⟨50,[(883,false),(61171,false),(62231,false)]⟩,
   ⟨52,[(885,false),(61171,false),(62231,false)]⟩,
   ⟨54,[(887,false),(61171,false),(62231,false)]⟩,
   ⟨58,[(891,false),(61171,false),(62231,false)]⟩]

theorem verified18 : checked key table bundle18 = true := by decide +kernel

theorem accepts18 : rows18.all (accepts bundle18) = true := by decide +kernel

theorem decoded18 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows18, Satisfied v w :=
  group diag fit bound active verified18 accepts18

-- Optional core positions 4347 through 4355.
def bundle19 : Bundle :=
  ⟨(![1,2,4,6,11],true,3), ⟨61248,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows19 : List Row :=
  [⟨16,[(849,false),(61248,false)]⟩,
   ⟨17,[(850,false),(61248,false)]⟩,
   ⟨18,[(851,false),(61248,false)]⟩,
   ⟨20,[(853,false),(61248,false)]⟩,
   ⟨21,[(854,false),(61248,false)]⟩,
   ⟨22,[(855,false),(61248,false)]⟩,
   ⟨23,[(856,false),(61248,false)]⟩,
   ⟨49,[(882,false),(61248,false)]⟩,
   ⟨55,[(888,false),(61248,false)]⟩]

theorem verified19 : checked key table bundle19 = true := by decide +kernel

theorem accepts19 : rows19.all (accepts bundle19) = true := by decide +kernel

theorem decoded19 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows19, Satisfied v w :=
  group diag fit bound active verified19 accepts19

-- Optional core positions 4356 through 4358.
def bundle20 : Bundle :=
  ⟨(![1,2,5,10,11],false,0), ⟨61295,![0,1,2,3,4,5]⟩,
   ![⟨62256,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,3,4,5,2]⟩,⟨62467,![0,1,3,4,5,2]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows20 : List Row :=
  [⟨24,[(857,false),(61295,false),(62256,false)]⟩,
   ⟨56,[(889,false),(61295,false),(62256,false)]⟩,
   ⟨58,[(891,false),(61295,false),(62256,false)]⟩]

theorem verified20 : checked key table bundle20 = true := by decide +kernel

theorem accepts20 : rows20.all (accepts bundle20) = true := by decide +kernel

theorem decoded20 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows20, Satisfied v w :=
  group diag fit bound active verified20 accepts20

-- Optional core positions 4359 through 4359.
def bundle21 : Bundle :=
  ⟨(![1,3,4,5,6],true,2), ⟨61360,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows21 : List Row :=
  [⟨34,[(867,false),(61360,false)]⟩]

theorem verified21 : checked key table bundle21 = true := by decide +kernel

theorem accepts21 : rows21.all (accepts bundle21) = true := by decide +kernel

theorem decoded21 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows21, Satisfied v w :=
  group diag fit bound active verified21 accepts21

-- Optional core positions 4360 through 4364.
def bundle22 : Bundle :=
  ⟨(![1,3,5,6,10],true,2), ⟨61414,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows22 : List Row :=
  [⟨25,[(858,false),(61414,false)]⟩,
   ⟨32,[(865,false),(61414,false)]⟩,
   ⟨33,[(866,false),(61414,false)]⟩,
   ⟨34,[(867,false),(61414,false)]⟩,
   ⟨49,[(882,false),(61414,false)]⟩]

theorem verified22 : checked key table bundle22 = true := by decide +kernel

theorem accepts22 : rows22.all (accepts bundle22) = true := by decide +kernel

theorem decoded22 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows22, Satisfied v w :=
  group diag fit bound active verified22 accepts22

-- Optional core positions 4365 through 4365.
def bundle23 : Bundle :=
  ⟨(![1,4,5,10,11],true,3), ⟨61516,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62295,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62467,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows23 : List Row :=
  [⟨53,[(886,false),(61516,false),(62500,false)]⟩]

theorem verified23 : checked key table bundle23 = true := by decide +kernel

theorem accepts23 : rows23.all (accepts bundle23) = true := by decide +kernel

theorem decoded23 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows23, Satisfied v w :=
  group diag fit bound active verified23 accepts23

-- Optional core positions 4366 through 4374.
def bundle24 : Bundle :=
  ⟨(![1,4,6,8,11],true,3), ⟨61530,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows24 : List Row :=
  [⟨33,[(866,false),(61530,false)]⟩,
   ⟨34,[(867,false),(61530,false)]⟩,
   ⟨35,[(868,false),(61530,false)]⟩,
   ⟨38,[(871,false),(61530,false)]⟩,
   ⟨39,[(872,false),(61530,false)]⟩,
   ⟨48,[(881,false),(61530,false)]⟩,
   ⟨49,[(882,false),(61530,false)]⟩,
   ⟨50,[(883,false),(61530,false)]⟩,
   ⟨51,[(884,false),(61530,false)]⟩]

theorem verified24 : checked key table bundle24 = true := by decide +kernel

theorem accepts24 : rows24.all (accepts bundle24) = true := by decide +kernel

theorem decoded24 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows24, Satisfied v w :=
  group diag fit bound active verified24 accepts24

-- Optional core positions 4375 through 4375.
def bundle25 : Bundle :=
  ⟨(![1,5,7,8,10],false,3), ⟨61581,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨62308,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows25 : List Row :=
  [⟨53,[(886,false),(61581,false),(62519,false)]⟩]

theorem verified25 : checked key table bundle25 = true := by decide +kernel

theorem accepts25 : rows25.all (accepts bundle25) = true := by decide +kernel

theorem decoded25 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows25, Satisfied v w :=
  group diag fit bound active verified25 accepts25

-- Optional core positions 4376 through 4377.
def bundle26 : Bundle :=
  ⟨(![2,5,6,9,10],false,1), ⟨61891,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows26 : List Row :=
  [⟨17,[(850,false),(61891,false)]⟩,
   ⟨52,[(885,false),(61891,false)]⟩]

theorem verified26 : checked key table bundle26 = true := by decide +kernel

theorem accepts26 : rows26.all (accepts bundle26) = true := by decide +kernel

theorem decoded26 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows26, Satisfied v w :=
  group diag fit bound active verified26 accepts26

-- Optional core positions 4378 through 4379.
def bundle27 : Bundle :=
  ⟨(![3,4,5,6,11],true,1), ⟨61962,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62495,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62563,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows27 : List Row :=
  [⟨37,[(870,false),(61962,false),(62495,false)]⟩,
   ⟨53,[(886,false),(61962,false),(62495,false)]⟩]

theorem verified27 : checked key table bundle27 = true := by decide +kernel

theorem accepts27 : rows27.all (accepts bundle27) = true := by decide +kernel

theorem decoded27 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows27, Satisfied v w :=
  group diag fit bound active verified27 accepts27

-- Optional core positions 4380 through 4380.
def bundle28 : Bundle :=
  ⟨(![3,5,6,10,11],true,1), ⟨62046,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62588,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows28 : List Row :=
  [⟨53,[(886,false),(62046,false),(62517,false)]⟩]

theorem verified28 : checked key table bundle28 = true := by decide +kernel

theorem accepts28 : rows28.all (accepts bundle28) = true := by decide +kernel

theorem decoded28 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows28, Satisfied v w :=
  group diag fit bound active verified28 accepts28

-- Optional core positions 4381 through 4382.
def bundle29 : Bundle :=
  ⟨(![4,5,6,7,8],false,3), ⟨62111,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows29 : List Row :=
  [⟨38,[(871,false),(62111,false)]⟩,
   ⟨39,[(872,false),(62111,false)]⟩]

theorem verified29 : checked key table bundle29 = true := by decide +kernel

theorem accepts29 : rows29.all (accepts bundle29) = true := by decide +kernel

theorem decoded29 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows29, Satisfied v w :=
  group diag fit bound active verified29 accepts29

-- Optional core positions 4383 through 4386.
def bundle30 : Bundle :=
  ⟨(![4,5,6,7,9],true,2), ⟨62114,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows30 : List Row :=
  [⟨25,[(858,false),(62114,false)]⟩,
   ⟨40,[(873,false),(62114,false)]⟩,
   ⟨41,[(874,false),(62114,false)]⟩,
   ⟨56,[(889,false),(62114,false)]⟩]

theorem verified30 : checked key table bundle30 = true := by decide +kernel

theorem accepts30 : rows30.all (accepts bundle30) = true := by decide +kernel

theorem decoded30 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows30, Satisfied v w :=
  group diag fit bound active verified30 accepts30

-- Optional core positions 4387 through 4387.
def bundle31 : Bundle :=
  ⟨(![4,5,6,9,11],false,1), ⟨62125,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨62531,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62600,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows31 : List Row :=
  [⟨45,[(878,false),(62125,false),(62531,false)]⟩]

theorem verified31 : checked key table bundle31 = true := by decide +kernel

theorem accepts31 : rows31.all (accepts bundle31) = true := by decide +kernel

theorem decoded31 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows31, Satisfied v w :=
  group diag fit bound active verified31 accepts31

-- Optional core positions 4388 through 4388.
def bundle32 : Bundle :=
  ⟨(![5,7,8,9,11],false,4), ⟨62203,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62659,![1,2,3,4,5,0]⟩,⟨0,id⟩],
   ![⟨62425,![1,2,3,4,5,0]⟩,⟨62556,![1,2,3,4,5,0]⟩,⟨62625,![1,2,3,4,5,0]⟩,⟨62650,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows32 : List Row :=
  [⟨15,[(848,false),(62203,false),(62659,false)]⟩]

theorem verified32 : checked key table bundle32 = true := by decide +kernel

theorem accepts32 : rows32.all (accepts bundle32) = true := by decide +kernel

theorem decoded32 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows32, Satisfied v w :=
  group diag fit bound active verified32 accepts32

theorem append_rows {v : Nat → Prop} {a b : List Row}
    (x : ∀ w ∈ a, Satisfied v w) (y : ∀ w ∈ b, Satisfied v w) :
    ∀ w ∈ a ++ b, Satisfied v w := by
  intro w h
  exact (List.mem_append.mp h).elim (x w) (y w)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``append_rows, ``decoded0, ``decoded1, ``decoded2, ``decoded3, ``decoded4, ``decoded5, ``decoded6, ``decoded7, ``decoded8, ``decoded9, ``decoded10, ``decoded11, ``decoded12, ``decoded13, ``decoded14, ``decoded15, ``decoded16, ``decoded17, ``decoded18, ``decoded19, ``decoded20, ``decoded21, ``decoded22, ``decoded23, ``decoded24, ``decoded25, ``decoded26, ``decoded27, ``decoded28, ``decoded29, ``decoded30, ``decoded31, ``decoded32] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallGroup1355

-- cert36 section WallGroups1355
-- Generated by generate.py from 1355 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup1355

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup1355
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary1355 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rows : List Row := ((((((((((((((((((((((((((((((((rows0 ++ rows1) ++ rows2) ++ rows3) ++ rows4) ++ rows5) ++ rows6) ++ rows7) ++ rows8) ++ rows9) ++ rows10) ++ rows11) ++ rows12) ++ rows13) ++ rows14) ++ rows15) ++ rows16) ++ rows17) ++ rows18) ++ rows19) ++ rows20) ++ rows21) ++ rows22) ++ rows23) ++ rows24) ++ rows25) ++ rows26) ++ rows27) ++ rows28) ++ rows29) ++ rows30) ++ rows31) ++ rows32)

theorem rows_sound {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied v w :=
  (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (append_rows (decoded0 diag fit bound active)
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
    (decoded28 diag fit bound active))
    (decoded29 diag fit bound active))
    (decoded30 diag fit bound active))
    (decoded31 diag fit bound active))
    (decoded32 diag fit bound active))

theorem rows_direct {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (r : State) (v : Nat → Prop) (active : Active v B r) :
    ∀ w ∈ rows, Satisfied (MinorLinks.extend table v B r) w := by
  refine rows_sound diag fit (MinorLinks.binds_extend table v B r) ?_
  intro s h
  rw [MinorLinks.extend,MinorDictionary1355.free] at h
  exact active s h

theorem rows_length : rows.length = 175 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup1355

-- cert36 section MinorProducts1355
-- Generated by generate.py from 1355 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,218 product atoms used by the optional
point-1355 core. A second packed table selects 1,236 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts1355
open Maths.Counterexample
open MinorDictionary1355 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 116553 then
    if x < 88839 then
      if x < 72420 then
        if x < 68669 then
          0xee1210c3bf30fee1110c3af33aed4f10b3ef375ecb010b3c0000ecaf10b39f374ecb010b380000ecaf10b350000f37410b27f33a000010b260000ed9c104d4f310ed9b104d10000ed211002bf312ed221002af316ed0d100270000ed0e100260000ed2110013f30fed2210012f30fed1f0ffe80000ed200ffe50000f35b0fd0cf31600000fd09000000000fccff33af3350fccef317ecbc0fa930000ecbb0fa920000ec6b0fa8ff33aec6c0fa8ef313ecc60fa8c0000ecc50fa89f30fecc60fa700000ecc50fa6df33af31b0f8a8
        else
          0xf314ee9f11ae1f322ee3a116000000ee39115fdf374ed1e115e40000ed1d115e10000f3a711533f33a000011532f313ee77114140000ee7811411f322ee28114100000ee271140df310ee77113ff0000ee78113fe0000ee3b11100f310ee3c110fd0000ee29110fcf314ee2a110f90000ee3b110f7f30fee3c110f6f316ee1110d270000ee1210d26f33aed5d10c56f375ecbc10c540000ecbb10c510000ee1210c4ff313ee1110c4e0000ee1210c4bf312ee1110c4a0000ee1210c40f310ee1210c3f0000ee1110c3ef310ee1110c3d
      else
        if x < 78044 then
          0xf3110000130d90000efd1130d8f315efd2130d50000f43c130d4f3100000130d10000efd1130d0f314efd2130cdf313efe712e480000efe812e45f3e3eccf12e440000ecd012e410000ecc512bf3f3e3ecc612bf2f317000012b1b0000f42112b1a0000f3f712b17f33a000012b160000efb812a77f313efb712a760000ecbb12a73f3e3ecbc12a72f30fef6f128580000ef70128550000eef411f93f30feef311f92f317eed411c230000eed311c22f3e4ec5711c1f0000ec5811c1e0000eeb411ae8f310eeb311ae50000eea011ae4
        else
          0xf313000015b06f322f14e15b040000edf715afff3e3edf815afe0000f111149ebf30ff112149ea0000f4651437cf317000014379f3750000143780000f3f414375f30ff09e13fc00000f09d13fbdf30ff09c13f880000f09b13f85f313f08a13cac0000f08913ca9f322f01a13ca80000f01913ca5f3e3ed3513ca40000ed3613ca10000f04b13623f313f04c13622f322efde136200000ed0d1361bf3e3ed0e1361a0000efff13208f311f000132050000efdd13204f315efde13201f30feff7131280000eff8131250000f43c130dc
    else
      if x < 98976 then
        if x < 97836 then
          0x1000017e290000f2ae17198f310f2ad17195f310000016a730000f4bb16a72f314f23616a6f0000f23516a6ef313f25e169a40000f25d169a1f3e3ee4d169a00000ee4e1699df310f25e169830000f25d16982f314f22e1697f0000f22d1697ef3170000163a30000f4a8163a20000f47e1639ff33a00001639e0000f4371639bf37500001639a0000f21116103f30ff212161020000f20915f9bf313f20a15f9a0000ee1715f97f3e3ee1815f960000f20915f84f310f20a15f810000f1d415c37f30ff1d315c360000f4a215b07
        else
          0x16500001829d02f0f3141829c01700000182990066f3171820b01e600001820a000cf3171816f018c00001816e00c3000017f7b0243f31117f7a00c2000017f6f0242f31017f6e01c1f31317f180041000017f1501f0f31217f140070000017f110212000017f100092f31017f0d01b5f31317f000035000017efd01e4f31217efc0064000017ef9018bf31317eb4000b000017eb101e1f30f17eb00061000017ead0185f31317eac0005000017ea90183000017e3c0003f31117e390182000017e300002f31017e2d0181f30f17e2c
      else
        if x < 103802 then
          0xd7f32219577025700001957600d1f322195730251000019572024bf3221957000cbf3221956f024b00001956e02a4f321194dc01240000194d90121f31c194ab02a10000194aa02160000193c00096f317193bd01e4f321193bc00640000193b9012f00001924b02aff3201924a013a00001924702baf31e19246012300001923b02a3f3201923a02a1f31b1922c012100001922901e20000190f00062f31e190ed000500001902b0185f3131902a0240f317182a800c00000182a502cef316182a4014e0000182a102e5f315182a0
        else
          0x240f3301a7a800c000001a7a502e5f32e1a7a4016500001a7a102f0f32c1a7a0017000001a79d006cf3301a72f01ec00001a72e00c000001a5a70240f32f1a5a6016500001a5a302e5f32d1a5a2017000001a59f02f0f32b1a59e021600001a56c0096f32f1a56900eff32a1a087026f00001a0860273f32719bcc00f3000019bc900f1000019bbb0271f32319bba0035000019b1b01b5f32919b1a0033f32719a8b01b3000019a8a0032f32519a7f01b2000019a7e00eff32219587026f00001958600ddf3221957b025d00001957a
  else
    if x < 142883 then
      if x < 123121 then
        if x < 119357 then
          0x1fcf33f1d23c007c00001d239019df3401d1dc001d00001d1d9023a00001ce2400baf33a1ce21022800001ce1800a8f33a1ce15022200001ce1400a200001ce130222f33a1ce1200a2f33a1ce11021600001ce0c0096f33a1ce09021000001ce080090f33a1ce05020a00001ce04008af33a1ce0101f800001cdf8007800001cdf701f8f33a1cdf60078f33a1cdf501ec00001cdf0006cf33a1cded01b000001cdc80030f33a1cdc5001800001cdb70198f33a1cdb6001200001cdb30192f33a1cdb2021300001c74c0093f3391c749
        else
          0x24b00001e03800cbf33a1e035024900001e03400c9f3171e03100a8f3481de97022800001de960240f3461dca800c000001dca502cef3451dca4014e00001dca102f0f3431dca0017000001dc9d0084f3461dc37020400001dc3600f500001d8cf0275f3421d8ce012400001d8cb02a4f3411d8ca025af33e1d84000da00001d83d0242f33e1d83000c200001d82d024100001d82c00c100001d82b0241f33c1d82a00c1f33c1d8290259f33b1d28c00d900001d2890243f3111d26c00c300001d26901cdf3401d240004d00001d23d
      else
        if x < 137177 then
          0x1cdf3602174c004d00002174902c0f353205e801400000205e502c50000205e40145f34f205e102baf353205e0013a0000205dd01390000205db02b9f34f205da02b900001fe4c0139f34d1fe49013900001fbcb02b9f34c1fbca011f00001e1a7029ff3481e1a6011ff3481e1a5014e00001e1a302cef3471e1a2016500001e19f02e5f3461e19e017000001e19b02f0f3441e19a026300001e12000e3f3481e11d02a900001e11c0129f3461e119024b00001e0f8024bf3481e0f600cbf3481e0f502a900001e0f40129f3171e0f1
        else
          0x2f0f36422e22022e000022e1400aef36822e110204000022dd80084f36822dd50240f36722c2800c0000022c2502f0f36322c240170000022c2101240000223cf02a4f362223ce0153f32a223cb02d30000223ca02b00000223880130f34222385012ff32a2238302a2f35f22380012200002237d02440000222b000c4f342222ad0243f32a222ac00c30000222a90275f3622206c00f5000022069010a000021fff028af35e21ffe0289f35a21ffc0109000021ff90271f35a21fec00f1000021fe90289f358217dc01090000217d9
    else
      if x < 161097 then
        if x < 155257 then
          0x275f371247de02d30000247dc0153f336247d9014e00002362702cef36923626014ef36923625016500002362302e5f36823622017000002361f02f0f3662361e02bc000023608013cf3692360502d30000236040153f3682360102a40000235e002a4f369235de0124f369235dd02d30000235dc0153f330235d902aa000023598012af3482359502a90000235940129f33023591029ff36923328011f00002332502e5f36723324016500002332102f0f36523320017000002331d00c0000022e270240f36822e260170000022e23
        else
          0x245f37f2750c00c500002750900120000273370192f3752733600cd000026a77024df37626a7600110000269bf0191f37b269be000d000026937018df3762693600a2f3752670302220000267020096f375266fb02160000266fa006cf375266cf01ec0000266ce0066f375266cb01e60000266ca0048f375266a701c80000266a60036f3752669b01b600002669a000cf3752666f018c00002666e016af3732661f02ea00002661e0152f3732660f02d200002660e00aef3682628b022e00002628a02d3f33925e7c0153000025e79
      else
        if x < 170408 then
          0x14e0000299a50165ed77299a302f5f38a299a0017500002999d02b0f39129970013000002996d012df38a2993702ad00002993600cdf38a298b7024d0000298b6022200002985c00a2f3822985901f0f39129858007000002985502adf389296b8012d0000296b502a2f31e296ac01220000296a900c00000277a70240f382277a6014e0000277a302cef381277a2016500002779f02e5f3802779e01f200002771c0072f3822771901980000276800018f3822767d0275f37f2755000f500002754d02a4f37e2754c0124000027549
        else
          0x152000030c7b02d2f33830c7a0212000030b3c0092f33830b3901c1f39f30ab00041000030aad0240f3a62d92800c000002d92502e5f3a42d924016500002d92100a2f3a62d8fb022200002d8fa00c000002d7270240f3a52d726016500002d72302e5f3a32d722010100002cff70281f3a22cff600fd00002cf6f027df39b2cf6e004100002bdaf01c1f39f2bdae003ff39d2bd1f01bf00002bd1e02adf38e2abd0012d00002abcd02a1f38e2abcc0121f38e2abcb012100002abc900c500002ab2b0245f37f2ab2a02cef391299a8

private def productPage1 (x : Nat) : Nat :=
  if x < 256161 then
    if x < 213129 then
      if x < 205279 then
        if x < 205182 then
          0xf2f3b13217900d5f3b232167026000003216400e0f3b13216100d5f375321470255000032146024800003214400c8f3b13214100c3f3753212f024300003212e00c2f33a32129023400003202000b4f3b23201d00ae00003201b022ef3b23201a0210000031ff80090f3b231ff5020a000031ff4008af3b231ff10060000031fc701e0f3b231fc60054000031fbf01d4f3b231fbe01b0000031f980030f3b231f9500a8f3b131f170228000031f160165edf8311a702f5f3ad311a401750000311a1022200003107000a2f3a63106d
        else
          0x2ba0000321dc013af3b1321d90123f3b2321cf02ba0000321cc013af33a321c902b5f375321c80135f375321c702b50000321c601350000321c502a80000321c40128f3b1321c1012ff375321bf02af0000321be0122f3b1321b90129f375321b702a90000321b60128f33a321b10123f375321af02a30000321ae02a20000321ac0122f33a321a900f9f3b23219702900000321940110f33a3219100f3f3b23218f028a00003218c010af33a321890105f37532187028500003218600f8f3b13218100fff3753217f027f00003217e
      else
        if x < 207115 then
          0x25a00003290a01d9f3b7328dc00590000328d90208f3b6328d800880000328d501a9f3b732870002900003286d015ff3b23221f02ea00003221c016af3b1322190159f3b23221702d90000322160170f33a322110153f3b23220f02d300003220e02ea00003220c016af33a32209015ff375321ff02df0000321fe0152f3b1321f902d9f375321f80159f375321f701590000321f502d80000321f40158f33a321f102d3f375321f00153f375321ef02d30000321ee01530000321ed02d20000321ec0152f33a321e9012ff3b2321df
        else
          0x257000033fd000d7f3b133fcd0255000033fcc0255f38233fca00d5f38233fc90251000033fc800d1f3b133fc5024f000033fc400cff38233fc10240f3bd33c2800c0000033c2502cef3bc33c24014e000033c210299f3bb3361c011900003361902c8f3ba3361801480000336150269f3bb335c000e90000335bd0119000032f9b0299f3b932f9a0148000032f9702c8f3b832f9600e9000032f3f0269f3b932f3e0251000032f2000d1f3b932f1d00e5000032ec70265f3b432ec600c2000032eab0242f33e32eaa00daf33d3290b
    else
      if x < 242997 then
        if x < 222412 then
          0x13a0000364c902aff390364c0012f0000364bd0205f3c336398008500003639500290000362ef01a9f3b7362ee011ff3c13472702cef3c034724014e00003472102f0f3bd34720017000003471d00e3f3b2345e702630000345e600e0f346345e302600000345e2023400003442000b4f3c13441d007e0000343eb01fef3c1343ea011f000034127029ff3bf34126011ff3bf34125014e00003412302cef3be34122016500003411f02e5f3bd3411e025700003409000d7f3bf3408d02b500003408c02b5f3823408a0135f38234089
        else
          0x27f00003b53400fff3a53b53100a8f3db3b317022800003b3160240f3da3b12800c000003b12500c000003af270240f3d93af260299f3d83a7a0011900003a79d0119000039f9f0299f3d739f9e02c5f3c636ee80145000036ee502baf35336edc013a000036ed902adf3c636ed8012df3c636ed7012d000036ed500e9000036e5f0269f3b936e5e0251000036e4000d1f3b936e3d02cef3c9367a8014e0000367a502f5f3c4367a401750000367a100cfed78366bf024fed77366be02c5f3c3364d801450000364d502baf351364cc
      else
        if x < 252894 then
          0x14e00003c02702cef3dc3c026014ef3dc3c025017000003c02302f0f3da3c02202c200003bfc80142f3c13bfc502c0f3683bfc202bc00003bfc0013cf3c13bfbd02ba00003bfbc013af3683bfb9007e00003b9eb01fef3dc3b9ea004e00003b9bb01cef3dc3b9ba014ef3db3b92702e5f3da3b924016500003b9210136f3bf3b8af02b600003b8ae0135f3a63b8ab02b500003b8aa0130f3bf3b8a702b000003b8a6012ff3a63b8a302af00003b8a2011ff3db3b625016500003b62302e5f3d93b622028100003b5380101f3cb3b535
        else
          0x1b0f3e43e848003000003e84501a4f3e43e840002400003e83d019ef3e43e83c001e00003e8390198f3e43e838001800003e835018cf3e43e830000c00003e82d002900003e7e301a9f3e33e7e2001d00003e7db019df3e33e7da001100003e7d30191f3e33e7d2000500003e7cb0185f3e33e7ca016a00003e51b02eaf3733e51a015200003e50b02d2f3733e50a0299f3d73e4c0011900003e4bd017500003e2a702f5f3df3e2a602f5f3de3e028017500003e02502eaf3723dd9c016a00003dd99005900003dbdf01d9f3d53dbde
  else
    if x < 313531 then
      if x < 276878 then
        if x < 264433 then
          0x840000406af0204f3fa406ae01290000406ab02a9f3f7406aa000cf3f23faef018c00003faee00c300003f9330243f3ee3f93200d500003ea970255f3e63ea9600e000003ea930260f3e53ea9200cf00003ea8f024ff3e63ea8e00da00003ea8b025af3e53ea8a00e500003ea870265f30f3ea8600c900003ea830249f3e63ea82018bf3e83e9b4000b00003e9b1018800003e9380008f3e53e9350204f3e43e8b8008400003e8b5026300003e8b400e3f3e33e8b101f8f3e43e8a8007800003e8a5025700003e8a400d7f3e33e8a1
        else
          0x2a1f31c419ac01210000419a902aff3fe41750012f00004174d02baf3fc4174c013a00004174902c5f31b417480145f31b41747014500004174502a3f3fe41740012300004173d02b9f31b4173c013900004173902a2f3fc41734012200004173102adf31b41730012d00004172d0068f3fc415f701e80000415f6018bf3e841534000b0000415310269f3fa40a1800e9000040a1502aff3f840a14012f000040a1102baf3f540a10013a000040a0d02c5000040a0c0145f31740a0900cbf3e4408f7024b0000408f600c1f3f2408f1
      else
        if x < 293157 then
          0x2e5f41947924016500004792102f0f41647920017000004791d01ec0000467b0006cf415467ad0245000044a6c00c5f40944a690185000044a2c0005f40944a2900ff0000445df027ff406445de010a0000445db028af404445da01150000445d70295f323445d600f30000445cf0273f406445ce01090000445cb0289f323445ca00f80000445c70278f404445c600f20000445c30272f404445c200fd0000445bf027df323445be01b90000444940039f4064449101d4f40243c800054000043c7d006c00004398f01ecf3fa4398e
        else
          0x259f33c4c8ba00c800004c8b70248f4264c8b601ec00004c7dc006cf41f4c7d9018bf42a4c7d8000b00004c7d50260f4254c31800e000004c315025af4254c31400da00004c3110265f33b4c31000e500004c30d0259f33b4c30c00d900004c309002300004c26301a3f4284c2620249f4224bed800c900004bed50259f41f4bed400d900004bed1022800004b89800a8f41f4b895016500004952702e5f41e49526017000004952302f0f41d49522012af3fa47f7702aa000047f760121f41547f710240f41c4792800c0000047925
    else
      if x < 333521 then
        if x < 326946 then
          0xcbf4224fcff024b00004fcfe00c900004fcfb0249f3f84fcfa00c100004fcf70241f4334fcf6008400004fab70204f43c4fab601fa00004f964007af4374f961022800004e99800a8f4354e995012fefd24e3ab02baf42f4e3a8013a00004e3a502c500004e3a40145f3424e3a100efefd24db45014000004db4302c0f42d4db4200e3efd24db3500e000004dac70260f42d4dac600da00004dac3025af42d4dac2002400004d95701a4f4224d95600da00004c8c3025af4264c8c200e500004c8bf0265f33c4c8be00d900004c8bb
        else
          0x2c5f34c516d001450000516cd012300005069702a3f43c50696013900005069302b9f34850692025d0000505ac00ddf424505a902430000505a800c3f43c505a50259f348505a2026ff43c4fe2800ef00004fe2502c0f4384fe24014000004fe2102c500004fe200145f4334fe1d0269f43c4fe1c00e9f43c4fe1b00e900004fe1902baf4384fe18013a00004fe1502c500004fe140145f3464fe1100e3f4224fd2f026300004fd2e00d900004fd2b0259f4334fd2a00ddf4224fd27025d00004fd2600d900004fd230259f3464fd22
      else
        if x < 353756 then
          0x12af44f565d90159f409565d7010a0000559e3028af449559e201150000559df0295f358559de02c0f02153d680140f02253d650123ef2253d4b02a3ef2153d4a02baf440520e4013a0000520e102c5f34f520e001450000520dd0139f34f520db02b90000520da0128f440520d702a80000520d60121f34f520cb02a10000520ca026ff42a5206800ef0000520650260f4405206400e000005206100cbf42a52033024b00005203202b9f34d5194c01390000519490259f34d518cc00d90000518c902baf43e516d4013a0000516d1
        else
          0x2d100005c90c0151f3715c909027b00005c89400fbf44f5c89102e900005c69c0169f3705c69900e3f44e5c5e3026300005c5e202f0f4605c1a8017000005c1a5014e00005aa4702cef43c5aa46014000005aa4302c0f45d5aa420145f4595aa3f02c500005aa3e014800005aa3b02c8f43c5aa3a013a00005aa3702baf45d5aa360145f3685aa3302c500005aa3200c000005a3a70240f45f5a3a6017000005a3a302f0f45b5a3a20088f4375965d0085f3645965b020500005965a01100000579870290f4515798602aa0000565dc

private def productPage2 (x : Nat) : Nat :=
  if x < 471405 then
    if x < 403337 then
      0x18f478612ff01980000612fe0255f4755fdc800d500005fdc500d700005f21f0257f4725f21e00cb00005f213024bf4725f21200c500005f20f0245f4725f20e0121f3785f20b02a100005f20a024df3785f1b000cd00005f1ad0241f3785f1ac00c100005f1a9006cf4635f0db01ec00005f0da000b00005f0d7018bf4725f0d600cf00005e793024ff46c5e79200e500005e78f0265f3765e78e01aff46e5e6f8002f00005e6f501f500005e6f40075f46c5e6f10197f46e5e6c8001700005e6c5017000005c92702f0f4615c926
    else
      if x < 416306 then
        0x12f0000645d302aff483645d201450000645cf02c5f389645ce02a8f3fc645b401280000645b101f50000644980075f4836449501e8f3fc644740068f3fc6447301e8000064472006800006447100170000643c70197f46e643c600ef0000628a7026ff481628a601350000628a302b5f47f628a20145f4786289f02c500006289e00e900006289b0269f4816289a00e9f48162899012f00006289702aff47f628960145f3826289302c5000062892025700006279000d7f4666278d024df4786278c00cdf4786278b00cd000062789
      else
        0x1a4f4a673110002400007310d0151f3af71f8b02d1000071f8a00fbf49671f13027b000071f12021cf49f71e74009c000071e710165000070da702e5f4a470da602c8f4816f43c014800006f43902aff4a26f438012f00006f43502c500006f4340145f3a66f4310240f4a36eda800c000006eda502e5f4a06eda4016500006eda10285f4986bd08010500006bd05027ff49169be400ff000069be10295f39769be00115000069bdd012ff14e66ee302aff14d66ee20078000066d9f01f8f48166d9e00cb000065a33024bf47265a32
  else
    if x < 504808 then
      if x < 483776 then
        0xd50000761bd024ff475761bc00cf0000761b9000300007572f0183f4727572e0002f42a7572b018200007572a026ff4b3754c800ef0000754c500240000752db01a4f4a6752da00ef000074e47026ff4b174e4600cdf3b474db7024d000074db60248000074db400c8f42674db10078f4a574cf701f8000074cf60017000074cf30197f4b174cf201aff4af74778002f00007477500c30000739cf0243f4a9739ce00d90000739cb0259f3b1739ca024f0000732c000cff463732bd00c2f4a5732bb0204f4a673170008400007316d
      else
        0x145f3c67b3e702c500007b3e6014500007b3e5012df3c67b3d702ad00007b3d6012800007b3d302a8f4407b3d2026ff4b17b36800ef00007b36500d7f4b17b347025700007b346014e00007aca702cef4bc7aca600e9f4bb7901f02c500007901c0145f3bd7901900d7f4a978f1f0257000078f1e00d5000078f1b0255f47f78f1a00cd000078f17024df4b578f16000300007852f0183f47c7852e0002f4357852b018200007852a0024000077f8f01a4f4b977f8e00e9f236762410260f42d761c800e00000761c50255f475761c0
    else
      if x < 544161 then
        0x293000084d3c0113f4ca84d39015df3e084b1702dd000084b160107f4c984aa70287000084aa60101f4c984aa30281000084aa200fdf3e084a9f027d000084a9e0119f4c3835bd0115f3d9835bb02950000835ba0240f4cf8332800c0000083325028a000081084010af45181081027d00007fcf800fdf3d17fcf5005af4c37dc0301da00007dc0202c500007bbe80145f3c87bbe502b900007bbe40139f3c87bbe100ef00007bb67026ff4b37bb66026300007bb5c00e3f4b37bb59008400007babb0204f4b97baba02c5f3c67b3e8
      else
        0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff02e9000084da40169f3e184da1

private def productPage (x : Nat) : Nat :=
  if x < 200813 then
    productPage0 x
  else
    if x < 379174 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x1a2f999758d164ccb9868ac665c43444327751a20993b98d0e0c9410686a649f83432324f41a16192770d0a4c93a86846649c43420324de1a0b992608d050c92f4682264976340e324b71a04192590d014c92b867fe6437833fc321b419fc990d60cfccc86a067e06434033e73217619f2190b90cf78c39f467b661ce633d53008219e91803f0cf3cc01d46798600e633c63003a19e19801b0cef4bfee067745ff6033b42f72519d897b8d8ceacbd9b467505ecd6339c2efb919cc977db8ce58bbeb867265df54338a2efa419c3977ce0ce04bbd4066fc5de9033782e9fa
        else
          0x1a971c9458d4ace4a246a50724fe35223927d1a8f9c9398d470e49c46a32724ce351038ad81a869c5680d428e2b306a0e715883501383da1a7f1c1eb0d3d4e054469e47029e34ef381461a761c0a10d398dfd9869c66fec434e037f5a1a6e9bfab0d350de42069a26f20034c835eba1a629af5b0d2fcd51a869786a8ce34b93545d1a5b1aa2d8d2b4d42e469546a15e34a7350ad1a521a8518d278d08006936683f03495341ac1a491a0d20d230cfe68691267f2c348333c3c1a4019e1a0d1f4cf0c068f467850347433bfd1a3899dfd8d1a0ccc0468ca665ee3462332f5
      else
        if x < 3 then
          0x1afa215738d7c50ab786bdc855b435eb42ad21af4215670d78908c286bbe8460c35d941ed21aeb20f670d74d07b186ba083d8435ca41e8d1ae3a0f418d6f9052986b768294435b5411161ad9208890d6bd044386b58821fc35a9410fa1ad19eee10d680f76f86b2e794ea35943ca6b1ac89e5340d638f29806b1077e8235853bf381abf9df4c0d5f0efa406aec76c0835733b5fc1ab81dafc0d5b4ed7c06ad476bd835673b5e41aaf1d1350d56ce89986ab0744c435553a2521aa91d1270d524e58646a8c72c1e35433960d1aa01cb018d4e8e4de06a6e726e0353139295
        else
          0x1b60243eb8daf521f546d7490f9636b4486221b58a430f0daad211346d5090894369947e711b4b23f378da411f9346d1a8fc96368747d491b4223e9f8da051f4f46cfc8fa66367b47d301b3c23e940d9c91f4046cde8f9ee366c47cf51b34a3e758d98d1f0746cc08f826365d47c111b2d23e038d9511f0146ca28f7f6364b47ab41b2423d560d9091ea406c7e8f510363947a851b1b23d3d8d8c1153246c5a8a97e362743f591b1221fab8d8850fd346c3c87e96361843cec1b0aa1e720d8490f3806c1e879b0360943c891b0321e438d80d0f1f46c00878f635f742ae9
    else
      if x < 6 then
        if x < 5 then
          0x1bdfa70ca8def1386486f6c9a6ca37b34d35b1bd6a69988dea934cbc6f489a2a237a14d14f1bcda67d10de6133e786f2499efc378f4cf7a1bc4a604a8de19302486f00980e4377d4c06e1bbba60330ddd1301886edc980b4376b4c0561bb1260290dd7d301386eb89809437234be951b9025f458dc692f8086e2e97bfc37114bb401b8725d9c0dc2d2ecd46e109765637024b6e11b7fa5b6f8dbf12db546df296da636f34b6b11b7825b578dba92da146dce96cf636e14b2d01b6f259640db612c2046daa960fe36cf487f91b66243f78db2521fb46d8c90fc636c3487e1
        else
          0x1c6fabb5a8e3715daac71acaeb2a38d35758b1c66ab5360e3295a9907188ad49038c156a3f1c5c2b51e0e2d55a8e47164ad46e38af56a341c54ab5120e2995a8707140ad430389d56a101c4bab5060e2515a8107116ad3d03888569e51c42ab4f18e2095a78070f8ad3a03879569c81c39ab4ac0e1c15a54070d4ad24a3867569231c30ab48c8e1795a45c7014aabc83807555dc1c00a7b7c8dff93dbbc6ff69edda37f84f6e31bfaa7b708dfc93db5c6fd89eb1a37e94f58a1bf02787a8df753c3cc6fb49e1d237d74f0e71bea2786e8df453c36c6f969e08837c84f03c
      else
        if x < 7 then
          0x1cd5ad2788e6a1693a4734ab49ce39a25a4dd1ccfad26d8e671693447332b499e39935a3601cc82d1ac0e63568d507314b469839815a2e81cbf2d1720e5ed68b8072f0b45b839755a2d41cb7ad0540e5b16828072d2b413839665a0941cb02cde28e57566f08729cb2bf2394b595ef1ca42caf68e5156578c7284b2bc2393f595d71c9caca530e4d9652887254b14da392758a6b1c922c5308e4856297c7236b11823918588b71c892c4488e43d6221c720cb11083903588811c802c43f8e3f5621f071eeaef4a38f45779b1c772bba28e3ad5dcec71caaed8238e2576b7
        else
          0x1d3eb451e0e9e9a28d074e8d13103a716897f1d343423c8e995a11bc74c4d08da3a5f684631d2b335b68e94d9adac74a0cd6c43a4d66b5e1d23b354c0e9119aa407482cd5163a3e66a811d1db353b8e8d59a0407464cd0103a2f668051d16333fd8e899985147446cc2763a1d65ffd1d0d32ffd8e85197fd47422cbfd63a0b65fc51d0432fdd8e7fd91e5473f8c8f1639f6645e51cf9b22ed8e7b5846e473d4c235e39e7611ac1cf2308d20e76d8468473b0c232e39d2611911ce7b08c78e73184638738cbf5c839c35fadc1cdeaf9b08e6e97cd7c7362b49ea39ae5a4f3
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1db2399fa8ed85ccfc876b6e67a23b58733ce1da9399a70ed3dccd347698e66943b2b7325e1d943992d0ec89cc8b8763ee64543b19727a21d8b393cf0ec41c6dd4761ae36d63b076d79c1d8236bca0ec05b5e3075f0d44ea3af56a2731d79351388ebbda89a475d8d44ce3ae96a25d1d733512d8eb81a886075bad44203ada6a20c1d6bb51020eb39a86807596d43383ac86a1981d62b50ca0eb09a86307578d41903ab96a0c01d5b3505e0eacda82d0755ad32f23aaa6996f1d53b4cb68ea91a658c7542d32c23a9e699571d463453a8ea25a29cc750cd14d23a8368a67
        else
          0x1e1b3e6708f0cdf335c785af98a23c2a7cc471e123e5d30f085f2e887836f944c3c187ca221e093e48a0f03df24307818f92123c097c8ff1e01be2148f001f107c77f4f880a3bf77c3fb1df8bb37a8efb9d9bcc77d6ecdd23be8766e71df2bb36e8ef89d9b6c77b8ecaa83bd97654c1de9bb1c00ef41d8ddc7788ebfe23bc175fe71ddf3aff28eeedd7f6c776aebe4a3bb275f1b1dd63acd28eea5d668c7746e7eca3ba073f631dcd39e9e8ee5dcf4ec7722e774a3b8e73ba31dc439a848ee15cd41876fee69e43b7c734ee1dbb39a368edcdcd1a876dae68c23b6a7345e
      else
        if x < 11 then
          0x1e964afea0f49a57d547a472bea63d1d95f3d1e8d4af9d8f45257b207a232bd803ced95d451e754aea10f3924d3dc79c3269da3cde934e31e6c498a80f3564c520799f24ae23ccc9256f1e63490da0f30e486b0797b240223cba920071e58c45bc8f2ba22dbc7957116da3ca888b631e51445790f27e22bb8792d10aea3c93885731e48442b48f2362159c79090dfca3c8186fe31e3dc37268f1e21b92c78e50721a3c6f8390b1e34c1baf0f19a0dd6878c1006e23c5d803671e2a401b20f14600d8c789d006b63c48801811e22c00bf8f0fdf33e47878f99de3c397cceb
        else
          0x1ef64b2a78f7a6595307bcd2ca8a3de3965441eeecb29f0f76a594e87baf2ca5a3dd1965261ee74b2928f72e594887b912ca2a3dbf9650f1ede4b2870f6e6594287b6d2ca083db3964fd1ed84b27e0f6aa5931c7b4f2c9783da4964b41ecf4b2578f66e592907b312c9383d92964961ec7cb2490f632592147b0d2c8fc3d839647a1ec04b2368f5ea590dc7aef2c8583d74964241eb5cb1eb8f5a258f587acb2c7a43d62963cc1eafcb1e28f57258f107aad2c71c3d539638a1ea84b1be8f52a581807a8f2c0ae3d41960511e9f4b0278f4e257fa07a6b2bfc03d2f95fdc
    else
      if x < 14 then
        if x < 13 then
          0x1f594c5ff8fab25ec887d532f63c3ea397a951f504bd458fa765ea247d352f4fe3e94979511f48cbca38fa2e5997c7d112cca83e859664c1f3fcb3228f9f2599087cf32cc6a3e709662f1f36cb3170f9aa598a87ccf2cc483e649661d1f30cb30e0f96e597f87cb12cbf43e55965ed1f264b2f48f9265979c7c8d2cbbe3e43965dc1f204b2ea0f8f65974c7c632cba23e2e965cf1f15cb2e70f8a2597287c4b2cb8e3e22965c41f0fcb2de8f872596f07c2d2cb3e3e13965941f084b2c60f82a595bc7c0f2cac83e049655c1efc4b2ac8f7d65955c7be52caac3def96552
        else
          0x1fc24e8d50fe06746987ef7398c03f789cc571fb94e5e08fdbe72efc7ec7386ea3f609c3731faece1b88fd6a70da47eaf386ce3f549c35d1fa8ce1ad8fd22706c07e8b383503f429c1a41f9fce0d00fcf2706707e6737ee03f309bf681f96cdfb20fcaa6fd807e4f37eb83f219bf581f8f4dfa80fc6e6fd307e3137e883f129b4791f87cda378fc326d1b47e13368c63efd9a2551f7d4d1258fbde689247de93447e3eeb9a1411f744d09b8fb8a63b447dbf31d9e3edc98ec51f6ccc7618fb42636f47d9b31b763ec798d601f624c6ac0fafa631547d77318a63eb598c01
      else
        if x < 15 then
          0x2032d8fd01018ac7e7080bf63f284059b1945202b58ca11012ac4de4808f626de403eb0d75201dd86b9900cabdb84805f5edae4029adedd201356f6d9005e932e48029499704011a4caf2005d264a900229322c7fff499123ffca4c871ffcd263f8ffce92c747fe1496363feaa4ac01ff3d255c0ff868dbe47fbd46dde3fdba36ed1fec51b718ff4a8d0f87f9f468743fc9a2e891fe35173f8ff028b9947f7b45cb63fb7a2e411fda5171b8feba8ab247f574557e3fa5a28cd1fd1514658fe72755dc7f333aada3f969d5631fc9ceab08fe427555c7f153a36c3f879d1b2
        else
          0x209eddbbb904deedd84826976ebe412bbaf5120945d7a79048aebc84823f75e3e4119bae41208b5d71b90442e9fd4821b74fe64107ba07920825d037903fae635481f77319640f5b939d20795c9cd903a6d01d481cd680e640e3b407120705a03490376d019c81af67eb040d4b3f502068d9fa41032ecfd00819167e7040c5b3f34206159f96102f2cb704817365b7e40b3b2d312058596979027acaddc8137656da4098b2b632049595071023eca8288119654044089b29fe2041d94fb10202ca7c880fb653d4407ab29e6203a59138901c6c89a480dd644ce4068b1fa8

private def refPage1 (x : Nat) : Nat :=
  if x < 21 then
    if x < 18 then
      if x < 17 then
        0x2101e0d6a907f70503483f58281641f7c140120fa609ff907bafc33483d77e19441e5beb9920f15f5cb90772eff1483b377f8641d6bbfb920e9ddfdb90736efeb4839577f5641c7bbfa120e25dfcf90706efe54837d77f2641b8bbf8920daddfc3906beef474835977a2641a6bbba820d1dddd010676ee8a483357743e4197bba1c20ca5dd0a1063aee7e48317773de4188bb9ec20c2ddcf2105feee36482f97719e4176bb8c120b9ddc5b905b6ee2d482d5771564164bb8a920b0ddc4f9056eee24482b17710e4152bb7a920a7ddbd390526ede44828d76f1e4140bb779
      else
        0x2161e68c190af7345b485759a2d642b7cd161215a668af90abb3455485579a2a642a5cd1492151668a390a7f344f485399a2764296ccdbc2149e66da10a372d604851596aee4281cacad213f65655909e31341484eb899f6426cc45f12134e22f39099b1179484c788bb64260c45d9212ee22eb9096b1173c84a988b824251c45b72127622da9092f116ac848b88b3a4242c4593211fe22c8908f31161c846d883cc4233c41e22116e1fce908ab0fe4c844983c924221c1e3f210f60f1e9086f078cc843183c624215c1e27210960f121083f078708413835cc4206c1ae2
    else
      if x < 19 then
        0x21c972d1890e3f968bc8713cb44a4386e5a2321c072bca10df795e3086f5caf124377e577f21b8f24a490dbb924fc86d1c927a4365e493321b17249890d7f9249c86b3c924a4356e491b21a6f239490d2b91c9c8689c79124341e3c7f219f71e3e90cef8f1cc866bc53904332e29bf21966dfba90ca76fdcc864db7ed24323dbf67218eebf3310c6b5f988862fafcaa4311d6b7921876b5b790c2f5adb48611ad6c64305d6b6121816b5ab90bf34dc4085f3a6e0e42f3cdf44217866f9e10b9337a1085c39bcf642d2cd19d2167e68cd90b333464485939a31e42c6cd185
      else
        if x < 20 then
          0x222f77d301116fbe96088a5df4aa444fefa53222677d2591127be924888ddf47e4443efa3c222077d1a110ebbde38886fdef144434ef7812218f7bbf910afbddd88851deee44425ef769221177bb391073bdbf88833dedf44416ef6f12209f7b7791043bdb94881bdedc64407ef02522027781190ffbbb0b087f7dd84643f5ebcc821f975e5f90f83aac0c87bbd55f243daeaaef21ebf557610f53aab90879dd23a243cbe91c921e4748e390f0ba46848779d20aa43b9e905321d9f482490ec3a411c8755d180a43a7e8c0321d0f2d2490e7b9691c8737cb47a4398e5a3b
        else
          0x2292818c6114880c61c8a2c01b52451300da72288006ce914340366c8a0df70724503fb82f227efdbf0913ebedf7c89e9ec55a44f1f62a322777b150913afd8a5c89cbec52444e2f628e226e7b14311367d8a0889a1ec4c644cdf626222657b12f11313d84e48983ec25e44bef612d225dfb091912d7d82688965ec12c44acf4be52254fa5ed9128fd29948941e94b6449af447d224bfa23991253d11c48923e88ce448bf13c52244789e191217c4ee48905e276e447cf1104223cf887d911dbc43e088e7e21e04470f10e8223577d3c9119fbe9bc88c9df4da4461efa63
  else
    if x < 23 then
      if x < 22 then
        0x22f70e947117ac74a148bd03a50645e21b6b922ef8db5b917706dab48bb236d5645d31b4e922e80da6f917346d3708b94369a845c41b45922e08da27916ec56dd48b702b6e645b215b2422d78ad8e116b056c6c8b4c2b37845a3159b422ce8a9ea1166854f308b282a3544591151a622c58a27c91620513bc8b041fdaa457f0fed322be07f64915e43fb1c8aec1fd7c45730feba22b687f58915a83fabc8ace1fd4a45640fea322b087f4d115783fa588ab01d5ea45550eaf322a9075749153c3ab9c8a921863245460c31222a186187114c41b2548a5c0d926452803194
      else
        0x235a168bb91ac4b45b48d5c5a2d646a82d11d23529688991a7cb37208d3859b8046932cd5d2348166ad11a34b35588d1459aa646842cb552340965a9919ec9e7d48cf04f3e64675279e9233913cf3919bc9e7788cd84f3b44663279d1233013ce7919749e7348cb44f38a4657279c3232a13cdd119449e6d88c904ed604645276a8232113b52918fc9da8c8c784ed364636238fd231991c7d118b47e5648c543f29e46241d65d23108eb2d9186c758e48c303ac6e46121d62d23078eb1591830758888c123ac3c46031d51123000ea83917e8754148bee3a9f645f11d292
    else
      if x < 24 then
        0x23c32f37311e0d79b888f00bcdb2477d5e6d723bbaeb3491dd17597c8edcb5ada476b5ad6b23b42d6b091d956b57c8ebeb3080475c5983823acacc1991d4d651448ea0b288e474a5933123a3ac99391cd557a888e64abd3c472c55d3a2394aae9b11c8d56d748e40ab6a6471a528f5238ba947991c45372d48e1c9b956470b4dca9238426e4f91c15372708e049b92846fc4c8f9237ca647791bd9323b48de6991c646ea437192373a1b8791b84f4eb48dbc7a74646db3d3a1236c1e9cb91b48d32a48d9e6994e46c9348dd23631a46d91b00c3a648d7a61d2e46b72d179
      else
        if x < 25 then
          0x243538dd91219dc6ebc90c2e370c485e71b82242c38dbc92155c6ddc909ee3472484c71a2f242338ceb1210dc6748907ae0bea483a705f3241a3582f920c5ac150905cd609848286ad5e2412b56ad12089ab544903ed5a9e481c6ad45240cb56a19204da3e349020d1f16480d68f822405347bf120119fab49002cfd5647e9626c523f1b12ac91f818953c8fb4c4a8247d76253723e8b129a91f39894ac8f90c0b1a47c56058b23e1302c111efd815f88f6cbfcb247b35fe4f23d52fc4891e9d7e23c8f42bd5aa479e5ead323cc2f49311e557a4888f1ebd238478c5e914
        else
          0x2484c74761241a3a39092011cf6848fd8e7ac247bc70a3123d23850891dd1bfec48eb8dff22472c6ff51238a37f9891bf1bfbc48dc8dfda246b4509c9234e284c891a11425c48ca899792463c4cb7923060c630917d0630848b87f6e8245abfb70122bde50249158f280c48a3733b82450399d812269cceb0912ee674848917323524473991992221cc850910ae6418487f73031243e39817921cdc6ee490e0e376c486d71bb5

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

def db : Database := MinorProducts.database 62673 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1236).map item

theorem count : rows.length = 1236 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 2,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (4392,[(63656,true),(62235,false),(62266,false)]) ∧
    item 1 = (4394,[(64109,false)]) ∧
    item 2 = (4395,[(64112,false),(60614,true)]) ∧
    item 9 = (4408,[(64718,false),(62266,true)]) ∧
    item 161 = (4629,[(97837,false),(2,true)]) ∧
    item 1235 = (6232,[(544164,false)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62673 by omega),
    MinorLinks.extend,MinorDictionary1355.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62673 := by
    by_contra! h
    rw [MinorDictionary1355.outside _ (Or.inr (show 62671 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts1355

-- cert36 section ProductTrace1355
-- Generated by generate.py from 1355 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts1355

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 4389. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace1355
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts1355 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 7 then
    if x < 3 then
      if x < 1 then
        0x13c503013804d013004b1408501012804914004ff012004713f80460114044010c4fd13f0042010404000fc4fb00f803d13e803c00ec4f900e803913e003800dc03600d44f700d003313d84f500c803100c002f13d002e00b44f313c84f113c04ef00b002b13b84ed00a802900a04ec009c02613ac02500904ea13a4023008802100804e8007c01e139c01d007001b139801a00644e51390018005c4e300580151388014004c01200444e1004000f138000e00344df003000b137800a00244dd13704db0020007001800513684d90010003136000200044d700004d613544d4
      else
        if x < 2 then
          0x2b00ab14980aa02a40a8029c52502980a514900a4028c52302880a114880a0027c521027809d148009c026c09a026451f026009702580951478094024c092024451d1470090023c08e023408c022c51b02280891468088021c0860214519021008314605170208081145808001fc07e01f407c145407b01e8514144c07901e007701d851201d4074144407301c851001c407001bc06e01b406c143c50e01ac06a01a4068019c50d14300660194064018c50b01880611428060017c05e0174509017005b01680591420507016005701580551418054014c50514100520144050
        else
          0x3e40f8156455803dc0f603d40f403cc0f2155c0f103c055615540ef03b855403b40ec154c0eb03a855203a40e815440e7039855003940e4153c0e3038854e03840e015340df037854c03740dc152c54a036c0da03645491520547151854515105431508541150053f14f853d14f053b14e853914e00d8035c53703580d514d80d4034c0d2034453503400cf03380cd14d00cc032c53303280c914c80c8031c53103180c514c00c4030c0c203040c002fc0be02f452f02f00bb14b80ba02e452d14b052b14a80b802dc52902d80b514a00b402cc0b202c40b002bc52702b80ad
    else
      if x < 5 then
        if x < 4 then
          0x4f813d04f059404ec13a164c592164459004e413804dc13604d4134163c13304c858e163458c04c413004bc12e162c12d04b058a04ac12a162458804a4128049c126161c1250490586048c1221614121048011f0478584047411c160c11b046858204641181604580045c116045411415fc113044857e044411015f410f043857c15ec10d043010b042857a042410815e41070418578041410415dc103040857615d457415cc57215c457015bc56e15b456c15ac56a15a4568159c5661594564158c5621584560157c55e157455c0404100156c0ff03f80fd03f00fb03e855a
        else
          0x664198065c5b90658195065019316e05b70648191064018f06385b6063418c062c18a16d41890620187061818506105b416cc5b216c45b0060c182060418016bc17f05f85ae05f417c16b45ac05ec17a05e417816ac5aa05dc17605d417416a417305c817105c016f16a016e05b416c05ac5a705a81691698168059c5a505981651690164058c5a3168816205845a1058015f168015e057415c056c59f167815a056459d0560157055859c0554154166c153054859a1664151054014f053814d053014b05281491660148051c14605145971658144050c1420504140165413f
      else
        if x < 6 then
          0x179c1eb07a85e607a41e817945e4079c1e607945e307901e317881e207841e0077c1de17841dd07705e0076c1da177c1d907605de075c1d607541d417741d307485dc07441d0176c1cf07381cd07301cb07285da07241c817641c707185d8175c5d607141c4070c1c217541c107005d406fc1be174c1bd06f05d206ec1ba17441b906e05d006dc1b6173c1b506d05ce06cc1b217341b106c05cc06bc1ae172c1ad06b05ca06ac1aa06a45c917205c717185c517105c317085c117001a8069c5bf06981a516f81a4068c5bd06881a116f01a0067c19e16ec5ba067419c066c19a
        else
          0x8fc23e08f423c184c23b08e8239184823808dc23608d4611184023408cc23208c423008bc60f08b822d08b060e08ac22a08a460d08a0227089860c0894224088c60b0888221088060a182421f087821d087021b08686080864218085c60708582151818214084c60508482111810210083c603083820d180820c082c601082820918005ff17f85fd17f05fb17e85f917e05f717d8208081c5f5081820508105f4080c20217cc20108005f207fc1fe17c41fd07f05f017bc1fb07e81f907e05ee07dc1f617b45ec07d41f407cc1f217ac5ea07c41f017a41ef07b85e807b41ec
  else
    if x < 11 then
      if x < 9 then
        if x < 8 then
          0x18e463818dc2990a602970a582950a5029318d86350a482910a4028f0a3863418cc28d0a3028b0a2828918c82880a1c2860a146310a102830a0828118c062f18b828009fc27e09f462d18b027c09ec62b09e827909e027718a862909d827518a027409cc62709c8271189827009bc62509b826d189026c09ac26a09a462309a02671888266099426418842630988261188061f098025f097825d097025b187825a0964258187461c095c2560954254094c252186c61a1864251094024f093824d093024b09286180924248091c617091824509106161854614090c2420904240
        else
          0x19902ee0bb42ec0bac2ea198c2e90ba02e719882e60b942e40b8c6610b882e119802e00b7c65f197865d197065b0b782dd0b7065a0b6c2da0b642d819642d70b582d50b506580b4c2d20b446570b402cf0b382cd19582cc0b2c65519506530b282c919486510b202c7194064f0b182c519382c40b0c64d193064b19282c20b042c019242bf0af8648191c2bd0af02bb19182ba0ae46450ae02b719102b60ad42b40acc6430ac82b119082b00abc6410ab82ad19002ac0aac63f0aa82a918f82a80a9c63d0a982a50a902a30a8863c0a842a00a7c29e18ec29d0a7063a0a6c29a
      else
        if x < 10 then
          0xd3034b0d283490d203470d186860d143440d0c3421a143410d0033f0cf86840cf433c1a0c33b0ce86820ce43380cdc3360cd43340ccc3321a043310cc032f1a0032e0cb432c0cac67f0ca832919f83280c9c67d0c983250c9032319f03220c843200c7c31e0c7467b0c7031b19e831a0c646790c6031719e03160c543140c4c6770c483110c4030f19d830e0c346750c3030b19d030a0c246730c2030719c83060c146710c1030319c03020c0466f0c002ff19b82fe0bf466d19b02fc0bec66b0be82f919a82f80bdc6690bd82f519a02f40bcc6670bc82f119982f00bbc665
        else
          0x1ac06af1ab86ad0e883a10e8039f0e786ac0e7439c0e6c6ab0e686aa0e643981aa43970e586a80e543941a9c3930e483910e406a60e3c38e1a9438d0e306a40e2c38a0e243881a8c3870e186a20e143840e0c3821a843810e006a01a7c37f0df869e0df437c0dec37a1a743790de069c0ddc3760dd43741a6c3730dc83711a683700dbc36e0db436c0dac6990da83691a603680d9c6971a586950d983651a506931a486910d903630d883610d8035f1a4035e0d7435c0d6c68f0d683591a383580d5c3560d5468d0d503531a303520d4468b1a283500d3c6890d3834d1a20687
    else
      if x < 13 then
        if x < 12 then
          0xffc3fe0ff43fc0fec3fa1b4c3f90fe03f70fd86d20fd43f40fcc6d11b406cf1b386cd0fc83f11b303f00fbc3ee1b2c6ca1b243ed0fb03eb0fa86c80fa43e81b1c3e70f986c60f943e40f8c3e21b143e10f806c40f7c3de1b0c6c20f743dc0f6c6c10f683d90f603d71b003d60f546bf0f503d31af83d20f446bd0f403cf0f383cd1af03cc0f2c3ca0f246bb0f203c70f183c50f106ba0f0c3c20f043c00efc3be1ae46b80ef43bc0eec3ba0ee43b80edc6b70ed83b50ed03b31ad83b20ec43b00ebc6b50eb83ad0eb03ab0ea83a91ad03a80e9c6b30e983a51ac83a40e8c6b1
        else
          0x1bd845c116c6f5116845911604571bd045611546f311504531bc845211446f1114044f113844d1bc044c112c6ef11284491bb86ed112044711184451bb0444110c6eb1108441110043f10f843d1ba86e910f043b10e843910e043710d86e81b9c43510d043310c84311b9843010bc6e510b842d1b9042c10ac6e310a84291b88428109c42610946e110904231b8042210846df108041f107841d1b7841c106c41a10646dd106041710584151b70414104c6db10484111b68410103c40e1b6440d10306d8102c40a1b5c40910206d6101c4061b544051010403100840110006d4
      else
        if x < 14 then
          0x12c04af12b872212b44ac1c844ab12a872012a44a81c7c4a7129871e12944a41c744a312884a11c704a0127c49e127449c126c71b126849912604971c6849612547191c607171c587151c507131250712124c4921c444911240710123c48e1c3c48d123048b122870e1c34489122070c1c2c487121870a12144841c24483120870812044801c1c47f11f847d11f070611ec47a1c1447911e047711d870411d447411cc70311c84711c0847011bc7011c006ff1bf86fd11b846d1bf046c11ac6fb11a84691be8468119c6f91198465119046311884611be0460117c45e11746f7
        else
          0x734134c4d21ccc4d11340732133c4ce1cc44cd1330730132c4ca13244c81cbc4c713184c51cb84c4130c72d13084c11cb04c012fc72b12f84bd1ca872912f04bb1ca04ba12e472712e04b71c984b612d472512d04b31c9072312c84b1

private def selectorPage (x : Nat) : Nat :=
  selectorPage0 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 3 then
    if x < 1 then
      0x5d50171405b50163a057d015b4056481572054d014f4052d0143804f58137604cd012f404ad01274048d011e504654113604448109804150100503f100fa203d900f1503b500eb2039580e14037500d67035080cf5033480c76030d00be502e540b3602b580a94029c80a160271409a20259009420241008b502248083601fd007b401dd0072501b9006c20199806330184805f20174805b20160c05620149004f30130c048401110041300f50039400dc8033400bd002960098c0233007d001c3006880182004d400f4002d00083001880042000880002
    else
      if x < 2 then
        0xa9882a420a88829a80a59029420a48828c60a21028440a01027c409e10274409b9826a40999026240979025a40959025240939024a409190242408f9023a408d90234208c88230208b8822c208a8822820898822420888822020878821c20868821820858821420848821020838820c2082882082081882042080881fe407da01f2407c081e88079101e22077901da4075901d24073901ca4071901c2406f901ba406dcc1b3406c481af206b481ab206a481a72069481a320684819f20674819b20664819720654819320644818d406250183605f581794
      else
        0x10a5042541085041f2106584154104c840d6102c84074100d03ff40fed03f740fcd03f030fb103e570f8503dd40f6503d360f3d03cb40f0e03bf40eed03b920edc83b160eb503a940e9503a140e75039940e55039140e35038940e15038140dfc837d20dec837920ddc837520dcc837120dbc836b40d9d036340d7d035b40d51c34e60d25434450d01033b50cd1c33220cc0832e20cb0832660c89031e40c70831660c50830f50c25830450c0102fc40be102f440bc882ee40ba902e460b8102dc40b6102d440b4102c790afe02ba50ad542b140ab142a84
  else
    if x < 5 then
      if x < 4 then
        0x1675059b2165d059521645058d4162c85892161c8583415fd057b415e0c574415c1056a61599056241579055a4155905524153185475150d053f414f48536714c1852b5149d05225147905195144d85112143c8509614150501413ed84f7413cd04ef413ad04e74138d04dd6136504d54134504cd4132504c54130144bc412dd44b3412bd04ab4129d04a251279049a41259049241239048a412190482411f9047a411d90472411b9046a41199046241179045a41159045241139044c211288448211188444211088440210f8843c210e88436410c5442d4
      else
        0x1ccd072f41cb4872b21ca4872721c85871c51c64c71541c45070d41c1d870341bfd06f961bd506ef61bad06e741b8d06de51b6906d461b4106c881b1106c041af886bc21ae106b621ad086b221aaa06a461a81069a61a59069241a40868c41a210680819e5c673619b5866941995065c91961065261939064a41911863c818e10634418c1062a618918620418710618418510610418310608418110600417f885fa417d905f2417b905ea4179905e24177545d94175505d05173105c84171885c42170885c0216f105b7516c945ae416a545a54168c85a12
    else
      if x < 6 then
        0x2368c8d64234908ce4232548c54230508bd422e508b5422c508ad4229d88a342279489a42259089242240888e22230888a222190882421f9087a421cdc86d621ac886742185885d4216508554213d884b4211d0843420fd083b420d1c82d7209d882252079081a42059081242039080862011080041fe987f461fb987ea41f9907e241f7907da41f5907d241f2dc7c471ef987ba41ee087b621ed087b221eb907aa41ea087a621e81879c41e61079261e39078a41e19078331df5877941dd5077141dad876651d81875971d49c74c61d1d474251cedc7374
      else
        0x95542545094d425250943624fd093b424dd0933424bd092d224a5092542485091d42465091542445090d4242509054240508fd423e508f2723b548e94239c88e52238c88e12237c88dd2

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0xee2a08625c4312a1dc5010c3f8861f43b2f21dc400ee20886204430f61d97810c3b8861d43b8601dc2310b3c8859cc42cf81da9f10b388859ac3b8401d9610ee0d079d9442c9e2164d0f375076d7441352209a30ec76076a74400ae20055100278801343b3a820027100128769a83ffa21ffcb0ed34079b8c3f4321fa130f34f07e67c3f33a1e6e20f3698799d03cd5a1e6740fa9387d4943ea3e1f51d0ecc507d4643ea261d9770ece90767543ea321f5130ecbc07d3843e9b61d99e0f34f87c5403b2c21d9860f3488799d03cc6e1e61e
        else
          0x12a7689539c4a9ca1dfbc0ecb0877d803be3e250b1128558765683bd6e1d9040ef0588fc9c47e4a1d8d811c2388e1144707e2383d0eef30777443b1601dda111ae888d72c46b92235c30ed4e0773bc4580222bfb0eeb3076eac4579222bc30eeae079ee4454ce22a650f37508a0a445046228211140d8774f83ba5a227ff113fe8768583b8461dcee0ee5d888804443f6221f9110f9876750443de221ed0ee4d079a7c3cf181dc230ee3c0771e43b8441dc770ee1208693c4349a1dc740f3bf8799d03b846218a910c518862b04313e2189d
      else
        if x < 3 then
          0x149eb8a4f543b6081e1fd0ed5f07a40c50df2286f3143788a1bac3cf9027f8113fbd876a743c2d41e16913f8889fc2c3b52c2795913ca989e5444f2962794913ca18783003b48a1e1141362389b1144d86e26c351362007a21c3cce81e06b1320889902c4c812264030ef2e07808c4c4a22624b0ece10986e44c366261b1130d58779104c352261a3130d089866c3c08825c9112e45877e144b91225c830f0190780d44b92225c8b12e4489720c3bf041df6f12bf3895f943c0001d98d0efe707a1e44ac6e2563512b178958b43cf90254ef
        else
          0x17efc8bf7cc3b154000d917eb48bf58c5fac22fd5b0ec550003345fab22fd530ec550000f45f8f22fc730ec550762b45f8c22fc5b001920000645f8b22fc530ec5507966c5c6622e32b0f05d0b539c5a9ca2d4df16a6e8781105a6922d343169a08b4cec3c8b81e511169838b4c145a5fe2d2fd0f01a0771e43c9781e977163a38b1d1458e7e2c73d1639b8b1cd43cf901e449161038b08143b8802bf3715f9a8afcbc57e5a1e45c0f2248afc2457e061df820f4a58799d03c7b62b86f15c3687701056c1e2b60d15aff8ad7f456c101e265
    else
      if x < 6 then
        if x < 5 then
          0x194dc8ca6cc003d400197194ab8ca5543b1b01d8d9193c08c9dec64ef2327730003507634c6492e32495192478c9234002281d8d31923b8c91d4001f8000d91922c8c914c3b1a4000e5190f08c876c3b1a41d8d31902b8c8154000181d8b1182a88c152c60a9230543182a08c14ec60a72305330011f0c105c6082a0018b0ec580c0b7c605ba001970ec5800005c3b1601d8af0018b000cf45fdee2fef50ec560762ac5fdee2fef50001e0762ac5fdbe2fedd000120005145fc622fe2b17f148bf88c5fc422fe1b0ec550004b45fc022fdfb
        else
          0x1a086800a703b1da3379919bc9800270000f23377719bba8763b00025a3363719b1a8763b00013a3351719a8a8763b00010a334ff19a7e8763b03b1b632b0f19586800a703b1b632af71957a8009e03b1b632aef195768009b03b1b632ae7195728009803b1b6005551957007636c655be32add0012a07636c003b81d8db000e80007143b1b41d8db000e207636c003701d8db000d607636c00340001950ec6d07636c003281d8db000c407636c000b81d8db0002807636c000881d8db0001c07636c000581d8db0001007636c000281d8d9
      else
        if x < 7 then
          0xecb08004f8002661d9600ecb08004c80024e1d9600ecb0800498001d61d9600ecb08003a8001be1d9600ecb0800378001a61d9600ecb08003480018e1d9600ecb08003183b2c20008a0ecb08001f83b2c2000720ecb0800198000561d9600ecb08000a80003e1d9600ecb0800078000261d9600ecb0800048002ba38e991c7498765483b20a34f511a7a58d3d2469e8634f411a79d800a7069cbe34e5d0012a876410001aa1d9040ec7f8d2d3c6969a34b471a5a28d2cfc6967a0023e0ec808d2b64695a6004ea0003b8763f83b1e63410f
        else
          0xecbc8ec164760a600192000248e946474a261d96a000068e9364749a61d96a000ae8e9204748f63a4791d2398765a8001fa3a3b91d1d98765a83b2c239c491ce21800af83b2c239c311ce15800b287384e39c250015f8765803b2c239c291ce11800af83b2c239c191ce09800a983b2c239c111ce058009a83b2c239c091ce01800978737de39bed001358765803b2c239bf11cdf58009a83b2c239be11cded8009483b2c239b911cdc58006a8736de39b6d000d5876580736ce39b65000cf876580002961d9600ecb08005280027e1d960
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1e1a78f0d347868e3c3451e19f8f0cf47866e3c3350ecc607662c7868e3c3451e19f8f0cf47866e3c3351e1a50f0904784763c2391e119876628783e23c1eb1e0f48f078c3b3141d98d1e0f48f078c783d83c0711e0358f01a4780c61d98a0ecc38ef4bc77a5a002ca0ecc38003483b30e000120ecc38000183b3023b9511dca58ee524772863b9411dc9d8008f8770de3b86d000e38766000008e1d9800ecbf800d187633e3b19d1d8cb8ec6540054e1d9780ecbc8ec204760f60019e0ecbc8ec184760b60019e000c98ec15c760aa1d978
        else
          0x1428768c80020a1da320ed189161448b0964584922c218008f80014e1da30223cf911e7488f2e447950ed0e07687488e224470b22380911bec88e0c44561222ad91156488aa61da1a2206c91034c0054e1da160ed0b90fffc87ffa001fe000f990ffe487fe61da16000f990ff6487fa61da16000ca8768400015242fb9217d9876818002ba42e99217498768183b3aa40bd1205e5902f24817860026a002af902f04817761d9d20ecea902f04817760025e00129902edc8176a1d9d4000e38ff2647f9261d9c2000848fde5c7ef2a1d9c0
      else
        if x < 11 then
          0x8000afc9987e4cc3d0ed4e000afc9983e4cc1d0ed4e076a5c98a2e4c5150007c0004b4979f24bcf30ed470769a491f7248fb3247de11b13c8d89a46c472362291b0fc8d87a1da440ed2191b11c8d88a46c3f2361e91b1288d82246c0b2360491b00c3b48446bc1235dd91aee48d7661da420ed2291aee48d76646bbc2359891acac8d65246b230ed211199448cc9646649233219199048cc761da3e0ed1e8003483b47a000c60ed1e8000483b47a000060ed1991713c8b89a45c4722e22800a708b85245c230013c8768c88b76245bab
        else
          0xed5f13b4049d9f6001af0ed5f0000bc3b57c1dac10019713aa849d5364ea9927549800a943b5744ea19275098009143b5741dabb273379399b4000080003126a779353b43b550000e5269bf934df43b55000031269379349b43b5501da9f26703933814005481da9f266fb9337d4005481da9f266cf933674004a01da9f266cb933654004881da9f266a7933534003e01da9f2669b9334d4003c81da9f2666f933374003201da9f000980004943b53c1da9f00092076a7c001a01da9f00062076a7c000e0000650ed4f076a7c000c81da9f
    else
      if x < 14 then
        if x < 13 then
          0x2d72396b9140047c0008f0edc5167fbcb3fda002a50edc00007c4b3dbe59edd0edc0000514af6be57b5d0edae0002d4af47e57a3d0edae000944aaf425579b0ed95000944aaf32557930ed95076cb4004a2557960ed9595595caacaa001840ed828014fca66a25334b299a094cceca668c1db052997094cb6c00404001af2993794c9b43b608001af298b794c5b43b6081db052985c94c2cca6162530ab000410003c4a5ae252d6b0ed7f000334a5ab252d530ed7f076afc9de9e4ef4d277a393bd149de7e4ef3d0011f13b8e49dc66001a3
        else
          0x31ff5800a003b84263fe931ff18009d0c7f1e63f8d00110877080c7efe63f7d001108770803b84263f3131f95800700002c21dc20000aa877080002021dc200ee10800400001ea1dc200ee108003d0001421dc200ee10800280000821dc200ee108001003b83663e2f31f16800b283b80a0059d311a4988d0cc469c1dc053107098836c001c00012d30c7b9863d43b7f81dbfd30b3c9859cc002581dbfd30ab098556c001081dbad001e8076e44b64a25b24b2d92496c90c005385b1f72d8fa8009843b720000ed0edc8076e2cb5c9e5ae4d
      else
        if x < 15 then
          0x321e9077094c8772643b3321df077094c873264393321cf190e44c871664389321c18770883b84a64389321c1990e383b8466438f321c6990e083b8466437f321be990dc83b8466436f321b6990d883b84a64359321a9990d783b8466435f321ae990d483b84a6432932191990cb83b84a6431932189990c783b8466430f32186990c083b846642ff3217e990bc83b84a642c932161990b383b84a6428932141990a383b8466428f32146990a083b8466425f3212e9909483b842640413201d800b80c806e640350016a8770803b84263ff1
        else
          0x32f9a997cbccbe5a002bf0ee201979fccbcfa0025f0ee200770fccbcfe65e7d002af077104cbc8265e3b0012f0006accbb1e65d8d0ee2000061ccbaae65d550ee200770ccca42e652150001e0005d4ca372651b3328d89946ac3b864001153287099436c3b8641dc253221c9910ccc887c1dc23322179910b4c88441dc253220c99104cc883c1dc233220f991074c88241dc23321ff990ff4c87e4643f1321f5990fa4c87c61dc220ee12990fa4c87c6643ee321f0990f6cc87b2643d30ee11077094c87b2643d3321ef07708cc87be643dd

private def payloadPage1 (x : Nat) : Nat :=
  if x < 23 then
    if x < 19 then
      if x < 17 then
        0x347219a3904d1c7668e4e345e79a2f34d178e68bc50ee380771b4d10826883b001701a1f5cd0faa002750ee360004043b8d86824f341269a091cd048a6823f3411e8771903b8c668247341229a08fcd047a6824a340909a046cd0232681130ee31077194d02426811b3408a19fe84cff3667f9933fc98771883b8ca67fa133fcd99fe50cff2267f8b33fc499fe0c3b8c41dc5933c2899e12ccf092678430011f00017c3b8b01dc57001af19b0e4cd86666c3133615800b543b89466b81335bd8009d43b8941dc4d335c099adec00ae865f37
      else
        if x < 18 then
          0x3b1289d892c005380011d0eea407750cebc9e75e4d0011f0002fc3ba8474f413a79d800b543ba6c73f3f39f9e800afc3ba581dd23000040005543b9c4000a10ee710009acdbba26ddcb0ee5d00091cdbb726ddb30ee5d0009acdbb626ddab0ee5d0772f4004d66ddae0ee5d9b72fcdb97a0019e36e409b71ec0033e1dcba0ee569b3d44d9e966cf49367a18008f8003466cd7f366be8772b0002426c9b1364d5877298001fa6c999364c9877298001ca6c981364bd877298002426c731363958772983b94e6c5df362ee8001503b8e268e49
        else
          0x3e2a6800a703bb327c0513e0258008f8002ba7bb393dd998776483bb267b7bf3dbde8002d0f009e7804d3c0239e01143bac81dd633c0239e0114f00941dd653bfc89dfe2ceff0877f813bfbd9dfde4efee61dd623b9eb9dcf54004ea1dd5c3b9bb9dcdd40042a1dd5c000b08775703baba00100000208775703baba000400eeac9dc924ee4867724e3b8af9dc574ee2ae771550eeac1dc53cee29a771473b8a28775603baa676c473b6229db128ed4e276a6b3b5349da98c3baa41dd4f3b3179d98b400594000070eea707753c0000c1dd49
    else
      if x < 21 then
        if x < 20 then
          0x3ea8a9f543cfaa1a000540eed59f541cfaa0a000480006c9f4da4fa6c61ddaa000189f49c4fa4d61ddaa0eed49f45c4fa2d67d1693e8b18009c83bb527d1513e8a59f4524fa2860025a0eed49f4244fa116001ca0eed49f4204fa0f6001b20eed49f41e4fa0e6001b20eed49f41c4fa0d60019a0eed49f4184fa0b6001823e7e39f3f14002161dda83e7db9f3ed4001e61dda83e7d39f3e94001b61dda83e7cb9f3e54001861dda8000258776a00054e7ca373e51a8776800054e7ca173e50a8776803bb427c9813e4bd8007f83bb367c54f
        else
          0x4398fa1cc74001861de5c000c5a0cd65066a61de0a0ef04a0ba8505d3682e9941749a0ba4505d16001140ef0480105505d4282e9b4174ca0ba4d05d1c1de0941740a0b9ed05cf282e730007e07782505cd282e6341730a0b96c001c8000f1415f7a0afb43bc101de0941534a0a98c000308143140a15a050a5028468142140a0da05065028261dde60eef3a047bd023da811e20eef1a0357d01aba80d57406aa8009c8febbe7f5dd000cb877740fe4ce7f265000d98777303bb567d52f3ea969f549cfaa4a000600eed59f547cfaa3a7d517
      else
        if x < 22 then
          0x4bed1877db83bec2971314b895800b283be2e92a4f49526a4a91d2548a001800ef6fa3fbbd1fdda8fee20ef6ca3c9451e4968f24947921a3c9051e476002ea467b0a33d6c004aa1deb60ef40a25365129a6002480ef408007103bd02001b80ef40a25165128a6000c80ef40800170000121de800ef408000203bcee88bbf445dea22edd1176a88baf445d68002d03bcee88b9f445cea22e5d1172a0009c0ef3ba22e3d1171a000900ef3ba22e1d1170a88b7f445be8002100015288929444918779d83bcca8790143c7d800848001561de64
        else
          0x16500049c3bf981dfcd00063077f34000241dfcd00003077ef538ea29c74b4e3a4a71d0d38eac1dfab4db43a6da14005169b68a0efd58009cd36cd49b58f4dac680072c3bf589b5874dac280072c3bf589b2af4d9568000cc3bf581df834c8c3a64615322fe9917d000cf077e0d322ee99175000c3077e0d322de9916d000d5263ee531f6698fb14c7d580034c3bf041df794c318a618ac000c01df794c314a6188d30c429861b0002a077de530c32986130001e0004253098e984c50efbc077ddd3098e984c50020425f6c52fb5697da9
  else
    if x < 26 then
      if x < 24 then
        0x52064a9030c00354a40675203280064c3c068001bb5194ca8ca4c3c044001bb518cca8c64c3c0441e021516d4a8b68d45b42a2d9b0008a2834bd41a5aa0d27506928780003c002a0b59505a9a82d4541696a0b444fe28a7f12d3f8929fc434fe20a7f0ec3bfdc9fc394fe19a7f0c53f8569fc294fe11877fb83bfe29fc314fe15a7f0a53f8469fc364fd2fa7e9753f4ae9fa550eff827e93d3f49a9fa474fd22877fc13f3fe9f9fd4fcfba7e7d53f3de9f9ed0eff8077fad3eade9f56d0013927cb253e5860010b0eff5077f353a6629d32b
      else
        if x < 25 then
          0x5aa43ad52156a8feb547d0f09c2d51dd6a8eab546f5aa36ad519d6a8ca1e1380f097ad1d3d68e9ab47475a3a2800ba83c236b2cb75965aacb2e83c21a000d20f0868003183c21a000120f0868000195e61eaf30d001158783903c182acbb9565d9ab2eb83c16a001dc0f05a8007403c156ab3c7559e2aacefd5677a000b453d68a9eb2c005161e06a0f035a9ea5d4f52a002420f01aa9072548386a41c1520dd8009783c066a41b7520da801518004d6a41af520d68780d00048ea4197520ca8780d03c06a00547520cb0780d5481a2a40cb
        else
          0x6278db13c5984bfec25fd000d78787f17f722bfb8b000e58787397c87ebe43d001288786d17c84ebe425001288786d17c83ebe41d00122af905d7c82a1e1b40f0daaf8d857c6b6001840f0daaf8d657c6a6001845f0dbaf86d57c35ebe1ad000688786d03c33ebcf275e792af3c7d79e3a0005400090af37c579bd6bcde95e6f1878678001e2bcd915e6c58786783c2d6b924f5c926800b280054eb92195c9098785a972252b9123000f98785a83c2d2b8d395c6998009e17178eb8bc5000e28785a03c2c2b83515c1a58006016a91eb548d
    else
      if x < 28 then
        if x < 27 then
          0x6eda4b76d0c005d41e3870003235e845af4160022b0f1a3078c25a6f92d37c369be0b4deec00168cddc766ee2800a2c3c568cdb3f66d9e80036c3c5681e28b65a33b2d194003201e25f645d3b22e959173ec8b9d0008a000365916d2c8b630f12f00048591262c892b0f12f000365911d2c88e30f12f07897d911cec88e50006c07897d90f1ec878d0001831453d8a29ac5147628a2b144fd8a27a1e2246289bb144d58a25ec512d62893b144943c4481e22362897b144b58a24ec512562899313c8589e36c4f19627898788883c44ac4f21
        else
          0x752da800d043c8a81e453752dbba96d400080e9c8f74e468009ac3c8900019f74db7ba6db43c8901e44974db4ba6d8c00324e99ef74cf6ba679dd33ca000eb0f224000485d1de2e8eeb0f21d39ce7dce73ae7397739ca8790903c82ae6581732bdb995d9cc5c2e62db00140879039cc442e621b000e08790383c81e0015400080879038001ea1e40e0f2078000d00054ae3f1771f8a878fc1c7c4ee3e25000f8878fc03c7e2e3ce971e718004c03c7a6e1b4f70da6800601bd0f2de8736f438b7a1adbd0d2de8630f1d3078e85bb6a2ddb4b
      else
        if x < 29 then
          0x7b3d7bd9eb43ca20002537b3d3bd9e943ca201e5117b368bd9b2c00354f668f7b3468006ac3ca201e4ff7aca7bd65340047c1e4cd7901cbc80cde407cf1e3f78f1ebc78dde3c6af1e2f78f16879331e14bef0a5d7852bbc29543c978eff1f77f8e8007043c960001610f2580005543c9601e4b1000aa0002843c9601e4b10004a0000d43c9601e47300145bb12083c8eaec391761c58006c83c8eaec381761bd8006683c8eaec379761b9800669d5cbeeae5d7572bbab9543c8b8ea991754c5800a043c8a41e455754c8baa62c00b00ea5b7
        else
          0x2d584da4c26d0c3cc2d09a7984d398008843cc2c002bf84b17c258b43cc290954f84aa680082c3cc290954784aa28007fe12a7f0953d0f30a0797de0d6ef06b75835bd0797d60cca30664b0017540842604206002130f2dd0007fdff3e2ff9eb0f2cd3ee01df700a0022b0f2b20005843ca9c1e5217bbe8bddf2c00ae8002757bbe4bddf0c3ca3c1e51f7bb67bddb3400380f76b97bb598007043ca3c1e51f7babbbdd5d4002000025f7b3e7bd9f343ca201e5117b3e8bd9f2c004bc0025f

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

def leftover : Clauses := (List.range 609).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1236 then (item (selector i)).2
  else remaining ((selector i - 1236) % 609)

def suffix : Clauses := (List.range 1845).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 609 ∧ suffix.length = 1845 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1236) % 609,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 609)),rfl⟩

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
    [[(62223,false),(62235,true)],
     [(62266,false),(62280,true)],
     [(60611,false),(60592,true)],
     [(63656,true),(62235,false),(62266,false)],
     [(63656,false),(62287,true)],
     [(64109,false)],
     [(64112,false),(60614,true)],
     [(60623,false),(64109,true),(64112,true)],
     [(64137,false)],
     [(64140,false),(60614,true)],
     [(60604,false),(64137,true),(64140,true),(60650,true)],
     [(60649,false),(60603,true),(64137,true),(64140,true)],
     [(64142,false),(60524,true)],
     [(64143,false)],
     [(64146,false)],
     [(64147,false),(60604,true)],
     [(60613,false),(64142,true),(64143,true),(64146,true),(64147,true)],
     [(62266,false),(62294,true)],
     [(62266,false),(62313,true)],
     [(64718,false),(62266,true)],
     [(64719,false)],
     [(62321,false),(64718,true),(64719,true)],
     [(64777,false)],
     [(64780,false)],
     [(62287,false),(64777,true),(64780,true),(62321,true)],
     [(65509,false)],
     [(65512,false),(60703,true)],
     [(60724,false),(65509,true),(65512,true)],
     [(65554,false),(60706,true)],
     [(65555,false)],
     [(60725,false),(65554,true),(65555,true)],
     [(65574,false)],
     [(65575,false),(60685,true)],
     [(65578,false),(60706,true)],
     [(65579,false)],
     [(60650,false),(65574,true),(65575,true),(65578,true),(65579,true),(60750,true)],
     [(66769,false),(60827,true)],
     [(66772,false)],
     [(60534,false),(66769,true),(66772,true),(60846,true)],
     [(68390,false)],
     [(68391,false)],
     [(62325,false),(68390,true),(68391,true),(62386,true)],
     [(60941,false),(60592,true)],
     [(68405,false)],
     [(68408,false),(60592,true)],
     [(60944,false),(68405,true),(68408,true),(60751,true)],
     [(68409,false)],
     [(68412,false),(60592,true)],
     [(68414,true),(60751,false),(62266,false)],
     [(68414,false),(68409,true),(68412,true),(60945,true)],
     [(68666,false),(60945,true)],
     [(68667,false)],
     [(60952,false),(68666,true),(68667,true)],
     [(68669,false),(60945,true)],
     [(68670,false)],
     [(68671,false),(60946,true)],
     [(68672,false)],
     [(60604,false),(68669,true),(68672,true),(60960,true)],
     [(60960,false),(60604,true),(68670,true),(68671,true)],
     [(68682,false),(60945,true)],
     [(68683,false)],
     [(60968,false),(68682,true),(68683,true)],
     [(68686,false),(60945,true)],
     [(68687,false)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace1355

-- cert36 section SumBatch1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-1355 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
open Maths.Counterexample
open MinorDictionary1355 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts1355 (db)
open ProductTrace1355 (selector remaining)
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
  4389 ≤ q.core ∧ q.core ≤ 6233 ∧ q.index < 609 ∧
    selector (q.core - 4389) = 1236 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 4389 ≤ n ∧ n ≤ 6233 ∧ selector (n - 4389) = 1236 + k ∧
    ProductTrace1355.row (n - 4389) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace1355.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 609))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts1355.truth base B r) ProductTrace1355.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts1355.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts1355.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumOrder1355
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1355

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 1 ++ (List.range' 1 1 ++ List.range' 2 1)) ++ (List.range' 3 1 ++ (List.range' 4 4 ++ List.range' 8 1))) ++ ((List.range' 9 1 ++ (List.range' 10 1 ++ List.range' 11 1)) ++ (List.range' 12 1 ++ (List.range' 13 2 ++ List.range' 15 1)))) ++ (((List.range' 16 1 ++ (List.range' 17 3 ++ List.range' 20 6)) ++ (List.range' 26 1 ++ (List.range' 27 4 ++ List.range' 31 1))) ++ ((List.range' 32 2 ++ (List.range' 34 1 ++ List.range' 35 2)) ++ (List.range' 37 1 ++ (List.range' 38 1 ++ List.range' 39 1)))))

def packet1 : List Nat :=
  ((((List.range' 40 1 ++ (List.range' 41 2 ++ List.range' 43 1)) ++ (List.range' 44 1 ++ (List.range' 45 1 ++ List.range' 46 1))) ++ ((List.range' 47 1 ++ (List.range' 48 1 ++ List.range' 49 2)) ++ (List.range' 51 2 ++ (List.range' 53 2 ++ List.range' 55 1)))) ++ (((List.range' 56 1 ++ (List.range' 57 1 ++ List.range' 58 1)) ++ (List.range' 59 1 ++ (List.range' 60 1 ++ List.range' 61 1))) ++ ((List.range' 62 1 ++ (List.range' 63 1 ++ List.range' 64 1)) ++ (List.range' 65 1 ++ (List.range' 66 1 ++ List.range' 67 1)))))

def packet2 : List Nat :=
  ((((List.range' 68 1 ++ (List.range' 69 2 ++ List.range' 71 1)) ++ (List.range' 72 1 ++ (List.range' 73 1 ++ List.range' 74 2))) ++ ((List.range' 76 1 ++ (List.range' 77 1 ++ List.range' 78 10)) ++ (List.range' 88 5 ++ (List.range' 93 5 ++ List.range' 98 3)))) ++ (((List.range' 101 23 ++ (List.range' 124 5 ++ List.range' 129 1)) ++ (List.range' 130 3 ++ (List.range' 133 3 ++ List.range' 136 1))) ++ ((List.range' 137 39 ++ (List.range' 176 4 ++ List.range' 180 5)) ++ (List.range' 185 4 ++ (List.range' 189 4 ++ List.range' 193 6)))))

def packet3 : List Nat :=
  ((((List.range' 199 1 ++ (List.range' 200 1 ++ List.range' 201 4)) ++ (List.range' 205 2 ++ (List.range' 207 1 ++ List.range' 208 4))) ++ ((List.range' 212 3 ++ (List.range' 215 2 ++ List.range' 217 4)) ++ (List.range' 221 4 ++ (List.range' 225 1 ++ List.range' 226 6)))) ++ (((List.range' 232 1 ++ (List.range' 233 1 ++ List.range' 234 1)) ++ (List.range' 235 2 ++ (List.range' 237 16 ++ List.range' 253 3))) ++ ((List.range' 256 3 ++ (List.range' 259 5 ++ List.range' 264 2)) ++ (List.range' 266 5 ++ (List.range' 271 4 ++ List.range' 275 2)))))

def packet4 : List Nat :=
  ((((List.range' 277 2 ++ (List.range' 279 2 ++ List.range' 281 3)) ++ (List.range' 284 1 ++ (List.range' 285 3 ++ List.range' 288 2))) ++ ((List.range' 290 1 ++ (List.range' 291 17 ++ List.range' 308 27)) ++ (List.range' 335 3 ++ (List.range' 338 6 ++ List.range' 344 3)))) ++ (((List.range' 347 3 ++ (List.range' 350 7 ++ List.range' 357 3)) ++ (List.range' 360 2 ++ (List.range' 362 5 ++ List.range' 367 2))) ++ ((List.range' 369 6 ++ (List.range' 375 2 ++ List.range' 377 1)) ++ (List.range' 378 1 ++ (List.range' 379 1 ++ List.range' 380 2)))))

def packet5 : List Nat :=
  ((((List.range' 382 2 ++ (List.range' 384 3 ++ List.range' 387 2)) ++ (List.range' 389 3 ++ (List.range' 392 6 ++ List.range' 398 4))) ++ ((List.range' 402 2 ++ (List.range' 404 1 ++ List.range' 405 1)) ++ (List.range' 406 3 ++ (List.range' 409 12 ++ List.range' 421 5)))) ++ (((List.range' 426 1 ++ (List.range' 427 1 ++ List.range' 428 1)) ++ (List.range' 429 2 ++ (List.range' 431 6 ++ List.range' 437 1))) ++ ((List.range' 438 1 ++ (List.range' 439 2 ++ List.range' 441 5)) ++ (List.range' 446 7 ++ (List.range' 453 1 ++ List.range' 454 1)))))

def packet6 : List Nat :=
  ((((List.range' 455 1 ++ (List.range' 456 1 ++ List.range' 457 1)) ++ (List.range' 458 1 ++ (List.range' 459 5 ++ List.range' 464 4))) ++ ((List.range' 468 5 ++ (List.range' 473 1 ++ List.range' 474 5)) ++ (List.range' 479 2 ++ (List.range' 481 6 ++ List.range' 487 2)))) ++ (((List.range' 489 1 ++ (List.range' 490 2 ++ List.range' 492 7)) ++ (List.range' 499 2 ++ (List.range' 501 1 ++ List.range' 502 2))) ++ ((List.range' 504 1 ++ (List.range' 505 1 ++ List.range' 506 4)) ++ (List.range' 510 1 ++ (List.range' 511 1 ++ List.range' 512 2)))))

def packet7 : List Nat :=
  ((((List.range' 514 1 ++ (List.range' 515 2 ++ List.range' 517 3)) ++ (List.range' 520 3 ++ (List.range' 523 6 ++ List.range' 529 1))) ++ ((List.range' 530 1 ++ (List.range' 531 5 ++ List.range' 536 6)) ++ (List.range' 542 1 ++ (List.range' 543 2 ++ List.range' 545 1)))) ++ (((List.range' 546 1 ++ (List.range' 547 1 ++ List.range' 548 1)) ++ (List.range' 549 1 ++ (List.range' 550 1 ++ List.range' 551 3))) ++ ((List.range' 554 6 ++ (List.range' 560 1 ++ List.range' 561 1)) ++ (List.range' 562 1 ++ (List.range' 563 4 ++ List.range' 567 4)))))

def packet8 : List Nat :=
  ((((List.range' 571 1 ++ List.range' 572 4) ++ (List.range' 576 7 ++ List.range' 583 1)) ++ ((List.range' 584 2 ++ List.range' 586 1) ++ (List.range' 587 6 ++ List.range' 593 5))) ++ (((List.range' 598 1 ++ List.range' 599 1) ++ (List.range' 600 1 ++ List.range' 601 1)) ++ ((List.range' 602 1 ++ List.range' 603 1) ++ (List.range' 604 3 ++ List.range' 607 2))))

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ packet3)) ++ ((packet4 ++ packet5) ++ (packet6 ++ (packet7 ++ packet8))))

theorem partition : ordered = List.range 609 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumColumns1355
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch1355

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,5,4]⟩,⟨62224,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62324,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62229,![0,1,2,3,5,4]⟩,⟨62225,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62434,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62230,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62435,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨62227,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62325,![0,5,1,2,3,4]⟩,⟨62266,![0,1,5,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62436,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumPilot1355
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1355

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,3,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60506,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,2,3,4,5]⟩,⟨62233,![0,1,2,3,4,5]⟩,⟨62234,![0,1,2,3,4,5]⟩,⟨62235,![0,1,2,3,4,5]⟩,⟨62236,![0,1,2,3,4,5]⟩,⟨60505,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 4,[⟨0,4389,4,false,false,62223⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 1) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62280,![0,1,2,3,4,5]⟩,⟨60612,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60611,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 5,[⟨1,4390,2,true,false,62266⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 1 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def groups70 : List Group :=
  [⟨.face 0,[⟨189,4892,2,false,false,3⟩]⟩,
   ⟨.face 1,[⟨190,4893,2,false,false,9⟩]⟩,
   ⟨.face 17,[⟨191,4894,2,false,false,105⟩]⟩,
   ⟨.face 59,[⟨192,4897,2,false,false,357⟩]⟩]

theorem match70 : passed cols frame1 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 189 4) :=
  (batch columns_checked frame1_checked match70).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60592,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60605,![0,1,2,3,5,4]⟩,⟨60607,![0,1,2,3,5,4]⟩,⟨60609,![0,1,2,3,5,4]⟩,⟨60611,![0,1,2,3,5,4]⟩,⟨60613,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60591,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60606,![0,1,2,3,5,4]⟩,⟨60608,![0,1,2,3,5,4]⟩,⟨60610,![0,1,2,3,5,4]⟩,⟨60612,![0,1,2,3,5,4]⟩,⟨60614,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 4,[⟨2,4391,6,false,false,60611⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 2 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60622,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,4,5]⟩,⟨60621,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 5,[⟨3,4393,2,false,true,63656⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 3 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62223,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,3,4,5]⟩,⟨62227,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62224,![0,1,2,3,4,5]⟩,⟨62225,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 1,[⟨78,4628,6,true,true,60501⟩]⟩,
   ⟨.face 2,[⟨79,4631,5,true,false,402⟩]⟩,
   ⟨.face 4,[⟨80,4634,6,true,true,60501⟩]⟩,
   ⟨.face 16,[⟨81,4637,6,true,true,60501⟩]⟩,
   ⟨.face 17,[⟨82,4642,6,true,true,60501⟩]⟩,
   ⟨.face 24,[⟨83,4647,6,true,true,60501⟩]⟩,
   ⟨.face 26,[⟨84,4654,6,true,true,60501⟩]⟩,
   ⟨.face 34,[⟨85,4657,5,false,false,18⟩]⟩,
   ⟨.face 36,[⟨86,4660,5,false,false,30⟩,⟨87,4661,6,false,false,60502⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 78 10) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover70, ``cover2, ``cover3, ``cover56] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumStress1355
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1355

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame66 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,2,3,4,5]⟩,⟨60591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 1,[⟨137,4784,2,true,true,9⟩,⟨138,4785,6,false,false,60592⟩]⟩,
   ⟨.face 2,[⟨139,4786,2,true,true,15⟩,⟨140,4787,6,false,false,60592⟩]⟩,
   ⟨.face 3,[⟨141,4788,2,true,true,21⟩,⟨142,4789,6,false,false,60592⟩]⟩,
   ⟨.face 8,[⟨143,4790,2,true,true,51⟩]⟩,
   ⟨.face 9,[⟨144,4791,2,true,true,57⟩]⟩,
   ⟨.face 10,[⟨145,4792,2,true,true,63⟩]⟩,
   ⟨.face 11,[⟨146,4793,2,true,true,69⟩]⟩,
   ⟨.face 16,[⟨147,4794,2,true,true,99⟩,⟨148,4795,6,false,false,60592⟩]⟩,
   ⟨.face 17,[⟨149,4796,2,true,true,105⟩,⟨150,4797,6,false,false,60592⟩]⟩,
   ⟨.face 18,[⟨151,4798,2,true,true,111⟩,⟨152,4799,6,false,false,60592⟩]⟩,
   ⟨.face 19,[⟨153,4800,2,true,true,117⟩,⟨154,4801,6,false,false,60592⟩]⟩,
   ⟨.face 24,[⟨155,4802,2,true,true,147⟩,⟨156,4803,6,false,false,60592⟩]⟩,
   ⟨.face 25,[⟨157,4804,2,true,true,153⟩,⟨158,4805,6,false,false,60592⟩]⟩,
   ⟨.face 26,[⟨159,4806,2,true,true,159⟩,⟨160,4807,6,false,false,60592⟩]⟩,
   ⟨.face 27,[⟨161,4808,2,true,true,165⟩,⟨162,4809,6,false,false,60592⟩]⟩,
   ⟨.face 34,[⟨163,4812,6,false,false,60592⟩]⟩,
   ⟨.face 35,[⟨164,4815,6,false,false,60592⟩]⟩,
   ⟨.face 39,[⟨165,4818,2,true,true,213⟩]⟩,
   ⟨.face 49,[⟨166,4821,2,true,true,297⟩]⟩,
   ⟨.face 51,[⟨167,4826,2,true,true,309⟩,⟨168,4827,6,false,false,60592⟩]⟩,
   ⟨.face 54,[⟨169,4830,2,true,true,303⟩]⟩,
   ⟨.face 55,[⟨170,4833,2,true,true,309⟩]⟩,
   ⟨.face 56,[⟨171,4836,2,true,true,339⟩]⟩,
   ⟨.face 58,[⟨172,4841,2,true,true,351⟩,⟨173,4842,6,false,false,60592⟩]⟩,
   ⟨.face 59,[⟨174,4845,2,true,true,357⟩]⟩,
   ⟨.face 62,[⟨175,4848,2,true,true,351⟩]⟩]

theorem match66 : passed cols frame66 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 137 39) :=
  (batch columns_checked frame66_checked match66).transport (by decide +kernel)

def frame201 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61935,![1,2,3,4,5,0]⟩,⟨62089,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,2,3,4,5]⟩]
        else ![⟨62433,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61936,![1,2,3,4,5,0]⟩,⟨62090,![1,2,3,4,5,0]⟩,⟨62666,![1,2,3,4,5,0]⟩,⟨62670,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62219,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame201_checked : validFrame frame201 = true := by decide +kernel

def groups207 : List Group :=
  [⟨.face 45,[⟨607,6230,6,true,true,62219⟩]⟩,
   ⟨.face 60,[⟨608,6233,6,true,true,62219⟩]⟩]

theorem match207 : passed cols frame201 groups207 = true := by decide +kernel

theorem cover207 : Covers (List.range' 607 2) :=
  (batch columns_checked frame201_checked match207).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover66, ``cover207] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumPacked1355_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1355

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60523,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60604,![0,1,2,4,5,3]⟩,⟨60614,![0,1,2,4,5,3]⟩,⟨60624,![0,1,2,4,5,3]⟩,⟨60634,![0,1,2,4,5,3]⟩,⟨60642,![0,1,2,4,5,3]⟩,⟨60648,![0,1,2,4,5,3]⟩,⟨60650,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60524,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60603,![0,1,2,4,5,3]⟩,⟨60613,![0,1,2,4,5,3]⟩,⟨60623,![0,1,2,4,5,3]⟩,⟨60633,![0,1,2,4,5,3]⟩,⟨60641,![0,1,2,4,5,3]⟩,⟨60647,![0,1,2,4,5,3]⟩,⟨60649,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 0,[⟨4,4396,6,true,true,60623⟩]⟩,
   ⟨.column 4,[⟨5,4399,4,true,true,60604⟩,⟨6,4400,6,true,true,60649⟩]⟩,
   ⟨.column 5,[⟨7,4405,5,false,false,60613⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 4 4) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,4,5]⟩,⟨60653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 5,[⟨8,4406,2,false,true,62266⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 8 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60702,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,3,4,5]⟩,⟨60701,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 5,[⟨9,4407,2,false,true,62266⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 9 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def groups81 : List Group :=
  [⟨.face 0,[⟨221,4998,2,true,true,3⟩]⟩,
   ⟨.face 1,[⟨222,4999,2,true,true,9⟩]⟩,
   ⟨.face 16,[⟨223,5000,2,true,true,99⟩]⟩,
   ⟨.face 17,[⟨224,5001,2,true,true,105⟩]⟩]

theorem match81 : passed cols frame6 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 221 4) :=
  (batch columns_checked frame6_checked match81).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,2,3,4,5]⟩,⟨60722,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60721,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 5,[⟨10,4410,6,false,false,62321⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 10 1) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62263,![0,1,3,4,5,2]⟩,⟨62287,![0,1,3,4,5,2]⟩,⟨62299,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,2,4,5,3]⟩,⟨62320,![0,1,2,4,5,3]⟩,⟨62321,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60726,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60725,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 3,[⟨11,4413,3,true,true,62287⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 11 1) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60587,![0,1,3,4,5,2]⟩,⟨60647,![0,1,3,4,5,2]⟩,⟨60683,![0,1,3,4,5,2]⟩,⟨60703,![0,1,3,4,5,2]⟩,⟨60723,![0,1,3,4,5,2]⟩,⟨60739,![0,1,3,4,5,2]⟩,⟨60745,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60750,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60588,![0,1,3,4,5,2]⟩,⟨60648,![0,1,3,4,5,2]⟩,⟨60684,![0,1,3,4,5,2]⟩,⟨60704,![0,1,3,4,5,2]⟩,⟨60724,![0,1,3,4,5,2]⟩,⟨60740,![0,1,3,4,5,2]⟩,⟨60746,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60749,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 0,[⟨12,4416,6,true,true,60724⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 12 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60589,![0,1,3,4,5,2]⟩,⟨60649,![0,1,3,4,5,2]⟩,⟨60685,![0,1,3,4,5,2]⟩,⟨60705,![0,1,3,4,5,2]⟩,⟨60725,![0,1,3,4,5,2]⟩,⟨60741,![0,1,3,4,5,2]⟩,⟨60747,![0,1,3,4,5,2]⟩,⟨60749,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60590,![0,1,3,4,5,2]⟩,⟨60650,![0,1,3,4,5,2]⟩,⟨60686,![0,1,3,4,5,2]⟩,⟨60706,![0,1,3,4,5,2]⟩,⟨60726,![0,1,3,4,5,2]⟩,⟨60742,![0,1,3,4,5,2]⟩,⟨60748,![0,1,3,4,5,2]⟩,⟨60750,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 0,[⟨13,4419,6,false,false,60725⟩]⟩,
   ⟨.column 3,[⟨14,4424,3,false,false,60650⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 13 2) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,2,4,9,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60534,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60761,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60828,![0,1,2,4,5,3]⟩,⟨60838,![0,1,2,4,5,3]⟩,⟨60846,![0,1,2,4,5,3]⟩,⟨60854,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60861,![0,1,2,3,5,4]⟩,⟨60863,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60533,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60762,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60827,![0,1,2,4,5,3]⟩,⟨60837,![0,1,2,4,5,3]⟩,⟨60845,![0,1,2,4,5,3]⟩,⟨60853,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60862,![0,1,2,3,5,4]⟩,⟨60864,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 1,[⟨15,4427,1,true,true,60534⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 15 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,3,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62324,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,3,4,5]⟩,⟨60943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 5,[⟨16,4430,1,false,true,62325⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 16 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def groups103 : List Group :=
  [⟨.face 5,[⟨291,5201,1,true,true,32⟩,⟨292,5202,6,false,false,60944⟩]⟩,
   ⟨.face 13,[⟨293,5203,1,true,true,80⟩,⟨294,5204,6,false,false,60944⟩]⟩,
   ⟨.face 20,[⟨295,5205,1,true,true,122⟩,⟨296,5206,6,false,false,60944⟩]⟩,
   ⟨.face 21,[⟨297,5207,1,true,true,128⟩,⟨298,5208,6,false,false,60944⟩]⟩,
   ⟨.face 28,[⟨299,5209,6,false,false,60944⟩]⟩,
   ⟨.face 29,[⟨300,5210,6,false,false,60944⟩]⟩,
   ⟨.face 39,[⟨301,5213,1,true,true,224⟩]⟩,
   ⟨.face 45,[⟨302,5216,6,false,false,60944⟩]⟩,
   ⟨.face 47,[⟨303,5219,6,false,false,60944⟩]⟩,
   ⟨.face 54,[⟨304,5222,1,true,true,314⟩]⟩,
   ⟨.face 55,[⟨305,5225,1,true,true,320⟩]⟩,
   ⟨.face 60,[⟨306,5228,6,false,false,60944⟩]⟩,
   ⟨.face 61,[⟨307,5231,1,true,true,368⟩]⟩]

theorem match103 : passed cols frame12 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 291 17) :=
  (batch columns_checked frame12_checked match103).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,3,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60592,![0,2,3,4,5,1]⟩,⟨60752,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60941,![0,1,2,3,5,4]⟩,⟨60943,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60945,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60591,![0,2,3,4,5,1]⟩,⟨60751,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60942,![0,1,2,3,5,4]⟩,⟨60944,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60946,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 1,[⟨17,4431,6,false,false,60941⟩]⟩,
   ⟨.column 2,[⟨18,4434,6,true,true,60944⟩]⟩,
   ⟨.column 5,[⟨19,4438,2,true,false,68414⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 17 3) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,3,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60604,![0,2,3,4,5,1]⟩,⟨60766,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60946,![0,1,2,4,5,3]⟩,⟨60952,![0,1,2,4,5,3]⟩,⟨60960,![0,1,2,4,5,3]⟩,⟨60966,![0,1,2,4,5,3]⟩,⟨60968,![0,1,2,4,5,3]⟩,⟨60970,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60603,![0,2,3,4,5,1]⟩,⟨60765,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨60945,![0,1,2,4,5,3]⟩,⟨60951,![0,1,2,4,5,3]⟩,⟨60959,![0,1,2,4,5,3]⟩,⟨60965,![0,1,2,4,5,3]⟩,⟨60967,![0,1,2,4,5,3]⟩,⟨60969,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 0,[⟨20,4441,6,false,false,60952⟩]⟩,
   ⟨.column 1,[⟨21,4446,1,true,true,60604⟩,⟨22,4447,6,false,false,60960⟩]⟩,
   ⟨.column 3,[⟨23,4450,6,false,false,60968⟩]⟩,
   ⟨.column 4,[⟨24,4453,6,false,false,60970⟩]⟩,
   ⟨.column 5,[⟨25,4457,2,true,false,68694⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 20 6) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62399,![0,1,2,3,4,5]⟩,⟨60976,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60975,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 5,[⟨26,4458,2,true,false,62266⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 26 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,3,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60614,![0,2,3,4,5,1]⟩,⟨60778,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60945,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60978,![0,1,2,4,5,3]⟩,⟨60984,![0,1,2,4,5,3]⟩,⟨60986,![0,1,2,4,5,3]⟩,⟨60988,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60613,![0,2,3,4,5,1]⟩,⟨60777,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60946,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60977,![0,1,2,4,5,3]⟩,⟨60983,![0,1,2,4,5,3]⟩,⟨60985,![0,1,2,4,5,3]⟩,⟨60987,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 3,[⟨27,4461,6,false,false,60986⟩]⟩,
   ⟨.column 4,[⟨28,4462,4,false,false,60946⟩,⟨29,4463,4,true,true,60945⟩,⟨30,4464,6,false,false,60988⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 27 4) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62350,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62408,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61006,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62287,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61005,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 1,[⟨31,4465,6,true,true,62406⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 31 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,3,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60650,![0,2,3,4,5,1]⟩,⟨60822,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60969,![0,1,3,4,5,2]⟩,⟨60987,![0,1,3,4,5,2]⟩,⟨61005,![0,1,3,4,5,2]⟩,⟨61021,![0,1,3,4,5,2]⟩,⟨61029,![0,1,3,4,5,2]⟩,⟨61031,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60649,![0,2,3,4,5,1]⟩,⟨60821,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60970,![0,1,3,4,5,2]⟩,⟨60988,![0,1,3,4,5,2]⟩,⟨61006,![0,1,3,4,5,2]⟩,⟨61022,![0,1,3,4,5,2]⟩,⟨61030,![0,1,3,4,5,2]⟩,⟨61032,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 0,[⟨32,4468,6,false,false,61005⟩]⟩,
   ⟨.column 1,[⟨33,4473,1,true,true,60650⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 32 2) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,4,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60658,![0,2,3,4,5,1]⟩,⟨60832,![0,2,3,4,5,1]⟩,⟨60946,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61040,![0,1,2,4,5,3]⟩,⟨61046,![0,1,2,4,5,3]⟩,⟨61048,![0,1,2,4,5,3]⟩,⟨61050,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60657,![0,2,3,4,5,1]⟩,⟨60831,![0,2,3,4,5,1]⟩,⟨60945,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61039,![0,1,2,4,5,3]⟩,⟨61045,![0,1,2,4,5,3]⟩,⟨61047,![0,1,2,4,5,3]⟩,⟨61049,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 3,[⟨34,4474,6,true,true,61047⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 34 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,4,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60684,![0,2,3,4,5,1]⟩,⟨60864,![0,2,3,4,5,1]⟩,⟨60968,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61047,![0,1,3,4,5,2]⟩,⟨61065,![0,1,3,4,5,2]⟩,⟨61077,![0,1,3,4,5,2]⟩,⟨61083,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61088,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60683,![0,2,3,4,5,1]⟩,⟨60863,![0,2,3,4,5,1]⟩,⟨60967,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61048,![0,1,3,4,5,2]⟩,⟨61066,![0,1,3,4,5,2]⟩,⟨61078,![0,1,3,4,5,2]⟩,⟨61084,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61087,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 1,[⟨35,4477,1,false,false,60683⟩]⟩,
   ⟨.column 4,[⟨36,4482,6,true,true,61087⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 35 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62375,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61102,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,3,4,5]⟩,⟨61101,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 5,[⟨37,4485,1,false,true,62325⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 37 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def groups124 : List Group :=
  [⟨.face 5,[⟨392,5516,1,true,true,32⟩,⟨393,5517,6,false,false,61102⟩]⟩,
   ⟨.face 21,[⟨394,5518,1,true,true,128⟩]⟩,
   ⟨.face 29,[⟨395,5519,6,false,false,61102⟩]⟩,
   ⟨.face 44,[⟨396,5522,6,false,false,61102⟩]⟩,
   ⟨.face 52,[⟨397,5525,6,false,false,61102⟩]⟩]

theorem match124 : passed cols frame21 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 392 6) :=
  (batch columns_checked frame21_checked match124).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,5,9,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60702,![0,2,3,4,5,1]⟩,⟨60886,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61095,![0,1,3,4,5,2]⟩,⟨61101,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61107,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60701,![0,2,3,4,5,1]⟩,⟨60885,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61096,![0,1,3,4,5,2]⟩,⟨61102,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61108,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 2,[⟨38,4488,6,true,true,61102⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 38 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,5,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60704,![0,2,3,4,5,1]⟩,⟨60888,![0,2,3,4,5,1]⟩,⟨60986,![0,2,3,4,5,1]⟩,⟨61048,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61097,![0,1,3,4,5,2]⟩,⟨61103,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61108,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60703,![0,2,3,4,5,1]⟩,⟨60887,![0,2,3,4,5,1]⟩,⟨60985,![0,2,3,4,5,1]⟩,⟨61047,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61098,![0,1,3,4,5,2]⟩,⟨61104,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61107,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 4,[⟨39,4491,6,true,true,61107⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 39 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![0,9,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60750,![0,2,3,4,5,1]⟩,⟨60940,![0,2,3,4,5,1]⟩,⟨61032,![0,2,3,4,5,1]⟩,⟨61088,![0,2,3,4,5,1]⟩,⟨61108,![0,2,3,4,5,1]⟩,⟨61128,![0,2,3,4,5,1]⟩,⟨61136,![0,2,3,4,5,1]⟩,⟨61138,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60749,![0,2,3,4,5,1]⟩,⟨60939,![0,2,3,4,5,1]⟩,⟨61031,![0,2,3,4,5,1]⟩,⟨61087,![0,2,3,4,5,1]⟩,⟨61107,![0,2,3,4,5,1]⟩,⟨61127,![0,2,3,4,5,1]⟩,⟨61135,![0,2,3,4,5,1]⟩,⟨61137,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 1,[⟨40,4496,1,true,true,60750⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 40 1) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,2,3,5,12],
   fun i b => (if b then ![⟨60503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61159,![0,1,2,3,5,4]⟩,⟨61161,![0,1,2,3,5,4]⟩,⟨61163,![0,1,2,3,5,4]⟩,⟨61167,![0,1,2,3,5,4]⟩,⟨61169,![0,1,2,3,5,4]⟩,⟨61171,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61139,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61160,![0,1,2,3,5,4]⟩,⟨61162,![0,1,2,3,5,4]⟩,⟨61164,![0,1,2,3,5,4]⟩,⟨61168,![0,1,2,3,5,4]⟩,⟨61170,![0,1,2,3,5,4]⟩,⟨61172,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨41,4497,0,false,false,60504⟩]⟩,
   ⟨.column 5,[⟨42,4502,6,false,false,61171⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 41 2) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,3,11,12],
   fun i b => (if b then ![⟨60523,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61158,![0,1,2,4,5,3]⟩,⟨61172,![0,1,2,4,5,3]⟩,⟨61190,![0,1,2,4,5,3]⟩,⟨61210,![0,1,2,4,5,3]⟩,⟨61222,![0,1,2,4,5,3]⟩,⟨61228,![0,1,2,4,5,3]⟩,⟨61230,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60524,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61157,![0,1,2,4,5,3]⟩,⟨61171,![0,1,2,4,5,3]⟩,⟨61189,![0,1,2,4,5,3]⟩,⟨61209,![0,1,2,4,5,3]⟩,⟨61221,![0,1,2,4,5,3]⟩,⟨61227,![0,1,2,4,5,3]⟩,⟨61229,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 0,[⟨43,4505,0,false,false,60524⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 43 1) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,5,10,12],
   fun i b => (if b then ![⟨60545,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61169,![0,1,3,4,5,2]⟩,⟨61235,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61276,![0,1,2,4,5,3]⟩,⟨61282,![0,1,2,4,5,3]⟩,⟨61288,![0,1,2,4,5,3]⟩,⟨61292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61295,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60546,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61170,![0,1,3,4,5,2]⟩,⟨61236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61275,![0,1,2,4,5,3]⟩,⟨61281,![0,1,2,4,5,3]⟩,⟨61287,![0,1,2,4,5,3]⟩,⟨61291,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61296,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨44,4506,0,false,false,60546⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 44 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,2,10,11,12],
   fun i b => (if b then ![⟨60589,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61229,![0,1,3,4,5,2]⟩,⟨61267,![0,1,3,4,5,2]⟩,⟨61295,![0,1,3,4,5,2]⟩,⟨61327,![0,1,3,4,5,2]⟩,⟨61347,![0,1,3,4,5,2]⟩,⟨61355,![0,1,3,4,5,2]⟩,⟨61357,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60590,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61230,![0,1,3,4,5,2]⟩,⟨61268,![0,1,3,4,5,2]⟩,⟨61296,![0,1,3,4,5,2]⟩,⟨61328,![0,1,3,4,5,2]⟩,⟨61348,![0,1,3,4,5,2]⟩,⟨61356,![0,1,3,4,5,2]⟩,⟨61358,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 0,[⟨45,4509,0,true,true,60589⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 45 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,3,4,5,12],
   fun i b => (if b then ![⟨60591,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61140,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61359,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61361,![0,1,2,3,5,4]⟩,⟨61363,![0,1,2,3,5,4]⟩,⟨61365,![0,1,2,3,5,4]⟩,⟨61367,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60592,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61139,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61360,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61362,![0,1,2,3,5,4]⟩,⟨61364,![0,1,2,3,5,4]⟩,⟨61366,![0,1,2,3,5,4]⟩,⟨61368,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 0,[⟨46,4510,6,true,true,61360⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 46 1) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,3,4,11,12],
   fun i b => (if b then ![⟨60603,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61158,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61368,![0,1,2,4,5,3]⟩,⟨61378,![0,1,2,4,5,3]⟩,⟨61386,![0,1,2,4,5,3]⟩,⟨61398,![0,1,2,4,5,3]⟩,⟨61404,![0,1,2,4,5,3]⟩,⟨61406,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60604,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61157,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61367,![0,1,2,4,5,3]⟩,⟨61377,![0,1,2,4,5,3]⟩,⟨61385,![0,1,2,4,5,3]⟩,⟨61397,![0,1,2,4,5,3]⟩,⟨61403,![0,1,2,4,5,3]⟩,⟨61405,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 4,[⟨47,4515,6,false,false,61406⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 47 1) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62455,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61425,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61430,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62519,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61426,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62524,![0,1,2,3,4,5]⟩,⟨61429,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 5,[⟨48,4520,0,false,false,62436⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 48 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def groups153 : List Group :=
  [⟨.face 22,[⟨479,5803,6,true,true,61429⟩]⟩,
   ⟨.face 53,[⟨480,5806,0,false,false,313⟩]⟩]

theorem match153 : passed cols frame31 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 479 2) :=
  (batch columns_checked frame31_checked match153).transport (by decide +kernel)

def frame32 : Frame :=
  ⟨![1,3,5,11,12],
   fun i b => (if b then ![⟨60613,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61172,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61367,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61416,![0,1,2,4,5,3]⟩,⟨61424,![0,1,2,4,5,3]⟩,⟨61432,![0,1,2,4,5,3]⟩,⟨61438,![0,1,2,4,5,3]⟩,⟨61440,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60614,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61171,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61368,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61415,![0,1,2,4,5,3]⟩,⟨61423,![0,1,2,4,5,3]⟩,⟨61431,![0,1,2,4,5,3]⟩,⟨61437,![0,1,2,4,5,3]⟩,⟨61439,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 0,[⟨49,4521,6,true,true,61415⟩]⟩,
   ⟨.column 4,[⟨50,4524,6,false,false,61440⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 49 2) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,3,6,11,12],
   fun i b => (if b then ![⟨60623,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61190,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61377,![0,1,3,4,5,2]⟩,⟨61415,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61450,![0,1,2,4,5,3]⟩,⟨61458,![0,1,2,4,5,3]⟩,⟨61464,![0,1,2,4,5,3]⟩,⟨61466,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60624,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61189,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61378,![0,1,3,4,5,2]⟩,⟨61416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61449,![0,1,2,4,5,3]⟩,⟨61457,![0,1,2,4,5,3]⟩,⟨61463,![0,1,2,4,5,3]⟩,⟨61465,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 4,[⟨51,4529,4,true,true,61377⟩,⟨52,4530,6,true,true,61465⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 51 2) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61218,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61393,![0,1,3,4,5,2]⟩,⟨62524,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61473,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61488,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61494,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61217,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61394,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61474,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61487,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61493,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 1,[⟨53,4535,6,true,true,61474⟩]⟩,
   ⟨.column 2,[⟨54,4540,2,true,true,61218⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 53 2) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def groups159 : List Group :=
  [⟨.face 48,[⟨499,5888,0,false,false,289⟩]⟩,
   ⟨.face 55,[⟨500,5891,6,true,true,61493⟩]⟩]

theorem match159 : passed cols frame34 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 499 2) :=
  (batch columns_checked frame34_checked match159).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![1,3,8,11,12],
   fun i b => (if b then ![⟨60641,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61222,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61397,![0,1,3,4,5,2]⟩,⟨61431,![0,1,3,4,5,2]⟩,⟨61457,![0,1,3,4,5,2]⟩,⟨61477,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61492,![0,1,2,4,5,3]⟩,⟨61494,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60642,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61221,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61398,![0,1,3,4,5,2]⟩,⟨61432,![0,1,3,4,5,2]⟩,⟨61458,![0,1,3,4,5,2]⟩,⟨61478,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61491,![0,1,2,4,5,3]⟩,⟨61493,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 0,[⟨55,4543,0,true,true,60641⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 55 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,3,10,11,12],
   fun i b => (if b then ![⟨60649,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61230,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61405,![0,1,3,4,5,2]⟩,⟨61439,![0,1,3,4,5,2]⟩,⟨61465,![0,1,3,4,5,2]⟩,⟨61485,![0,1,3,4,5,2]⟩,⟨61493,![0,1,3,4,5,2]⟩,⟨61495,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60650,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61229,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61406,![0,1,3,4,5,2]⟩,⟨61440,![0,1,3,4,5,2]⟩,⟨61466,![0,1,3,4,5,2]⟩,⟨61486,![0,1,3,4,5,2]⟩,⟨61494,![0,1,3,4,5,2]⟩,⟨61496,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 2,[⟨56,4548,2,true,true,61230⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 56 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![1,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62531,![0,1,2,3,4,5]⟩,⟨61500,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61499,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 5,[⟨57,4549,2,true,false,62266⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 57 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover6, ``cover81, ``cover7, ``cover8, ``cover9, ``cover10, ``cover11, ``cover12, ``cover103, ``cover13, ``cover14, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover20, ``cover21, ``cover124, ``cover22, ``cover23, ``cover24, ``cover25, ``cover26, ``cover27, ``cover28, ``cover29, ``cover30, ``cover31, ``cover153, ``cover32, ``cover33, ``cover34, ``cover159, ``cover35, ``cover36, ``cover37] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame38 : Frame :=
  ⟨![1,4,10,11,12],
   fun i b => (if b then ![⟨60685,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61268,![0,2,3,4,5,1]⟩,⟨61406,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61515,![0,1,3,4,5,2]⟩,⟨61535,![0,1,3,4,5,2]⟩,⟨61547,![0,1,3,4,5,2]⟩,⟨61555,![0,1,3,4,5,2]⟩,⟨61557,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60686,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61267,![0,2,3,4,5,1]⟩,⟨61405,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61516,![0,1,3,4,5,2]⟩,⟨61536,![0,1,3,4,5,2]⟩,⟨61548,![0,1,3,4,5,2]⟩,⟨61556,![0,1,3,4,5,2]⟩,⟨61558,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 4,[⟨58,4555,3,false,true,79392⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 58 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![1,5,10,11,12],
   fun i b => (if b then ![⟨60705,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61296,![0,2,3,4,5,1]⟩,⟨61440,![0,2,3,4,5,1]⟩,⟨61516,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61577,![0,1,3,4,5,2]⟩,⟨61589,![0,1,3,4,5,2]⟩,⟨61595,![0,1,3,4,5,2]⟩,⟨61597,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60706,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61295,![0,2,3,4,5,1]⟩,⟨61439,![0,2,3,4,5,1]⟩,⟨61515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61578,![0,1,3,4,5,2]⟩,⟨61590,![0,1,3,4,5,2]⟩,⟨61596,![0,1,3,4,5,2]⟩,⟨61598,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 0,[⟨59,4556,6,true,true,61578⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 59 1) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![1,6,10,11,12],
   fun i b => (if b then ![⟨60725,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61328,![0,2,3,4,5,1]⟩,⟨61466,![0,2,3,4,5,1]⟩,⟨61536,![0,2,3,4,5,1]⟩,⟨61578,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61613,![0,1,3,4,5,2]⟩,⟨61619,![0,1,3,4,5,2]⟩,⟨61621,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60726,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61327,![0,2,3,4,5,1]⟩,⟨61465,![0,2,3,4,5,1]⟩,⟨61535,![0,2,3,4,5,1]⟩,⟨61577,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61614,![0,1,3,4,5,2]⟩,⟨61620,![0,1,3,4,5,2]⟩,⟨61622,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 4,[⟨60,4563,4,true,true,61536⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 60 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![1,8,10,11,12],
   fun i b => (if b then ![⟨60747,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61356,![0,2,3,4,5,1]⟩,⟨61494,![0,2,3,4,5,1]⟩,⟨61556,![0,2,3,4,5,1]⟩,⟨61596,![0,2,3,4,5,1]⟩,⟨61620,![0,2,3,4,5,1]⟩,⟨61630,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61633,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60748,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61355,![0,2,3,4,5,1]⟩,⟨61493,![0,2,3,4,5,1]⟩,⟨61555,![0,2,3,4,5,1]⟩,⟨61595,![0,2,3,4,5,1]⟩,⟨61619,![0,2,3,4,5,1]⟩,⟨61629,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61634,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 0,[⟨61,4566,0,true,true,60747⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 61 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![1,9,10,11,12],
   fun i b => (if b then ![⟨60749,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61358,![0,2,3,4,5,1]⟩,⟨61496,![0,2,3,4,5,1]⟩,⟨61558,![0,2,3,4,5,1]⟩,⟨61598,![0,2,3,4,5,1]⟩,⟨61622,![0,2,3,4,5,1]⟩,⟨61632,![0,2,3,4,5,1]⟩,⟨61634,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60750,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61357,![0,2,3,4,5,1]⟩,⟨61495,![0,2,3,4,5,1]⟩,⟨61557,![0,2,3,4,5,1]⟩,⟨61597,![0,2,3,4,5,1]⟩,⟨61621,![0,2,3,4,5,1]⟩,⟨61631,![0,2,3,4,5,1]⟩,⟨61633,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 0,[⟨62,4569,6,true,true,61621⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 62 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62565,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62590,![0,1,2,3,5,4]⟩,⟨61707,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62593,![0,1,2,3,4,5]⟩,⟨61712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62452,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61708,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 5,[⟨63,4574,0,true,true,62436⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 63 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![2,3,5,7,12],
   fun i b => (if b then ![⟨60767,![1,2,3,4,5,0]⟩,⟨61161,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61637,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61694,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61705,![0,1,2,3,5,4]⟩,⟨61709,![0,1,2,3,5,4]⟩,⟨61711,![0,1,2,3,5,4]⟩,⟨61713,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60768,![1,2,3,4,5,0]⟩,⟨61162,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61638,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61693,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61706,![0,1,2,3,5,4]⟩,⟨61710,![0,1,2,3,5,4]⟩,⟨61712,![0,1,2,3,5,4]⟩,⟨61714,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 0,[⟨64,4575,0,true,true,60767⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 64 1) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![2,3,7,11,12],
   fun i b => (if b then ![⟨60801,![1,2,3,4,5,0]⟩,⟨61209,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61671,![0,1,3,4,5,2]⟩,⟨61713,![0,1,3,4,5,2]⟩,⟨61745,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61778,![0,1,2,4,5,3]⟩,⟨61784,![0,1,2,4,5,3]⟩,⟨61786,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60802,![1,2,3,4,5,0]⟩,⟨61210,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61672,![0,1,3,4,5,2]⟩,⟨61714,![0,1,3,4,5,2]⟩,⟨61746,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61777,![0,1,2,4,5,3]⟩,⟨61783,![0,1,2,4,5,3]⟩,⟨61785,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 0,[⟨65,4578,0,false,false,60802⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 65 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![2,7,8,10,11],
   fun i b => (if b then ![⟨60919,![1,2,3,4,5,0]⟩,⟨61335,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61774,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62626,![0,2,3,4,5,1]⟩,⟨61924,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61946,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61952,![0,1,2,3,4,5]⟩]
        else ![⟨60920,![1,2,3,4,5,0]⟩,⟨61336,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61773,![0,2,3,4,5,1]⟩,⟨62617,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61923,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61945,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61951,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 4,[⟨66,4584,3,false,true,88836⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 66 1) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![2,7,10,11,12],
   fun i b => (if b then ![⟨60929,![1,2,3,4,5,0]⟩,⟨61347,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61786,![0,2,3,4,5,1]⟩,⟨61862,![0,2,3,4,5,1]⟩,⟨61908,![0,2,3,4,5,1]⟩,⟨61934,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61951,![0,1,3,4,5,2]⟩,⟨61953,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60930,![1,2,3,4,5,0]⟩,⟨61348,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61785,![0,2,3,4,5,1]⟩,⟨61861,![0,2,3,4,5,1]⟩,⟨61907,![0,2,3,4,5,1]⟩,⟨61933,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61952,![0,1,3,4,5,2]⟩,⟨61954,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.column 0,[⟨67,4587,0,false,false,60930⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 67 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![3,4,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61958,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62629,![0,1,2,3,4,5]⟩,⟨61957,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.column 5,[⟨68,4588,2,false,true,62266⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 68 1) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![3,4,6,11,12],
   fun i b => (if b then ![⟨60951,![1,2,3,4,5,0]⟩,⟨61377,![1,2,3,4,5,0]⟩,⟨61657,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61961,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61988,![0,1,2,4,5,3]⟩,⟨61994,![0,1,2,4,5,3]⟩,⟨61996,![0,1,2,4,5,3]⟩,⟨61998,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60952,![1,2,3,4,5,0]⟩,⟨61378,![1,2,3,4,5,0]⟩,⟨61658,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61962,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61987,![0,1,2,4,5,3]⟩,⟨61993,![0,1,2,4,5,3]⟩,⟨61995,![0,1,2,4,5,3]⟩,⟨61997,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.column 1,[⟨69,4591,1,true,true,61377⟩]⟩,
   ⟨.column 4,[⟨70,4596,6,false,false,61998⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 69 2) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![3,4,7,11,12],
   fun i b => (if b then ![⟨60959,![1,2,3,4,5,0]⟩,⟨61385,![1,2,3,4,5,0]⟩,⟨61671,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61969,![0,1,3,4,5,2]⟩,⟨61987,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62010,![0,1,2,4,5,3]⟩,⟨62016,![0,1,2,4,5,3]⟩,⟨62018,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60960,![1,2,3,4,5,0]⟩,⟨61386,![1,2,3,4,5,0]⟩,⟨61672,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61970,![0,1,3,4,5,2]⟩,⟨61988,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62009,![0,1,2,4,5,3]⟩,⟨62015,![0,1,2,4,5,3]⟩,⟨62017,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.column 0,[⟨71,4599,0,false,false,60960⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 71 1) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![3,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62519,![1,2,3,4,5,0]⟩,⟨62590,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62047,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62052,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62632,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62048,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62651,![0,1,2,3,4,5]⟩,⟨62051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.column 5,[⟨72,4606,0,false,false,62436⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 72 1) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![3,5,10,11,12],
   fun i b => (if b then ![⟨60987,![1,2,3,4,5,0]⟩,⟨61439,![1,2,3,4,5,0]⟩,⟨61733,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61980,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62045,![0,1,3,4,5,2]⟩,⟨62061,![0,1,3,4,5,2]⟩,⟨62069,![0,1,3,4,5,2]⟩,⟨62071,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60988,![1,2,3,4,5,0]⟩,⟨61440,![1,2,3,4,5,0]⟩,⟨61734,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61979,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62046,![0,1,3,4,5,2]⟩,⟨62062,![0,1,3,4,5,2]⟩,⟨62070,![0,1,3,4,5,2]⟩,⟨62072,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.column 0,[⟨73,4607,6,true,true,62046⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 73 1) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![3,6,10,11,12],
   fun i b => (if b then ![⟨61005,![1,2,3,4,5,0]⟩,⟨61465,![1,2,3,4,5,0]⟩,⟨61765,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61998,![0,2,3,4,5,1]⟩,⟨62046,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62087,![0,1,3,4,5,2]⟩,⟨62095,![0,1,3,4,5,2]⟩,⟨62097,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61006,![1,2,3,4,5,0]⟩,⟨61466,![1,2,3,4,5,0]⟩,⟨61766,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61997,![0,2,3,4,5,1]⟩,⟨62045,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62088,![0,1,3,4,5,2]⟩,⟨62096,![0,1,3,4,5,2]⟩,⟨62098,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.column 1,[⟨74,4612,1,false,false,61466⟩]⟩,
   ⟨.column 4,[⟨75,4617,4,true,true,61998⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 74 2) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![3,7,8,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61473,![1,2,3,4,5,0]⟩,⟨61773,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62006,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61474,![1,2,3,4,5,0]⟩,⟨61774,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62005,![0,2,3,4,5,1]⟩,⟨62651,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62099,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.column 1,[⟨76,4622,1,false,false,61474⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 76 1) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![4,6,9,11,12],
   fun i b => (if b then ![⟨61065,![1,2,3,4,5,0]⟩,⟨61533,![1,2,3,4,5,0]⟩,⟨61845,![1,2,3,4,5,0]⟩,⟨61995,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62126,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨62163,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62168,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61066,![1,2,3,4,5,0]⟩,⟨61534,![1,2,3,4,5,0]⟩,⟨61846,![1,2,3,4,5,0]⟩,⟨61996,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62125,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62158,![0,1,3,4,5,2]⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62167,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.column 1,[⟨77,4625,1,true,true,61533⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 77 1) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62228,![0,1,2,3,4,5]⟩,⟨62229,![0,1,2,3,4,5]⟩,⟨62230,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62231,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 1,[⟨88,4662,4,false,true,395⟩,⟨89,4663,6,false,false,60504⟩]⟩,
   ⟨.face 33,[⟨90,4666,6,false,false,60504⟩]⟩,
   ⟨.face 48,[⟨91,4669,6,false,false,60504⟩]⟩,
   ⟨.face 63,[⟨92,4678,4,true,true,287⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 88 5) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60522,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62227,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62238,![0,1,2,3,5,4]⟩,⟨62240,![0,1,2,3,5,4]⟩,⟨60518,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60521,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 0,[⟨93,4681,5,false,false,6⟩]⟩,
   ⟨.face 18,[⟨94,4684,6,true,true,60521⟩]⟩,
   ⟨.face 49,[⟨95,4687,6,true,true,60521⟩]⟩,
   ⟨.face 52,[⟨96,4690,5,false,false,126⟩]⟩,
   ⟨.face 54,[⟨97,4695,5,false,false,138⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 93 5) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

def frame59 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62236,![0,1,2,3,5,4]⟩,⟨60509,![0,1,2,3,5,4]⟩,⟨60513,![0,1,2,3,5,4]⟩,⟨62241,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60524,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60510,![0,1,2,3,5,4]⟩,⟨60514,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups59 : List Group :=
  [⟨.face 24,[⟨98,4700,4,true,true,53⟩]⟩,
   ⟨.face 49,[⟨99,4703,6,false,false,60524⟩]⟩,
   ⟨.face 56,[⟨100,4706,4,true,true,245⟩]⟩]

theorem match59 : passed cols frame59 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 98 3) :=
  (batch columns_checked frame59_checked match59).transport (by decide +kernel)

def frame60 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 1,[⟨101,4707,3,false,false,10⟩]⟩,
   ⟨.face 2,[⟨102,4708,3,false,false,16⟩]⟩,
   ⟨.face 3,[⟨103,4709,3,false,false,22⟩]⟩,
   ⟨.face 4,[⟨104,4710,3,false,false,28⟩]⟩,
   ⟨.face 5,[⟨105,4711,3,false,false,34⟩]⟩,
   ⟨.face 6,[⟨106,4712,3,false,false,40⟩]⟩,
   ⟨.face 7,[⟨107,4713,3,false,false,46⟩]⟩,
   ⟨.face 32,[⟨108,4714,3,false,false,196⟩]⟩,
   ⟨.face 33,[⟨109,4715,3,false,false,202⟩,⟨110,4716,6,true,true,60525⟩]⟩,
   ⟨.face 34,[⟨111,4717,3,false,false,208⟩]⟩,
   ⟨.face 35,[⟨112,4718,3,false,false,214⟩]⟩,
   ⟨.face 36,[⟨113,4719,3,false,false,220⟩]⟩,
   ⟨.face 37,[⟨114,4720,3,false,false,226⟩,⟨115,4721,6,true,true,60525⟩]⟩,
   ⟨.face 38,[⟨116,4722,3,false,false,232⟩]⟩,
   ⟨.face 39,[⟨117,4723,3,false,false,238⟩]⟩,
   ⟨.face 49,[⟨118,4727,3,false,false,298⟩,⟨119,4728,4,false,true,103792⟩]⟩,
   ⟨.face 50,[⟨120,4731,3,false,false,304⟩]⟩,
   ⟨.face 51,[⟨121,4734,3,false,false,310⟩]⟩,
   ⟨.face 52,[⟨122,4737,3,false,false,316⟩]⟩,
   ⟨.face 55,[⟨123,4740,3,false,false,334⟩]⟩]

theorem match60 : passed cols frame60 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 101 23) :=
  (batch columns_checked frame60_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62245,![0,1,2,3,5,4]⟩,⟨62247,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60534,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62243,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60533,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 10,[⟨124,4743,6,false,false,60534⟩]⟩,
   ⟨.face 12,[⟨125,4746,6,false,false,60534⟩]⟩,
   ⟨.face 24,[⟨126,4749,6,false,false,60534⟩]⟩,
   ⟨.face 41,[⟨127,4752,6,false,false,60534⟩]⟩,
   ⟨.face 44,[⟨128,4755,5,true,true,78⟩]⟩]

theorem match61 : passed cols frame61 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 124 5) :=
  (batch columns_checked frame61_checked match61).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60538,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60537,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 55,[⟨129,4758,3,false,false,334⟩]⟩]

theorem match62 : passed cols frame62 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 129 1) :=
  (batch columns_checked frame62_checked match62).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62230,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62251,![0,1,2,3,5,4]⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62255,![0,1,2,3,4,5]⟩,⟨60543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 9,[⟨130,4759,6,true,true,60543⟩]⟩,
   ⟨.face 56,[⟨131,4762,4,true,false,629⟩]⟩,
   ⟨.face 63,[⟨132,4769,4,false,false,287⟩]⟩]

theorem match63 : passed cols frame63 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 130 3) :=
  (batch columns_checked frame63_checked match63).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,2,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨62254,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62256,![0,1,2,3,4,5]⟩,⟨60546,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60545,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 17,[⟨133,4770,6,false,false,60546⟩]⟩,
   ⟨.face 49,[⟨134,4773,6,false,false,60546⟩]⟩,
   ⟨.face 63,[⟨135,4780,3,true,true,334⟩]⟩]

theorem match64 : passed cols frame64 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 133 3) :=
  (batch columns_checked frame64_checked match64).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62261,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60586,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,4,5,3]⟩,⟨62249,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62264,![0,1,2,4,5,3]⟩,⟨62265,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60585,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups65 : List Group :=
  [⟨.face 28,[⟨136,4783,6,true,true,60585⟩]⟩]

theorem match65 : passed cols frame65 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 136 1) :=
  (batch columns_checked frame65_checked match65).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62225,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62267,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,2,3,4,5]⟩,⟨62272,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62269,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 20,[⟨176,4851,6,true,true,60597⟩]⟩,
   ⟨.face 28,[⟨177,4856,6,true,true,60597⟩]⟩,
   ⟨.face 32,[⟨178,4859,6,true,true,60597⟩]⟩,
   ⟨.face 37,[⟨179,4862,6,true,true,60597⟩]⟩]

theorem match67 : passed cols frame67 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 176 4) :=
  (batch columns_checked frame67_checked match67).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62266,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62270,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60604,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62273,![0,1,2,3,5,4]⟩,⟨62274,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60603,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 33,[⟨180,4867,2,true,true,201⟩,⟨181,4868,6,false,false,60604⟩]⟩,
   ⟨.face 34,[⟨182,4871,2,true,true,207⟩]⟩,
   ⟨.face 38,[⟨183,4874,2,true,true,207⟩]⟩,
   ⟨.face 56,[⟨184,4879,6,false,false,60604⟩]⟩]

theorem match68 : passed cols frame68 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 180 5) :=
  (batch columns_checked frame68_checked match68).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62275,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62277,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62278,![0,1,2,3,4,5]⟩,⟨60608,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60607,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 5,[⟨185,4880,4,false,true,419⟩,⟨186,4881,6,false,false,60608⟩]⟩,
   ⟨.face 53,[⟨187,4884,6,false,false,60608⟩]⟩,
   ⟨.face 63,[⟨188,4891,4,true,true,287⟩]⟩]

theorem match69 : passed cols frame69 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 185 4) :=
  (batch columns_checked frame69_checked match69).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60614,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62231,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62266,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62276,![0,1,2,3,5,4]⟩,⟨62278,![0,1,2,3,5,4]⟩,⟨62279,![0,1,2,3,5,4]⟩,⟨62280,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60613,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups71 : List Group :=
  [⟨.face 33,[⟨193,4902,6,true,true,60613⟩]⟩,
   ⟨.face 49,[⟨194,4908,4,true,false,123126⟩,⟨195,4909,6,true,true,60613⟩]⟩,
   ⟨.face 53,[⟨196,4914,6,true,true,60613⟩]⟩,
   ⟨.face 63,[⟨197,4924,4,false,false,123301⟩,⟨198,4925,6,false,false,60614⟩]⟩]

theorem match71 : passed cols frame70 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 193 6) :=
  (batch columns_checked frame70_checked match71).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62272,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62289,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60635,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60640,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62240,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60636,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60639,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups72 : List Group :=
  [⟨.face 53,[⟨199,4928,6,false,false,60640⟩]⟩]

theorem match72 : passed cols frame71 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 199 1) :=
  (batch columns_checked frame71_checked match72).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60513,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60626,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60642,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60514,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62285,![0,1,2,4,5,3]⟩,⟨60625,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62292,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60641,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 53,[⟨200,4931,6,true,true,60641⟩]⟩]

theorem match73 : passed cols frame72 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 200 1) :=
  (batch columns_checked frame72_checked match73).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover38, ``cover39, ``cover40, ``cover41, ``cover42, ``cover43, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover50, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover57, ``cover58, ``cover59, ``cover60, ``cover61, ``cover62, ``cover63, ``cover64, ``cover65, ``cover67, ``cover68, ``cover69, ``cover71, ``cover72, ``cover73] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame73 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62274,![0,1,2,4,5,3]⟩,⟨62280,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62291,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨60644,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60643,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 53,[⟨201,4935,6,false,false,60650⟩]⟩,
   ⟨.face 54,[⟨202,4938,2,true,true,303⟩,⟨203,4939,6,true,true,60649⟩]⟩,
   ⟨.face 55,[⟨204,4944,2,true,true,309⟩]⟩]

theorem match74 : passed cols frame73 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 201 4) :=
  (batch columns_checked frame73_checked match74).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62304,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60676,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62300,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60675,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 28,[⟨205,4947,6,true,true,60675⟩]⟩,
   ⟨.face 45,[⟨206,4950,6,true,true,60675⟩]⟩]

theorem match75 : passed cols frame74 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 205 2) :=
  (batch columns_checked frame74_checked match75).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60680,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60679,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 33,[⟨207,4951,6,false,false,60680⟩]⟩]

theorem match76 : passed cols frame75 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 207 1) :=
  (batch columns_checked frame75_checked match76).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62298,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60684,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62273,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62294,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62302,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60683,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 41,[⟨208,4954,6,true,true,60683⟩]⟩,
   ⟨.face 45,[⟨209,4957,6,true,true,60683⟩]⟩,
   ⟨.face 46,[⟨210,4960,2,false,false,255⟩]⟩,
   ⟨.face 56,[⟨211,4963,6,true,true,60683⟩]⟩]

theorem match77 : passed cols frame76 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 208 4) :=
  (batch columns_checked frame76_checked match77).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨62305,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60686,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62274,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62306,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60685,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 32,[⟨212,4968,6,true,true,60685⟩]⟩,
   ⟨.face 50,[⟨213,4974,2,true,true,140163⟩]⟩,
   ⟨.face 56,[⟨214,4979,6,false,false,60686⟩]⟩]

theorem match78 : passed cols frame77 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 212 3) :=
  (batch columns_checked frame77_checked match78).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62307,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62311,![0,1,2,3,4,5]⟩,⟨60696,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨62277,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60695,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 13,[⟨215,4980,6,false,false,60696⟩]⟩,
   ⟨.face 63,[⟨216,4985,4,true,true,287⟩]⟩]

theorem match79 : passed cols frame78 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 215 2) :=
  (batch columns_checked frame78_checked match79).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62254,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60698,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62293,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62312,![0,1,2,3,4,5]⟩,⟨60697,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 21,[⟨217,4986,6,true,true,60697⟩]⟩,
   ⟨.face 53,[⟨218,4989,6,true,true,60697⟩]⟩,
   ⟨.face 60,[⟨219,4992,6,true,true,60697⟩]⟩,
   ⟨.face 63,[⟨220,4997,3,false,false,334⟩]⟩]

theorem match80 : passed cols frame79 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 217 4) :=
  (batch columns_checked frame79_checked match80).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,1,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62294,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,4,5,3]⟩,⟨62311,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62313,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60704,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62279,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60703,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 63,[⟨225,5008,6,true,true,60703⟩]⟩]

theorem match82 : passed cols frame80 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 225 1) :=
  (batch columns_checked frame80_checked match82).transport (by decide +kernel)

def frame81 : Frame :=
  ⟨![0,1,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,3,4,5,2]⟩,⟨62280,![0,1,3,4,5,2]⟩,⟨62295,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62310,![0,1,2,4,5,3]⟩,⟨62312,![0,1,2,4,5,3]⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 49,[⟨226,5013,6,true,true,60705⟩]⟩,
   ⟨.face 56,[⟨227,5019,3,true,false,144862⟩,⟨228,5020,6,true,true,60705⟩]⟩,
   ⟨.face 60,[⟨229,5025,6,true,true,60705⟩]⟩,
   ⟨.face 63,[⟨230,5033,3,false,false,144933⟩,⟨231,5034,6,false,false,60706⟩]⟩]

theorem match83 : passed cols frame81 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 226 6) :=
  (batch columns_checked frame81_checked match83).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,1,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62286,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60724,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62298,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62316,![0,1,2,4,5,3]⟩,⟨62319,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62321,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60723,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 56,[⟨232,5038,4,true,false,149470⟩]⟩]

theorem match84 : passed cols frame82 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 232 1) :=
  (batch columns_checked frame82_checked match84).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,3,4,5,2]⟩,⟨60635,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62318,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60744,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60636,![0,1,3,4,5,2]⟩,⟨62304,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62322,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60743,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 56,[⟨233,5041,6,true,true,60743⟩]⟩]

theorem match85 : passed cols frame83 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 233 1) :=
  (batch columns_checked frame83_checked match85).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60579,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62312,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60731,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60748,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62305,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62320,![0,1,3,4,5,2]⟩,⟨60732,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60747,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 28,[⟨234,5044,3,false,false,124⟩]⟩]

theorem match86 : passed cols frame84 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 234 1) :=
  (batch columns_checked frame84_checked match86).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60643,![0,1,3,4,5,2]⟩,⟨62306,![0,1,3,4,5,2]⟩,⟨62313,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62323,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60750,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60644,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60749,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 58,[⟨235,5047,6,false,false,60750⟩]⟩,
   ⟨.face 62,[⟨236,5050,6,false,false,60750⟩]⟩]

theorem match87 : passed cols frame85 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 235 2) :=
  (batch columns_checked frame85_checked match87).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62324,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,3,4,5]⟩,⟨60752,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60751,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 1,[⟨237,5051,1,false,false,8⟩]⟩,
   ⟨.face 8,[⟨238,5052,1,false,false,50⟩,⟨239,5053,6,true,true,60751⟩]⟩,
   ⟨.face 9,[⟨240,5054,1,false,false,56⟩]⟩,
   ⟨.face 16,[⟨241,5055,1,false,false,98⟩]⟩,
   ⟨.face 17,[⟨242,5056,1,false,false,104⟩]⟩,
   ⟨.face 24,[⟨243,5057,1,false,false,146⟩,⟨244,5058,6,true,true,60751⟩]⟩,
   ⟨.face 25,[⟨245,5059,1,false,false,152⟩]⟩,
   ⟨.face 33,[⟨246,5063,1,false,false,200⟩]⟩,
   ⟨.face 40,[⟨247,5066,1,false,false,242⟩]⟩,
   ⟨.face 43,[⟨248,5069,1,false,false,248⟩]⟩,
   ⟨.face 48,[⟨249,5072,1,false,false,290⟩]⟩,
   ⟨.face 49,[⟨250,5075,1,false,false,296⟩]⟩,
   ⟨.face 56,[⟨251,5078,1,false,false,338⟩]⟩,
   ⟨.face 58,[⟨252,5081,1,false,false,338⟩]⟩]

theorem match88 : passed cols frame86 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 237 16) :=
  (batch columns_checked frame86_checked match88).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60756,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62224,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,2,3,4,5]⟩,⟨62331,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60755,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 3,[⟨253,5084,6,false,false,60756⟩]⟩,
   ⟨.face 18,[⟨254,5087,6,false,false,60756⟩]⟩,
   ⟨.face 35,[⟨255,5090,6,false,false,60756⟩]⟩]

theorem match89 : passed cols frame87 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 253 3) :=
  (batch columns_checked frame87_checked match89).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62328,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60757,![0,1,2,3,5,4]⟩,⟨62334,![0,1,2,3,5,4]⟩,⟨62335,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60766,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62325,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60758,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 2,[⟨256,5093,1,false,false,2⟩]⟩,
   ⟨.face 48,[⟨257,5096,6,true,true,60765⟩]⟩,
   ⟨.face 56,[⟨258,5101,6,true,true,60765⟩]⟩]

theorem match90 : passed cols frame88 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 256 3) :=
  (batch columns_checked frame88_checked match90).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62228,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60768,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62336,![0,1,2,3,4,5]⟩,⟨62337,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62338,![0,1,2,3,4,5]⟩,⟨60767,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 3,[⟨259,5102,4,true,false,407⟩,⟨260,5103,6,true,true,60767⟩]⟩,
   ⟨.face 35,[⟨261,5106,6,true,true,60767⟩]⟩,
   ⟨.face 50,[⟨262,5109,6,true,true,60767⟩]⟩,
   ⟨.face 63,[⟨263,5116,4,false,false,287⟩]⟩]

theorem match91 : passed cols frame89 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 259 5) :=
  (batch columns_checked frame89_checked match91).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62238,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62345,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60795,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60800,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62352,![0,1,2,3,5,4]⟩,⟨60796,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 48,[⟨264,5119,6,true,true,60799⟩]⟩,
   ⟨.face 51,[⟨265,5122,6,true,true,60799⟩]⟩]

theorem match92 : passed cols frame90 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 264 2) :=
  (batch columns_checked frame90_checked match92).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60510,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62346,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60791,![0,1,2,3,5,4]⟩,⟨62353,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60802,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60509,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62338,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60792,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60801,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 26,[⟨266,5127,4,true,true,65⟩]⟩,
   ⟨.face 35,[⟨267,5130,6,false,false,60802⟩]⟩,
   ⟨.face 51,[⟨268,5133,6,false,false,60802⟩]⟩,
   ⟨.face 58,[⟨269,5136,4,true,true,257⟩]⟩,
   ⟨.face 63,[⟨270,5142,2,true,true,170403⟩]⟩]

theorem match93 : passed cols frame91 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 266 5) :=
  (batch columns_checked frame91_checked match93).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60810,![0,1,2,4,5,3]⟩,⟨60816,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60822,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62335,![0,1,2,4,5,3]⟩,⟨62342,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60809,![0,1,2,4,5,3]⟩,⟨60815,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60821,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 32,[⟨271,5145,1,false,false,194⟩]⟩,
   ⟨.face 49,[⟨272,5149,0,true,true,175051⟩,⟨273,5150,6,true,true,60821⟩]⟩,
   ⟨.face 51,[⟨274,5153,6,true,true,60821⟩]⟩]

theorem match94 : passed cols frame92 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 271 4) :=
  (batch columns_checked frame92_checked match94).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62330,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60846,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62245,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60845,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 14,[⟨275,5156,6,false,false,60846⟩]⟩,
   ⟨.face 26,[⟨276,5159,6,false,false,60846⟩]⟩]

theorem match95 : passed cols frame93 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 275 2) :=
  (batch columns_checked frame93_checked match95).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62334,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨60852,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60864,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62363,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60851,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62370,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60863,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 43,[⟨277,5162,6,false,false,60864⟩]⟩,
   ⟨.face 58,[⟨278,5165,6,false,false,60864⟩]⟩]

theorem match96 : passed cols frame94 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 277 2) :=
  (batch columns_checked frame94_checked match96).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62251,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62337,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60870,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62373,![0,1,2,3,4,5]⟩,⟨60869,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 11,[⟨279,5166,6,true,true,60869⟩]⟩,
   ⟨.face 63,[⟨280,5171,4,false,false,287⟩]⟩]

theorem match97 : passed cols frame95 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 279 2) :=
  (batch columns_checked frame95_checked match97).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62354,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62372,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨60872,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62252,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60871,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 19,[⟨281,5172,6,false,false,60872⟩]⟩,
   ⟨.face 58,[⟨282,5175,6,false,false,60872⟩]⟩,
   ⟨.face 63,[⟨283,5180,3,true,true,334⟩]⟩]

theorem match98 : passed cols frame96 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 281 3) :=
  (batch columns_checked frame96_checked match98).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62375,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62376,![0,1,2,3,4,5]⟩,⟨60886,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups99 : List Group :=
  [⟨.face 17,[⟨284,5181,1,true,false,488⟩]⟩]

theorem match99 : passed cols frame97 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 284 1) :=
  (batch columns_checked frame97_checked match99).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60795,![0,1,3,4,5,2]⟩,⟨62367,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62384,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62264,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60796,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62379,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 10,[⟨285,5184,5,true,true,66⟩]⟩,
   ⟨.face 24,[⟨286,5187,5,true,true,150⟩]⟩,
   ⟨.face 56,[⟨287,5190,6,false,false,60926⟩]⟩]

theorem match100 : passed cols frame98 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 285 3) :=
  (batch columns_checked frame98_checked match100).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60570,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62368,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62381,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60920,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60569,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60919,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 26,[⟨288,5193,3,true,true,112⟩]⟩,
   ⟨.face 63,[⟨289,5197,2,true,true,201127⟩]⟩]

theorem match101 : passed cols frame99 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 288 2) :=
  (batch columns_checked frame99_checked match101).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,1,2,3,4,5]⟩,⟨60942,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60941,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 59,[⟨290,5200,2,false,false,357⟩]⟩]

theorem match102 : passed cols frame100 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 290 1) :=
  (batch columns_checked frame100_checked match102).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62325,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60946,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62266,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60945,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 32,[⟨308,5235,1,false,false,205097⟩]⟩,
   ⟨.face 35,[⟨309,5242,1,false,false,205121⟩,⟨310,5243,2,true,true,205127⟩]⟩,
   ⟨.face 39,[⟨311,5247,2,true,true,205159⟩]⟩,
   ⟨.face 42,[⟨312,5251,1,false,false,205177⟩]⟩,
   ⟨.face 43,[⟨313,5255,1,false,false,205185⟩]⟩,
   ⟨.face 44,[⟨314,5259,2,true,true,205199⟩]⟩,
   ⟨.face 45,[⟨315,5263,2,true,true,205207⟩]⟩,
   ⟨.face 48,[⟨316,5270,1,false,false,205225⟩,⟨317,5271,2,true,true,205231⟩]⟩,
   ⟨.face 49,[⟨318,5276,1,false,false,205233⟩]⟩,
   ⟨.face 50,[⟨319,5280,1,false,false,205241⟩]⟩,
   ⟨.face 51,[⟨320,5289,1,false,false,205249⟩,⟨321,5290,2,true,true,205255⟩,⟨322,5291,6,true,true,60945⟩]⟩,
   ⟨.face 52,[⟨323,5295,2,true,true,205263⟩]⟩,
   ⟨.face 54,[⟨324,5299,2,true,true,205279⟩]⟩,
   ⟨.face 56,[⟨325,5308,1,false,false,205289⟩,⟨326,5309,2,true,true,205295⟩,⟨327,5310,6,true,true,60945⟩]⟩,
   ⟨.face 57,[⟨328,5317,2,true,true,205303⟩,⟨329,5318,6,true,true,60945⟩]⟩,
   ⟨.face 58,[⟨330,5322,1,false,false,205305⟩]⟩,
   ⟨.face 60,[⟨331,5329,1,false,false,205321⟩,⟨332,5330,2,true,true,205327⟩]⟩,
   ⟨.face 61,[⟨333,5334,1,false,false,205329⟩]⟩,
   ⟨.face 62,[⟨334,5338,2,true,true,205343⟩]⟩]

theorem match104 : passed cols frame101 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 308 27) :=
  (batch columns_checked frame101_checked match104).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover82, ``cover83, ``cover84, ``cover85, ``cover86, ``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover99, ``cover100, ``cover101, ``cover102, ``cover104] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumPacked1355_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns1355

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame102 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62269,![0,2,3,4,5,1]⟩,⟨62329,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62387,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,1,2,3,4,5]⟩,⟨62391,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60954,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60953,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 22,[⟨335,5341,6,true,true,60953⟩]⟩,
   ⟨.face 30,[⟨336,5346,6,true,true,60953⟩]⟩,
   ⟨.face 36,[⟨337,5349,5,false,false,30⟩]⟩]

theorem match105 : passed cols frame102 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 335 3) :=
  (batch columns_checked frame102_checked match105).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62385,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60960,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62270,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62388,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62392,![0,1,2,3,5,4]⟩,⟨62393,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60959,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 32,[⟨338,5352,6,false,false,60960⟩]⟩,
   ⟨.face 39,[⟨339,5355,6,false,false,60960⟩]⟩,
   ⟨.face 50,[⟨340,5358,2,true,true,303⟩]⟩,
   ⟨.face 54,[⟨341,5361,2,false,true,687⟩,⟨342,5362,6,false,false,60960⟩]⟩,
   ⟨.face 62,[⟨343,5367,6,false,false,60960⟩]⟩]

theorem match106 : passed cols frame103 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 338 6) :=
  (batch columns_checked frame103_checked match106).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60758,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62389,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62394,![0,1,2,3,5,4]⟩,⟨62395,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60966,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60757,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60965,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 54,[⟨344,5370,1,true,false,698⟩,⟨345,5371,6,true,true,60965⟩]⟩,
   ⟨.face 62,[⟨346,5376,6,true,true,60965⟩]⟩]

theorem match107 : passed cols frame104 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 344 3) :=
  (batch columns_checked frame104_checked match107).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62397,![0,1,2,3,4,5]⟩,⟨60972,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62275,![0,2,3,4,5,1]⟩,⟨62336,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60971,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 7,[⟨347,5377,4,false,true,431⟩,⟨348,5378,6,false,false,60972⟩]⟩,
   ⟨.face 63,[⟨349,5383,4,true,true,287⟩]⟩]

theorem match108 : passed cols frame105 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 347 3) :=
  (batch columns_checked frame105_checked match108).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,3,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62276,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60978,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62338,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62385,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,2,3,5,4]⟩,⟨62398,![0,1,2,3,5,4]⟩,⟨62399,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60977,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 34,[⟨350,5388,6,true,true,60977⟩]⟩,
   ⟨.face 35,[⟨351,5394,2,true,false,212938⟩,⟨352,5395,6,true,true,60977⟩]⟩,
   ⟨.face 51,[⟨353,5401,2,true,false,213130⟩,⟨354,5402,6,true,true,60977⟩]⟩,
   ⟨.face 63,[⟨355,5410,4,false,false,213285⟩,⟨356,5411,6,false,false,60978⟩]⟩]

theorem match109 : passed cols frame106 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 350 7) :=
  (batch columns_checked frame106_checked match109).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62340,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60982,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,1,2,3,4,5]⟩,⟨60981,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 21,[⟨357,5412,6,false,false,60982⟩]⟩,
   ⟨.face 52,[⟨358,5415,6,false,false,60982⟩]⟩,
   ⟨.face 61,[⟨359,5418,1,true,true,368⟩]⟩]

theorem match110 : passed cols frame107 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 357 3) :=
  (batch columns_checked frame107_checked match110).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,3,5,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62278,![0,2,3,4,5,1]⟩,⟨60770,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62400,![0,1,2,3,5,4]⟩,⟨62401,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60984,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60769,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60983,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 37,[⟨360,5423,6,false,false,60984⟩]⟩,
   ⟨.face 63,[⟨361,5429,4,true,true,214823⟩]⟩]

theorem match111 : passed cols frame108 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 360 2) :=
  (batch columns_checked frame108_checked match111).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62289,![0,2,3,4,5,1]⟩,⟨62352,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62403,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61007,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61012,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62391,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61008,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61011,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 6,[⟨362,5432,5,false,false,42⟩]⟩,
   ⟨.face 23,[⟨363,5435,6,true,true,61011⟩]⟩,
   ⟨.face 50,[⟨364,5438,6,true,true,61011⟩]⟩,
   ⟨.face 52,[⟨365,5441,6,true,true,61011⟩]⟩,
   ⟨.face 55,[⟨366,5444,6,true,true,61011⟩]⟩]

theorem match112 : passed cols frame109 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 362 5) :=
  (batch columns_checked frame109_checked match112).transport (by decide +kernel)

def frame110 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60626,![0,2,3,4,5,1]⟩,⟨60792,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62404,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62409,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61014,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60625,![0,2,3,4,5,1]⟩,⟨60791,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61013,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 34,[⟨367,5447,6,false,false,61014⟩]⟩,
   ⟨.face 63,[⟨368,5452,4,true,true,287⟩]⟩]

theorem match113 : passed cols frame110 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 367 2) :=
  (batch columns_checked frame110_checked match113).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62291,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62406,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61016,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61022,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62393,![0,1,3,4,5,2]⟩,⟨62399,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61015,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61021,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 34,[⟨369,5455,6,true,true,61021⟩]⟩,
   ⟨.face 38,[⟨370,5458,2,false,false,207⟩]⟩,
   ⟨.face 51,[⟨371,5462,0,true,true,224983⟩,⟨372,5463,6,true,true,61021⟩]⟩,
   ⟨.face 52,[⟨373,5466,6,true,true,61021⟩]⟩,
   ⟨.face 55,[⟨374,5470,6,true,true,61021⟩]⟩]

theorem match114 : passed cols frame111 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 369 6) :=
  (batch columns_checked frame111_checked match114).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,4,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,3,4,5]⟩,⟨61042,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62355,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61041,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 13,[⟨375,5471,6,true,true,61041⟩]⟩,
   ⟨.face 28,[⟨376,5472,6,true,true,61041⟩]⟩]

theorem match115 : passed cols frame112 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 375 2) :=
  (batch columns_checked frame112_checked match115).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62422,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 0,[⟨377,5473,3,false,false,4⟩]⟩]

theorem match116 : passed cols frame113 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 377 1) :=
  (batch columns_checked frame113_checked match116).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62411,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61078,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62302,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62417,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62423,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61077,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 62,[⟨378,5476,6,false,false,61078⟩]⟩]

theorem match117 : passed cols frame114 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 378 1) :=
  (batch columns_checked frame114_checked match117).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![0,4,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60852,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62424,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61084,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60851,![0,2,3,4,5,1]⟩,⟨62394,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62413,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61083,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups118 : List Group :=
  [⟨.face 62,[⟨379,5479,6,true,true,61083⟩]⟩]

theorem match118 : passed cols frame115 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 379 1) :=
  (batch columns_checked frame115_checked match118).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨62371,![0,2,3,4,5,1]⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61090,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62425,![0,1,2,3,4,5]⟩,⟨61089,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 15,[⟨380,5480,6,true,true,61089⟩]⟩,
   ⟨.face 63,[⟨381,5483,4,false,false,287⟩]⟩]

theorem match119 : passed cols frame116 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 380 2) :=
  (batch columns_checked frame116_checked match119).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62410,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨61092,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62308,![0,2,3,4,5,1]⟩,⟨62372,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61091,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 23,[⟨382,5484,6,false,false,61092⟩]⟩,
   ⟨.face 63,[⟨383,5487,3,true,true,334⟩]⟩]

theorem match120 : passed cols frame117 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 382 2) :=
  (batch columns_checked frame117_checked match120).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62427,![0,1,2,3,4,5]⟩,⟨61096,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 0,[⟨384,5488,2,false,false,3⟩,⟨385,5489,6,true,true,61095⟩]⟩,
   ⟨.face 59,[⟨386,5492,2,false,false,357⟩]⟩]

theorem match121 : passed cols frame118 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 384 3) :=
  (batch columns_checked frame118_checked match121).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![0,5,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62309,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62398,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61098,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62373,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62411,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62427,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61097,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 42,[⟨387,5497,6,true,true,61097⟩]⟩,
   ⟨.face 63,[⟨388,5501,4,false,false,243237⟩]⟩]

theorem match122 : passed cols frame119 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 387 2) :=
  (batch columns_checked frame119_checked match122).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![0,5,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62374,![0,2,3,4,5,1]⟩,⟨62399,![0,2,3,4,5,1]⟩,⟨62412,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,4,5,3]⟩,⟨62427,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61100,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62310,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 50,[⟨389,5506,6,false,false,61100⟩]⟩,
   ⟨.face 51,[⟨390,5511,6,false,false,61100⟩]⟩,
   ⟨.face 63,[⟨391,5515,3,true,true,244007⟩]⟩]

theorem match123 : passed cols frame120 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 389 3) :=
  (batch columns_checked frame120_checked match123).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![0,5,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60880,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61106,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62312,![0,2,3,4,5,1]⟩,⟨60879,![0,2,3,4,5,1]⟩,⟨62401,![0,2,3,4,5,1]⟩,⟨62414,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62428,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61105,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 52,[⟨398,5530,6,true,true,61105⟩]⟩,
   ⟨.face 53,[⟨399,5534,1,true,false,245698⟩]⟩,
   ⟨.face 63,[⟨400,5540,3,false,false,245797⟩,⟨401,5541,6,false,false,61106⟩]⟩]

theorem match125 : passed cols frame121 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 398 4) :=
  (batch columns_checked frame121_checked match125).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62322,![0,2,3,4,5,1]⟩,⟨62384,![0,2,3,4,5,1]⟩,⟨61008,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62429,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61007,![0,2,3,4,5,1]⟩,⟨62421,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 14,[⟨402,5544,5,false,false,90⟩]⟩,
   ⟨.face 60,[⟨403,5547,6,true,true,61129⟩]⟩]

theorem match126 : passed cols frame122 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 402 2) :=
  (batch columns_checked frame122_checked match126).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60728,![0,2,3,4,5,1]⟩,⟨60916,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62430,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61132,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60727,![0,2,3,4,5,1]⟩,⟨60915,![0,2,3,4,5,1]⟩,⟨62409,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62425,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 63,[⟨404,5550,4,true,true,287⟩]⟩]

theorem match127 : passed cols frame123 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 404 1) :=
  (batch columns_checked frame123_checked match127).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60732,![0,2,3,4,5,1]⟩,⟨60920,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61134,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60731,![0,2,3,4,5,1]⟩,⟨60919,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62422,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62431,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61133,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 63,[⟨405,5553,3,false,false,334⟩]⟩]

theorem match128 : passed cols frame124 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 405 1) :=
  (batch columns_checked frame124_checked match128).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61016,![0,2,3,4,5,1]⟩,⟨62423,![0,2,3,4,5,1]⟩,⟨62427,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61136,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62323,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61015,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62432,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61135,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 46,[⟨406,5556,2,true,true,255⟩]⟩,
   ⟨.face 56,[⟨407,5559,6,false,false,61136⟩]⟩,
   ⟨.face 60,[⟨408,5562,6,false,false,61136⟩]⟩]

theorem match129 : passed cols frame125 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 406 3) :=
  (batch columns_checked frame125_checked match129).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,4,5]⟩,⟨61140,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62434,![0,1,2,3,4,5]⟩,⟨62435,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61139,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 6,[⟨409,5563,6,false,false,61140⟩]⟩,
   ⟨.face 16,[⟨410,5566,6,false,false,61140⟩]⟩,
   ⟨.face 18,[⟨411,5569,6,false,false,61140⟩]⟩,
   ⟨.face 20,[⟨412,5572,6,false,false,61140⟩]⟩,
   ⟨.face 22,[⟨413,5575,6,false,false,61140⟩]⟩,
   ⟨.face 33,[⟨414,5578,0,true,true,193⟩]⟩,
   ⟨.face 35,[⟨415,5581,0,true,true,205⟩]⟩,
   ⟨.face 36,[⟨416,5584,0,true,true,217⟩]⟩,
   ⟨.face 37,[⟨417,5587,0,true,true,217⟩]⟩,
   ⟨.face 39,[⟨418,5590,0,true,true,229⟩]⟩,
   ⟨.face 51,[⟨419,5595,0,true,true,301⟩]⟩,
   ⟨.face 53,[⟨420,5600,0,true,true,313⟩]⟩]

theorem match130 : passed cols frame126 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 409 12) :=
  (batch columns_checked frame126_checked match130).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,2,3,4,5]⟩,⟨62440,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61142,![0,1,2,3,4,5]⟩]
        else ![⟨62223,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62437,![0,1,2,3,4,5]⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61141,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 3,[⟨421,5603,6,true,true,61141⟩]⟩,
   ⟨.face 17,[⟨422,5606,6,true,true,61141⟩]⟩,
   ⟨.face 37,[⟨423,5609,5,false,false,36⟩]⟩,
   ⟨.face 38,[⟨424,5616,5,false,false,42⟩]⟩,
   ⟨.face 39,[⟨425,5621,5,false,false,48⟩]⟩]

theorem match131 : passed cols frame127 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 421 5) :=
  (batch columns_checked frame127_checked match131).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨61153,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61158,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62443,![0,1,2,3,5,4]⟩,⟨62446,![0,1,2,3,5,4]⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨61154,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61157,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 36,[⟨426,5624,6,false,false,61158⟩]⟩]

theorem match132 : passed cols frame128 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 426 1) :=
  (batch columns_checked frame128_checked match132).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62447,![0,1,2,3,4,5]⟩,⟨62448,![0,1,2,3,4,5]⟩,⟨62449,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62450,![0,1,2,3,4,5]⟩,⟨61160,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 33,[⟨427,5627,6,false,false,61160⟩]⟩]

theorem match133 : passed cols frame129 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 427 1) :=
  (batch columns_checked frame129_checked match133).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61170,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62435,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62452,![0,1,2,3,5,4]⟩,⟨62455,![0,1,2,3,5,4]⟩,⟨61166,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62458,![0,1,2,3,4,5]⟩,⟨61169,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 53,[⟨428,5632,0,false,false,313⟩]⟩]

theorem match134 : passed cols frame130 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 428 1) :=
  (batch columns_checked frame130_checked match134).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62436,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62453,![0,1,2,3,5,4]⟩,⟨62456,![0,1,2,3,5,4]⟩,⟨62457,![0,1,2,3,5,4]⟩,⟨62458,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61172,![0,1,2,3,4,5]⟩]
        else ![⟨62231,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61171,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups135 : List Group :=
  [⟨.face 33,[⟨429,5636,0,false,false,264433⟩]⟩,
   ⟨.face 54,[⟨430,5645,6,true,true,61171⟩]⟩]

theorem match135 : passed cols frame131 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 429 2) :=
  (batch columns_checked frame131_checked match135).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62235,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62440,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62460,![0,1,2,3,5,4]⟩,⟨62462,![0,1,2,3,5,4]⟩,⟨61183,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61188,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61184,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61187,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups136 : List Group :=
  [⟨.face 1,[⟨431,5648,5,true,true,12⟩]⟩,
   ⟨.face 19,[⟨432,5651,6,false,false,61188⟩]⟩,
   ⟨.face 50,[⟨433,5656,5,true,true,114⟩]⟩,
   ⟨.face 52,[⟨434,5661,5,true,true,126⟩]⟩,
   ⟨.face 54,[⟨435,5669,0,true,true,268103⟩,⟨436,5670,5,true,true,138⟩]⟩]

theorem match136 : passed cols frame132 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 431 6) :=
  (batch columns_checked frame132_checked match136).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨62236,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62450,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61175,![0,1,2,3,5,4]⟩,⟨61179,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61190,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61176,![0,1,2,3,5,4]⟩,⟨61180,![0,1,2,3,5,4]⟩,⟨62463,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61189,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 48,[⟨437,5673,6,true,true,61189⟩]⟩]

theorem match137 : passed cols frame133 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 437 1) :=
  (batch columns_checked frame133_checked match137).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115, ``cover116, ``cover117, ``cover118, ``cover119, ``cover120, ``cover121, ``cover122, ``cover123, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover135, ``cover136, ``cover137] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame134 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61154,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨61206,![0,1,2,4,5,3]⟩,⟨61218,![0,1,2,4,5,3]⟩,⟨61224,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61230,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61153,![0,1,2,4,5,3]⟩,⟨62458,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61205,![0,1,2,4,5,3]⟩,⟨61217,![0,1,2,4,5,3]⟩,⟨61223,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61229,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 17,[⟨438,5676,6,false,false,61230⟩]⟩]

theorem match138 : passed cols frame134 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 438 1) :=
  (batch columns_checked frame134_checked match138).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,2,4,5,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62434,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62466,![0,1,2,3,4,5]⟩,⟨61234,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61233,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 14,[⟨439,5677,6,false,false,61234⟩]⟩,
   ⟨.face 45,[⟨440,5680,0,true,true,265⟩]⟩]

theorem match139 : passed cols frame135 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 439 2) :=
  (batch columns_checked frame135_checked match139).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61244,![0,1,2,3,4,5]⟩]
        else ![⟨62243,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62439,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62468,![0,1,2,3,5,4]⟩,⟨62470,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61243,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups140 : List Group :=
  [⟨.face 13,[⟨441,5683,6,true,true,61243⟩]⟩,
   ⟨.face 42,[⟨442,5688,5,false,false,66⟩]⟩,
   ⟨.face 43,[⟨443,5691,5,false,false,72⟩]⟩,
   ⟨.face 44,[⟨444,5696,5,false,false,78⟩]⟩,
   ⟨.face 46,[⟨445,5703,5,false,false,90⟩]⟩]

theorem match140 : passed cols frame136 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 441 5) :=
  (batch columns_checked frame136_checked match140).transport (by decide +kernel)

def frame137 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61248,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62473,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61247,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 0,[⟨446,5704,3,true,true,4⟩,⟨447,5705,6,false,false,61248⟩]⟩,
   ⟨.face 7,[⟨448,5706,3,true,true,46⟩]⟩,
   ⟨.face 16,[⟨449,5709,3,true,true,100⟩]⟩,
   ⟨.face 36,[⟨450,5710,3,true,true,220⟩]⟩,
   ⟨.face 37,[⟨451,5711,3,true,true,226⟩]⟩,
   ⟨.face 48,[⟨452,5714,3,true,true,292⟩]⟩]

theorem match141 : passed cols frame137 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 446 7) :=
  (batch columns_checked frame137_checked match141).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,2,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61276,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62464,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62481,![0,1,2,3,5,4]⟩,⟨62483,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62485,![0,1,2,3,4,5]⟩,⟨61275,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 49,[⟨453,5717,6,true,true,61275⟩]⟩]

theorem match142 : passed cols frame138 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 453 1) :=
  (batch columns_checked frame138_checked match142).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61165,![0,1,3,4,5,2]⟩,⟨62465,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62486,![0,1,2,4,5,3]⟩,⟨62489,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62492,![0,1,2,3,4,5]⟩,⟨61292,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61166,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61291,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 63,[⟨454,5724,0,true,true,373⟩]⟩]

theorem match143 : passed cols frame139 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 454 1) :=
  (batch columns_checked frame139_checked match143).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,2,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62458,![0,1,3,4,5,2]⟩,⟨62467,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,1,2,4,5,3]⟩,⟨62491,![0,1,2,4,5,3]⟩,⟨62492,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61296,![0,1,2,3,4,5]⟩]
        else ![⟨62256,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62485,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61295,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups144 : List Group :=
  [⟨.face 49,[⟨455,5728,0,false,false,294769⟩]⟩]

theorem match144 : passed cols frame140 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 455 1) :=
  (batch columns_checked frame140_checked match144).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61183,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61324,![0,1,2,3,4,5]⟩]
        else ![⟨62261,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61184,![0,1,3,4,5,2]⟩,⟨62472,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62493,![0,1,2,4,5,3]⟩,⟨62494,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61323,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 63,[⟨456,5733,5,false,false,192⟩]⟩]

theorem match145 : passed cols frame141 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 456 1) :=
  (batch columns_checked frame141_checked match145).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,3,4,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61360,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,3,4,5]⟩,⟨61359,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 59,[⟨457,5736,2,true,true,357⟩]⟩]

theorem match146 : passed cols frame142 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 457 1) :=
  (batch columns_checked frame142_checked match146).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,3,4,5,11],
   fun i b => (if b then ![⟨62266,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62436,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62498,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61368,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62499,![0,1,2,3,5,4]⟩,⟨62500,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61367,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups147 : List Group :=
  [⟨.face 37,[⟨458,5741,6,true,true,61367⟩]⟩]

theorem match147 : passed cols frame143 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 458 1) :=
  (batch columns_checked frame143_checked match147).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨62267,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62501,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61372,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62438,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62503,![0,1,2,3,4,5]⟩,⟨62504,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61371,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 21,[⟨459,5744,5,false,true,516⟩,⟨460,5745,6,false,false,61372⟩]⟩,
   ⟨.face 36,[⟨461,5748,5,true,true,30⟩]⟩,
   ⟨.face 38,[⟨462,5753,5,true,true,42⟩]⟩,
   ⟨.face 39,[⟨463,5756,5,true,true,48⟩]⟩]

theorem match148 : passed cols frame144 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 459 5) :=
  (batch columns_checked frame144_checked match148).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![0,1,2,3,5,4]⟩,⟨62506,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61378,![0,1,2,3,4,5]⟩]
        else ![⟨62268,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62495,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62502,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61377,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 17,[⟨464,5761,6,true,true,61377⟩]⟩,
   ⟨.face 35,[⟨465,5764,2,false,false,213⟩]⟩,
   ⟨.face 36,[⟨466,5767,2,false,false,195⟩]⟩,
   ⟨.face 38,[⟨467,5772,2,false,false,207⟩]⟩]

theorem match149 : passed cols frame145 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 464 4) :=
  (batch columns_checked frame145_checked match149).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62446,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61389,![0,1,2,3,5,4]⟩,⟨61393,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61398,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62509,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61390,![0,1,2,3,5,4]⟩,⟨61394,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61397,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 5,[⟨468,5775,6,false,false,61398⟩]⟩,
   ⟨.face 38,[⟨469,5778,6,false,false,61398⟩]⟩,
   ⟨.face 39,[⟨470,5781,6,false,false,61398⟩]⟩,
   ⟨.face 53,[⟨471,5783,4,false,false,318261⟩]⟩,
   ⟨.face 55,[⟨472,5787,4,false,false,318277⟩]⟩]

theorem match150 : passed cols frame146 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 468 5) :=
  (batch columns_checked frame146_checked match150).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,3,4,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61154,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62500,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62511,![0,1,2,4,5,3]⟩,⟨61394,![0,1,2,4,5,3]⟩,⟨61400,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61406,![0,1,2,3,4,5]⟩]
        else ![⟨62274,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61153,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61393,![0,1,2,4,5,3]⟩,⟨61399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61405,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 54,[⟨473,5793,2,true,true,320427⟩]⟩]

theorem match151 : passed cols frame147 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 473 1) :=
  (batch columns_checked frame147_checked match151).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61414,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![0,1,2,3,4,5]⟩,⟨61413,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 0,[⟨474,5794,2,true,true,3⟩]⟩,
   ⟨.face 1,[⟨475,5795,2,true,true,9⟩]⟩,
   ⟨.face 16,[⟨476,5796,2,true,true,99⟩]⟩,
   ⟨.face 24,[⟨477,5797,6,false,false,61414⟩]⟩,
   ⟨.face 59,[⟨478,5800,2,true,true,357⟩]⟩]

theorem match152 : passed cols frame148 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 474 5) :=
  (batch columns_checked frame148_checked match152).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![1,3,5,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62498,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62520,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62523,![0,1,2,3,5,4]⟩,⟨62524,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61432,![0,1,2,3,4,5]⟩]
        else ![⟨62278,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62456,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61431,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 33,[⟨481,5813,6,false,false,61432⟩]⟩,
   ⟨.face 36,[⟨482,5818,6,false,false,61432⟩]⟩,
   ⟨.face 37,[⟨483,5823,6,false,false,61432⟩]⟩,
   ⟨.face 54,[⟨484,5831,4,true,true,327195⟩,⟨485,5832,6,true,true,61431⟩]⟩,
   ⟨.face 55,[⟨486,5839,6,true,true,61431⟩]⟩]

theorem match154 : passed cols frame149 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 481 6) :=
  (batch columns_checked frame149_checked match154).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![1,3,5,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61434,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61440,![0,1,2,3,4,5]⟩]
        else ![⟨62280,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62458,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62500,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62517,![0,1,2,4,5,3]⟩,⟨62522,![0,1,2,4,5,3]⟩,⟨62524,![0,1,2,4,5,3]⟩,⟨61433,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61439,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 36,[⟨487,5845,0,true,false,329122⟩]⟩,
   ⟨.face 52,[⟨488,5850,6,false,false,61440⟩]⟩]

theorem match155 : passed cols frame150 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 487 2) :=
  (batch columns_checked frame150_checked match155).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62284,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62504,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62526,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61451,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61456,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62462,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61452,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61455,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 54,[⟨489,5855,5,true,true,138⟩]⟩]

theorem match156 : passed cols frame151 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 489 1) :=
  (batch columns_checked frame151_checked match156).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨62285,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61180,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61442,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61458,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61179,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61441,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62529,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61457,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 36,[⟨490,5858,6,true,true,61457⟩]⟩,
   ⟨.face 52,[⟨491,5861,6,true,true,61457⟩]⟩]

theorem match157 : passed cols frame152 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 490 2) :=
  (batch columns_checked frame152_checked match157).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨62287,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62506,![0,1,3,4,5,2]⟩,⟨62517,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62528,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨61460,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61466,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61459,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61465,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups158 : List Group :=
  [⟨.face 33,[⟨492,5864,6,false,false,61466⟩]⟩,
   ⟨.face 39,[⟨493,5869,2,true,true,213⟩]⟩,
   ⟨.face 48,[⟨494,5873,0,true,true,336075⟩,⟨495,5874,6,false,false,61466⟩]⟩,
   ⟨.face 51,[⟨496,5877,6,false,false,61466⟩]⟩,
   ⟨.face 52,[⟨497,5880,2,false,true,675⟩]⟩,
   ⟨.face 54,[⟨498,5885,2,true,true,303⟩]⟩]

theorem match158 : passed cols frame153 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 492 7) :=
  (batch columns_checked frame153_checked match158).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![1,4,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62470,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62541,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61526,![0,1,2,3,4,5]⟩]
        else ![⟨62296,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62503,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62537,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 46,[⟨501,5896,5,false,false,90⟩]⟩]

theorem match160 : passed cols frame154 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 501 1) :=
  (batch columns_checked frame154_checked match160).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62542,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 38,[⟨502,5897,3,true,true,232⟩]⟩,
   ⟨.face 39,[⟨503,5898,3,true,true,238⟩]⟩]

theorem match161 : passed cols frame155 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 502 2) :=
  (batch columns_checked frame155_checked match161).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![1,4,6,10,11],
   fun i b => (if b then ![⟨62299,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62473,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62540,![0,1,2,4,5,3]⟩,⟨62542,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61536,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62543,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61535,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 57,[⟨504,5902,2,true,true,353751⟩]⟩]

theorem match162 : passed cols frame156 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 504 1) :=
  (batch columns_checked frame156_checked match162).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62478,![0,2,3,4,5,1]⟩,⟨61390,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61549,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61554,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61389,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62534,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62545,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61550,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61553,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 47,[⟨505,5905,6,false,false,61554⟩]⟩]

theorem match163 : passed cols frame157 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 505 1) :=
  (batch columns_checked frame157_checked match163).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![1,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62554,![0,1,2,3,4,5]⟩,⟨61573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 0,[⟨506,5906,2,true,true,3⟩]⟩,
   ⟨.face 1,[⟨507,5907,2,true,true,9⟩]⟩,
   ⟨.face 16,[⟨508,5908,2,true,true,99⟩]⟩,
   ⟨.face 17,[⟨509,5909,2,true,true,105⟩]⟩]

theorem match164 : passed cols frame158 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 506 4) :=
  (batch columns_checked frame158_checked match164).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![1,5,7,8,10],
   fun i b => (if b then ![⟨62308,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62549,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62557,![0,1,2,3,4,5]⟩,⟨61582,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62555,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61581,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 22,[⟨510,5913,3,false,false,366173⟩]⟩]

theorem match165 : passed cols frame159 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 510 1) :=
  (batch columns_checked frame159_checked match165).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62489,![0,2,3,4,5,1]⟩,⟨61426,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61592,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61425,![0,2,3,4,5,1]⟩,⟨62533,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62555,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62559,![0,1,2,3,4,5]⟩,⟨61591,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 63,[⟨511,5918,0,false,false,373⟩]⟩]

theorem match166 : passed cols frame160 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 511 1) :=
  (batch columns_checked frame160_checked match166).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![1,5,8,10,11],
   fun i b => (if b then ![⟨62312,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62491,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61596,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62524,![0,2,3,4,5,1]⟩,⟨62535,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62557,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62559,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61595,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 54,[⟨512,5925,6,false,false,61596⟩]⟩,
   ⟨.face 55,[⟨513,5932,6,false,false,61596⟩]⟩]

theorem match167 : passed cols frame161 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 512 2) :=
  (batch columns_checked frame161_checked match167).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62318,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61452,![0,2,3,4,5,1]⟩,⟨62541,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62560,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61616,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62494,![0,2,3,4,5,1]⟩,⟨61451,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61615,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 63,[⟨514,5935,5,true,true,192⟩]⟩]

theorem match168 : passed cols frame162 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 514 1) :=
  (batch columns_checked frame162_checked match168).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61318,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62542,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61603,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61620,![0,1,2,3,4,5]⟩]
        else ![⟨62320,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61317,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62553,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61604,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 37,[⟨515,5938,6,false,false,61620⟩]⟩,
   ⟨.face 60,[⟨516,5941,3,true,true,316⟩]⟩]

theorem match169 : passed cols frame163 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 515 2) :=
  (batch columns_checked frame163_checked match169).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61460,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61622,![0,1,2,3,4,5]⟩]
        else ![⟨62321,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨61459,![0,2,3,4,5,1]⟩,⟨62543,![0,2,3,4,5,1]⟩,⟨62554,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62561,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61621,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups170 : List Group :=
  [⟨.face 41,[⟨517,5944,6,true,true,61621⟩]⟩,
   ⟨.face 56,[⟨518,5948,6,true,true,61621⟩]⟩,
   ⟨.face 63,[⟨519,5951,2,false,false,357⟩]⟩]

theorem match170 : passed cols frame164 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 517 3) :=
  (batch columns_checked frame164_checked match170).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62437,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62573,![0,1,2,3,4,5]⟩,⟨62574,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61648,![0,1,2,3,4,5]⟩]
        else ![⟨62326,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62572,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61647,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 19,[⟨520,5954,6,true,true,61647⟩]⟩,
   ⟨.face 23,[⟨521,5959,6,true,true,61647⟩]⟩,
   ⟨.face 38,[⟨522,5964,5,false,false,42⟩]⟩]

theorem match171 : passed cols frame165 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 520 3) :=
  (batch columns_checked frame165_checked match171).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨62328,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62563,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨61649,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61658,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61650,![0,1,2,3,5,4]⟩,⟨62577,![0,1,2,3,5,4]⟩,⟨62578,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61657,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 17,[⟨523,5969,6,false,false,61658⟩]⟩,
   ⟨.face 32,[⟨524,5972,1,true,true,194⟩]⟩,
   ⟨.face 34,[⟨525,5975,1,true,true,194⟩]⟩,
   ⟨.face 48,[⟨526,5980,6,false,false,61658⟩]⟩,
   ⟨.face 49,[⟨527,5983,6,false,false,61658⟩]⟩,
   ⟨.face 51,[⟨528,5986,6,false,false,61658⟩]⟩]

theorem match172 : passed cols frame166 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 523 6) :=
  (batch columns_checked frame166_checked match172).transport (by decide +kernel)

def frame167 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62566,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62581,![0,1,2,3,5,4]⟩,⟨61663,![0,1,2,3,5,4]⟩,⟨61667,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61672,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62443,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61664,![0,1,2,3,5,4]⟩,⟨61668,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 39,[⟨529,5989,6,true,true,61671⟩]⟩]

theorem match173 : passed cols frame167 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 529 1) :=
  (batch columns_checked frame167_checked match173).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover138, ``cover139, ``cover140, ``cover141, ``cover142, ``cover143, ``cover144, ``cover145, ``cover146, ``cover147, ``cover148, ``cover149, ``cover150, ``cover151, ``cover152, ``cover154, ``cover155, ``cover156, ``cover157, ``cover158, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover170, ``cover171, ``cover172, ``cover173] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame168 : Frame :=
  ⟨![2,3,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62582,![0,1,2,3,4,5]⟩,⟨62583,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62584,![0,1,2,3,4,5]⟩,⟨61694,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62447,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61693,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 35,[⟨530,5992,6,false,false,61694⟩]⟩]

theorem match174 : passed cols frame168 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 530 1) :=
  (batch columns_checked frame168_checked match174).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![2,3,5,7,11],
   fun i b => (if b then ![⟨62338,![1,2,3,4,5,0]⟩,⟨62453,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62584,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62566,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62591,![0,1,2,3,5,4]⟩,⟨62592,![0,1,2,3,5,4]⟩,⟨62593,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 35,[⟨531,5998,0,true,true,403339⟩,⟨532,5999,6,true,true,61713⟩]⟩,
   ⟨.face 54,[⟨533,6007,4,false,false,403609⟩,⟨534,6008,6,false,false,61714⟩]⟩,
   ⟨.face 55,[⟨535,6015,6,false,false,61714⟩]⟩]

theorem match175 : passed cols frame169 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 531 5) :=
  (batch columns_checked frame169_checked match175).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62460,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61739,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61744,![0,1,2,3,4,5]⟩]
        else ![⟨62345,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62574,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62595,![0,1,2,3,5,4]⟩,⟨61740,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61743,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 3,[⟨536,6018,5,false,false,24⟩]⟩,
   ⟨.face 17,[⟨537,6023,5,false,false,108⟩,⟨538,6024,6,true,true,61743⟩]⟩,
   ⟨.face 23,[⟨539,6027,6,true,true,61743⟩]⟩,
   ⟨.face 49,[⟨540,6030,6,true,true,61743⟩]⟩,
   ⟨.face 54,[⟨541,6035,5,false,false,138⟩]⟩]

theorem match176 : passed cols frame170 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 536 6) :=
  (batch columns_checked frame170_checked match176).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61754,![0,1,2,4,5,3]⟩,⟨61760,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61766,![0,1,2,3,4,5]⟩]
        else ![⟨62350,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62578,![0,1,3,4,5,2]⟩,⟨62588,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61753,![0,1,2,4,5,3]⟩,⟨61759,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61765,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 33,[⟨542,6038,1,false,false,200⟩]⟩]

theorem match177 : passed cols frame171 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 542 1) :=
  (batch columns_checked frame171_checked match177).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61205,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61667,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61774,![0,1,2,4,5,3]⟩,⟨61780,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61786,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61206,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61668,![0,1,3,4,5,2]⟩,⟨62593,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61773,![0,1,2,4,5,3]⟩,⟨61779,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61785,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 19,[⟨543,6041,6,false,false,61786⟩]⟩,
   ⟨.face 54,[⟨544,6044,6,false,false,61786⟩]⟩]

theorem match178 : passed cols frame172 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 543 2) :=
  (batch columns_checked frame172_checked match178).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨62359,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62573,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62609,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61828,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62468,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62611,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61827,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 46,[⟨545,6049,5,true,true,90⟩]⟩]

theorem match179 : passed cols frame173 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 545 1) :=
  (batch columns_checked frame173_checked match179).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61664,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62603,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62616,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61855,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61860,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62475,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61663,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61856,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61859,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 47,[⟨546,6052,6,true,true,61859⟩]⟩]

theorem match180 : passed cols frame174 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 546 1) :=
  (batch columns_checked frame174_checked match180).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![2,5,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62622,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62623,![0,1,2,3,4,5]⟩,⟨61892,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61891,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 10,[⟨547,6053,1,false,false,50⟩]⟩]

theorem match181 : passed cols frame175 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 547 1) :=
  (batch columns_checked frame175_checked match181).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61708,![0,2,3,4,5,1]⟩,⟨62602,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62624,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62627,![0,1,2,3,4,5]⟩,⟨61904,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62486,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61707,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61903,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 63,[⟨548,6058,0,true,true,373⟩]⟩]

theorem match182 : passed cols frame176 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 548 1) :=
  (batch columns_checked frame176_checked match182).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![2,5,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62593,![0,2,3,4,5,1]⟩,⟨62604,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62626,![0,1,2,4,5,3]⟩,⟨62627,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61908,![0,1,2,3,4,5]⟩]
        else ![⟨62374,![1,2,3,4,5,0]⟩,⟨62488,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62621,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61907,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 54,[⟨549,6065,6,true,true,61907⟩]⟩]

theorem match183 : passed cols frame177 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 549 1) :=
  (batch columns_checked frame177_checked match183).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62493,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61740,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61930,![0,1,2,3,4,5]⟩]
        else ![⟨62379,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61739,![0,2,3,4,5,1]⟩,⟨62611,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62628,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 63,[⟨550,6068,5,false,false,192⟩]⟩]

theorem match184 : passed cols frame178 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 550 1) :=
  (batch columns_checked frame178_checked match184).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨62383,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61760,![0,2,3,4,5,1]⟩,⟨62614,![0,2,3,4,5,1]⟩,⟨62623,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61935,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61759,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61936,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 25,[⟨551,6071,1,true,true,152⟩]⟩,
   ⟨.face 41,[⟨552,6074,6,false,false,61944⟩]⟩,
   ⟨.face 56,[⟨553,6077,6,false,false,61944⟩]⟩]

theorem match185 : passed cols frame179 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 551 3) :=
  (batch columns_checked frame179_checked match185).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![3,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62630,![0,1,2,3,4,5]⟩,⟨61960,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62562,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61959,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 4,[⟨554,6078,1,false,false,26⟩]⟩,
   ⟨.face 20,[⟨555,6079,6,true,true,61959⟩]⟩,
   ⟨.face 21,[⟨556,6080,6,true,true,61959⟩]⟩,
   ⟨.face 28,[⟨557,6081,1,false,false,170⟩]⟩,
   ⟨.face 37,[⟨558,6084,6,true,true,61959⟩]⟩,
   ⟨.face 53,[⟨559,6087,6,true,true,61959⟩]⟩]

theorem match186 : passed cols frame180 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 554 6) :=
  (batch columns_checked frame180_checked match186).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![3,4,5,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62495,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62629,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61962,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62563,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62630,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61961,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 34,[⟨560,6091,1,true,true,471739⟩]⟩]

theorem match187 : passed cols frame181 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 560 1) :=
  (batch columns_checked frame181_checked match187).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![3,4,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62634,![0,1,2,3,5,4]⟩,⟨62635,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61970,![0,1,2,3,4,5]⟩]
        else ![⟨62385,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62566,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62629,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62633,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61969,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 36,[⟨561,6096,6,false,false,61970⟩]⟩]

theorem match188 : passed cols frame182 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 561 1) :=
  (batch columns_checked frame182_checked match188).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![3,4,6,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨62501,![1,2,3,4,5,0]⟩,⟨62572,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62638,![0,1,2,3,4,5]⟩,⟨62639,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61982,![0,1,2,3,4,5]⟩]
        else ![⟨62387,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61981,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups189 : List Group :=
  [⟨.face 23,[⟨562,6099,6,true,true,61981⟩]⟩]

theorem match189 : passed cols frame183 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 562 1) :=
  (batch columns_checked frame183_checked match189).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨62388,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62629,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61988,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62502,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62640,![0,1,2,3,5,4]⟩,⟨62641,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61987,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 19,[⟨563,6104,6,false,false,61988⟩]⟩,
   ⟨.face 33,[⟨564,6107,2,true,true,201⟩]⟩,
   ⟨.face 34,[⟨565,6110,6,false,false,61988⟩]⟩,
   ⟨.face 55,[⟨566,6113,6,false,false,61988⟩]⟩]

theorem match190 : passed cols frame184 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 563 4) :=
  (batch columns_checked frame184_checked match190).transport (by decide +kernel)

def frame185 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61649,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62642,![0,1,2,3,5,4]⟩,⟨62643,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61994,![0,1,2,3,4,5]⟩]
        else ![⟨62389,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61650,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62630,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61993,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame185_checked : validFrame frame185 = true := by decide +kernel

def groups191 : List Group :=
  [⟨.face 5,[⟨567,6116,1,false,false,32⟩,⟨568,6117,6,false,false,61994⟩]⟩,
   ⟨.face 55,[⟨569,6120,1,true,false,704⟩,⟨570,6121,6,true,true,61993⟩]⟩]

theorem match191 : passed cols frame185 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 567 4) :=
  (batch columns_checked frame185_checked match191).transport (by decide +kernel)

def frame186 : Frame :=
  ⟨![3,4,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62506,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62641,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61998,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62578,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62643,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61997,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame186_checked : validFrame frame186 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 0,[⟨571,6126,6,false,false,61998⟩]⟩]

theorem match192 : passed cols frame186 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 571 1) :=
  (batch columns_checked frame186_checked match192).transport (by decide +kernel)

def frame187 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨62509,![1,2,3,4,5,0]⟩,⟨62581,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62001,![0,1,2,3,5,4]⟩,⟨62005,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62010,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62633,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62002,![0,1,2,3,5,4]⟩,⟨62006,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62009,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame187_checked : validFrame frame187 = true := by decide +kernel

def groups193 : List Group :=
  [⟨.face 34,[⟨572,6129,0,true,true,205⟩]⟩,
   ⟨.face 35,[⟨573,6132,0,true,true,205⟩]⟩,
   ⟨.face 37,[⟨574,6135,0,true,true,217⟩]⟩,
   ⟨.face 54,[⟨575,6137,4,false,false,483905⟩]⟩]

theorem match193 : passed cols frame187 groups193 = true := by decide +kernel

theorem cover193 : Covers (List.range' 572 4) :=
  (batch columns_checked frame187_checked match193).transport (by decide +kernel)

def frame188 : Frame :=
  ⟨![3,5,6,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨62586,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62040,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62649,![0,1,2,3,4,5]⟩,⟨62039,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame188_checked : validFrame frame188 = true := by decide +kernel

def groups194 : List Group :=
  [⟨.face 4,[⟨576,6138,6,false,false,62040⟩]⟩,
   ⟨.face 12,[⟨577,6139,1,true,true,74⟩]⟩,
   ⟨.face 13,[⟨578,6140,6,false,false,62040⟩]⟩,
   ⟨.face 28,[⟨579,6141,1,true,true,170⟩,⟨580,6142,6,false,false,62040⟩]⟩,
   ⟨.face 29,[⟨581,6143,6,false,false,62040⟩]⟩,
   ⟨.face 37,[⟨582,6146,6,false,false,62040⟩]⟩]

theorem match194 : passed cols frame188 groups194 = true := by decide +kernel

theorem cover194 : Covers (List.range' 576 7) :=
  (batch columns_checked frame188_checked match194).transport (by decide +kernel)

def frame189 : Frame :=
  ⟨![3,5,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62647,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62046,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62588,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62649,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62045,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame189_checked : validFrame frame189 = true := by decide +kernel

def groups195 : List Group :=
  [⟨.face 0,[⟨583,6151,6,false,false,62046⟩]⟩]

theorem match195 : passed cols frame189 groups195 = true := by decide +kernel

theorem cover195 : Covers (List.range' 583 1) :=
  (batch columns_checked frame189_checked match195).transport (by decide +kernel)

def frame190 : Frame :=
  ⟨![3,5,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62633,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62650,![0,1,2,3,5,4]⟩,⟨62651,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62054,![0,1,2,3,4,5]⟩]
        else ![⟨62397,![1,2,3,4,5,0]⟩,⟨62520,![1,2,3,4,5,0]⟩,⟨62591,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62645,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62053,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame190_checked : validFrame frame190 = true := by decide +kernel

def groups196 : List Group :=
  [⟨.face 35,[⟨584,6158,6,false,false,62054⟩]⟩,
   ⟨.face 54,[⟨585,6162,4,true,true,495647⟩]⟩]

theorem match196 : passed cols frame190 groups196 = true := by decide +kernel

theorem cover196 : Covers (List.range' 584 2) :=
  (batch columns_checked frame190_checked match196).transport (by decide +kernel)

def frame191 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨62404,![1,2,3,4,5,0]⟩,⟨61441,![1,2,3,4,5,0]⟩,⟨61735,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62645,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61442,![1,2,3,4,5,0]⟩,⟨61736,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62652,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62079,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame191_checked : validFrame frame191 = true := by decide +kernel

def groups197 : List Group :=
  [⟨.face 63,[⟨586,6165,4,false,false,287⟩]⟩]

theorem match197 : passed cols frame191 groups197 = true := by decide +kernel

theorem cover197 : Covers (List.range' 586 1) :=
  (batch columns_checked frame191_checked match197).transport (by decide +kernel)

def frame192 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨62406,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62641,![0,2,3,4,5,1]⟩,⟨62647,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62082,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62088,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62528,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame192_checked : validFrame frame192 = true := by decide +kernel

def groups198 : List Group :=
  [⟨.face 35,[⟨587,6168,6,false,false,62088⟩]⟩,
   ⟨.face 39,[⟨588,6171,2,true,true,213⟩]⟩,
   ⟨.face 49,[⟨589,6174,6,false,false,62088⟩]⟩,
   ⟨.face 50,[⟨590,6177,6,false,false,62088⟩]⟩,
   ⟨.face 54,[⟨591,6183,2,true,true,303⟩,⟨592,6184,6,false,false,62088⟩]⟩]

theorem match198 : passed cols frame192 groups198 = true := by decide +kernel

theorem cover198 : Covers (List.range' 587 6) :=
  (batch columns_checked frame192_checked match198).transport (by decide +kernel)

def frame193 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61753,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62096,![0,1,2,3,4,5]⟩]
        else ![⟨62408,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61754,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62643,![0,2,3,4,5,1]⟩,⟨62649,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62089,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame193_checked : validFrame frame193 = true := by decide +kernel

def groups199 : List Group :=
  [⟨.face 21,[⟨593,6187,1,false,false,128⟩]⟩,
   ⟨.face 37,[⟨594,6190,6,true,true,62095⟩]⟩,
   ⟨.face 39,[⟨595,6193,1,false,false,224⟩]⟩,
   ⟨.face 52,[⟨596,6196,6,true,true,62095⟩]⟩,
   ⟨.face 54,[⟨597,6199,1,true,false,698⟩]⟩]

theorem match199 : passed cols frame193 groups199 = true := by decide +kernel

theorem cover199 : Covers (List.range' 593 5) :=
  (batch columns_checked frame193_checked match199).transport (by decide +kernel)

def frame194 : Frame :=
  ⟨![4,5,6,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62656,![0,1,2,3,4,5]⟩,⟨62120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨62598,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame194_checked : validFrame frame194 = true := by decide +kernel

def groups200 : List Group :=
  [⟨.face 29,[⟨598,6200,6,true,true,62119⟩]⟩]

theorem match200 : passed cols frame194 groups200 = true := by decide +kernel

theorem cover200 : Covers (List.range' 598 1) :=
  (batch columns_checked frame194_checked match200).transport (by decide +kernel)

def frame195 : Frame :=
  ⟨![4,5,7,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62631,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62659,![0,1,2,3,4,5]⟩,⟨62130,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62658,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨62129,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame195_checked : validFrame frame195 = true := by decide +kernel

def groups201 : List Group :=
  [⟨.face 46,[⟨599,6203,6,false,false,62130⟩]⟩]

theorem match201 : passed cols frame195 groups201 = true := by decide +kernel

theorem cover201 : Covers (List.range' 599 1) :=
  (batch columns_checked frame195_checked match201).transport (by decide +kernel)

def frame196 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62539,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62665,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62158,![0,1,2,3,4,5]⟩]
        else ![⟨62417,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62640,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62654,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame196_checked : validFrame frame196 = true := by decide +kernel

def groups202 : List Group :=
  [⟨.face 42,[⟨600,6206,6,true,true,62157⟩]⟩]

theorem match202 : passed cols frame196 groups202 = true := by decide +kernel

theorem cover202 : Covers (List.range' 600 1) :=
  (batch columns_checked frame196_checked match202).transport (by decide +kernel)

def frame197 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62001,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62659,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62169,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62174,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨62545,![1,2,3,4,5,0]⟩,⟨62616,![1,2,3,4,5,0]⟩,⟨62002,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62170,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62173,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame197_checked : validFrame frame197 = true := by decide +kernel

def groups203 : List Group :=
  [⟨.face 44,[⟨601,6209,6,true,true,62173⟩]⟩]

theorem match203 : passed cols frame197 groups203 = true := by decide +kernel

theorem cover203 : Covers (List.range' 601 1) :=
  (batch columns_checked frame197_checked match203).transport (by decide +kernel)

def frame198 : Frame :=
  ⟨![5,7,8,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62047,![1,2,3,4,5,0]⟩,⟨62658,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62671,![0,1,2,3,4,5]⟩,⟨62202,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62555,![1,2,3,4,5,0]⟩,⟨62624,![1,2,3,4,5,0]⟩,⟨62048,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62201,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame198_checked : validFrame frame198 = true := by decide +kernel

def groups204 : List Group :=
  [⟨.face 63,[⟨602,6212,0,true,true,373⟩]⟩]

theorem match204 : passed cols frame198 groups204 = true := by decide +kernel

theorem cover204 : Covers (List.range' 602 1) :=
  (batch columns_checked frame198_checked match204).transport (by decide +kernel)

def frame199 : Frame :=
  ⟨![5,7,8,9,11],
   fun i b => (if b then ![⟨62425,![1,2,3,4,5,0]⟩,⟨62556,![1,2,3,4,5,0]⟩,⟨62625,![1,2,3,4,5,0]⟩,⟨62650,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62667,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62659,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62671,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62203,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame199_checked : validFrame frame199 = true := by decide +kernel

def groups205 : List Group :=
  [⟨.face 46,[⟨603,6216,4,false,false,538045⟩]⟩]

theorem match205 : passed cols frame199 groups205 = true := by decide +kernel

theorem cover205 : Covers (List.range' 603 1) :=
  (batch columns_checked frame199_checked match205).transport (by decide +kernel)

def frame200 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62432,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨62081,![1,2,3,4,5,0]⟩,⟨62665,![1,2,3,4,5,0]⟩,⟨62669,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62561,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62082,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame200_checked : validFrame frame200 = true := by decide +kernel

def groups206 : List Group :=
  [⟨.face 42,[⟨604,6221,6,false,false,62218⟩]⟩,
   ⟨.face 43,[⟨605,6224,6,false,false,62218⟩]⟩,
   ⟨.face 58,[⟨606,6227,6,false,false,62218⟩]⟩]

theorem match206 : passed cols frame200 groups206 = true := by decide +kernel

theorem cover206 : Covers (List.range' 604 3) :=
  (batch columns_checked frame200_checked match206).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180, ``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188, ``cover189, ``cover190, ``cover191, ``cover192, ``cover193, ``cover194, ``cover195, ``cover196, ``cover197, ``cover198, ``cover199, ``cover200, ``cover201, ``cover202, ``cover203, ``cover204, ``cover205, ``cover206] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section SumComplete1355
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumStress1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1355_00
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked1355_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch1355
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
  (Covers.append (Covers.append (Covers.append (Covers.append cover192 cover193) (Covers.append cover194 cover195)) (Covers.append (Covers.append cover196 cover197) (Covers.append cover198 cover199))) (Covers.append (Covers.append (Covers.append cover200 cover201) (Covers.append cover202 cover203)) (Covers.append (Covers.append cover204 cover205) (Covers.append cover206 cover207))))

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered packet3_covered)) (Covers.append (Covers.append packet4_covered packet5_covered) (Covers.append packet6_covered (Covers.append packet7_covered packet8_covered))))

theorem complete : Covers (List.range 609) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch1355

-- cert36 section MultiArith1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete1355

/-! Interpret the four determinant blocks of the point 1355 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary1355 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup1355.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup1355.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace1355.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts1355.bindings base B r
  have low' : Trace414.Low (MinorProducts1355.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts1355.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts1355.truth base B r,MinorProducts1355.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts1355.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace1355.sound prod
    (SumBatch1355.all SumBatch1355.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section MultiEnd1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith1355

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace1355
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x5e9c72c20,0x440430c00) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace1355

-- cert36 section Point1355Section
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio1355Keys
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd1355

/-! Qualitative permanence for all 24 signed applications of point 1355.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point1355Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio1355Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace1355.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem twenty_four :
    keys.length = 24 ∧ keys.Nodup ∧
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
      (fun _ _ => Or.inr rfl) cycles MultiTrace1355.required _ h)

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``twenty_four, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point1355Section

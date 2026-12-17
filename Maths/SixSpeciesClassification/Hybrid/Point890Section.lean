import Maths.SixSpeciesClassification.Hybrid.DirectRefute890
import Maths.SixSpeciesClassification.Hybrid.TraceBlocks
import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest
import Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
import Maths.SixSpeciesClassification.Hybrid.Trace414Real
import Maths.SixSpeciesClassification.Hybrid.WallClauses
import Maths.SixSpeciesClassification.Hybrid.MinorProducts
import Maths.SixSpeciesClassification.Hybrid.MinorAtoms
import Maths.SixSpeciesClassification.Hybrid.PortfolioDirectKeys

-- cert36 section MultiRefute890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks

/-! The point 890 reverse unit propagation certificate.
Both branches of the original query remain. There is no portfolio premise. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section MultiPrefix890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiRefute890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeCore

/-! All retained input blocks, in LRAT order. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def weak : Clauses := raw.take 2432
def cramer : Clauses := (raw.drop 2432).take 253
def walls : Clauses := (raw.drop 2685).take 95
def columns : Clauses := (raw.drop 2780).take 205
def incidence : Clauses := (raw.drop 2985).take 2216
def gains : Clauses := (raw.drop 5201).take 559
def ordered : Clauses := raw.drop 5760
def arithmetic : Clauses := cramer ++ (walls ++ (columns ++ incidence))

theorem sizes : raw.length = 6490 ∧
    weak.length = 2432 ∧
    cramer.length = 253 ∧
    walls.length = 95 ∧
    columns.length = 205 ∧
    incidence.length = 2216 ∧
    gains.length = 559 ∧
    ordered.length = 730 := by
  have total : raw.length = 6490 := by decide +kernel
  simp [weak,cramer,walls,columns,incidence,gains,ordered,total]

theorem assemble {v : Nat → Prop}
    (h0 : All v weak)
    (h1 : All v cramer)
    (h2 : All v walls)
    (h3 : All v columns)
    (h4 : All v incidence)
    (h5 : All v gains)
    (h6 : All v ordered) : All v raw := by
  refine join 2432 h0 ?_
  refine join 253 h1 ?_
  rw [List.drop_drop]
  refine join 95 h2 ?_
  rw [List.drop_drop]
  refine join 205 h3 ?_
  rw [List.drop_drop]
  refine join 2216 h4 ?_
  rw [List.drop_drop]
  refine join 559 h5 ?_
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section MultiGraph890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeGainTest

/-! Bind the weak and strict graph blocks to their exact positions in
the retained formula. The origin file supplies suggestions only. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
open TraceBlocks (All)
open LastThree.Masks
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Elab Command in
run_cmd do
  let data := include_str "../../../research/six-species-classification/multi/890.origins"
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

end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section MultiDirect890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic

/-! The retained weak, strict, arithmetic and prefix clauses already exclude
both alternatives of the failed wall test. There is no portfolio premise. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiDirect890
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
    (arith : Core.Arithmetic (0x763c98420,0x440c10400) table arithmetic)
    (impossible : ∀ v, ¬ All v raw) : WallInput.Required (0x763c98420,0x440c10400) := by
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
end Maths.SixSpeciesClassification.Hybrid.MultiDirect890

-- cert36 section MultiTrace890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiDirect890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiGraph890

/-! Direct wall proof at point 890. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def layout : Core.Layout := ⟨62545,524106,571989,by decide,by decide,by decide⟩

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
    (arith : Core.Arithmetic (0x763c98420,0x440c10400) t arithmetic) :
    WallInput.Required (0x763c98420,0x440c10400) :=
  MultiDirect890.required layout graph_sound gains_sound short blocks_checked free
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section MultiCramer890
-- Generated by generate.py from the portfolio core at 890 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiPrefix890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Each page stores up to 64 entries in little-endian order.
Each entry encodes the six sorted labels in base 13 and a polarity bit.
The link checker verifies the decoded meaning at each use. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorDictionary890
open Coverage.Points (Key)
open MinorLinks (Dictionary Meaning)
noncomputable section

def key : Key := (0x763c98420,0x440c10400)

private def page (p : Nat) : Nat :=
  if p < 16 then
    if p < 8 then
      if p < 4 then
        if p < 2 then
          if p < 1 then
            0x8c2ad842841f92abc2490509923c3148957891cca04825e7915d0f47b65692a32d48fc7492339c488ce391c40b481d5291547a47adc18baa1d42036490e4e9473e30929a9848f3df922b0748844e91bb764814bd914be547a52c8ba18841facf90dc5447359b92920348eb4a922272487bb991b2e1480c28914350479c9790642e46bd758ff49d464de492896e48e2b59219dd48732491aa4c4803938bffef425936913abb47940290cb2a472471905b9946b4e08fec0846454f8f7c7745d5be
          else
            0x924e0448a74b92b500490e4792456f489eb691d5de482f258c2b814284c892ac6b4905b2923cda48962191cd49482690915db847b6ff92a3d648fd1d923445488d8c91c4b4481dfb91552347ae6a90e592473ed9929b4148f488922bb04884f791bc1f481566914c8e47a5d590dcfd4736449292ac48ebf392231b487c6291b38a480cd19143f9479d409064d746be1e8ff546464e8d92c581491ec892bcec491633924d5b48a6a292b457490d9e9244c6489e0d8c9a6942f3b091d535482e7c
        else
          if p < 3 then
            0x92c82549216c92bf904918d7924fff48a94692b6fb49104292476a48a0b191d7d948312092ae664907ad91cf4448288b915fb347b8fa92c77c4920c392bee749182e924f5648a89d92b652490f999246c148a00891d73048307792adbd49070491ce9b4827e2915f0a47b85192c6d349201a92be3e491785924ead48a7f492b5a9490ef0924618489f5f91d687482fce92a47f48fdc691c55d481ea49155cc47af13929bea48f53191bcc848160f914d3747a67e92c62a491f7192bd954916dc
          else
            0x923ce748962e91cd5648269d8c22f9427c40915dc547b70c92a3e348fd2a923452488d9991c4c1481e088670073cc94e91553047ae7790e59f473ee6929b4e48f495922bbd48850491bc2c4815738667723cc0b9914c9b47a5e290dd0a4736519292b948ec00922328487c6f91b397480cde90d475472dbc9064e446be2b8ff553464e9a92ca2049236792c9774922be92c0e2491a2992515148aa9892c8ce49221592c0394919809250a848a9ef92b7a44910eb92481348a15a91d8824831c9
      else
        if p < 6 then
          if p < 5 then
            0x923e3948978091cea84827ef915f1747b85e8bb4ba420e0192c6e049202792be4b491792924eba48a80192b5b6490efd924625489f6c91d694482fdb92ad21490668923d904896d791cdff482746915e6e47b7b592a48c48fdd39234fb488e4291c56a481eb19155d947af2090e648473f8f929bf748f53e922c664885ad91bcd548161c914d4447a68b90ddb34736fa92c637491f7e92bda24916e9924e1148a7588ca3b442fcfb92b50d490e5492457c489ec391d5eb482f3292ac784905bf
          else
            0x9250b548a9fc92b7b14910f892482048a1678c9dc342f70a91d88f4831d68c2e3242877992c83249217992bf9d4918e492500c48a9538ca5af42fef692b70849104f92477748a0be8c9d1a42f66191d7e648312d8c2d894286d086832c3cdc7392ae734907ba923ee248982991cf51482898915fc047b9078bb563420eaa92c7894920d092bef449183b924f6348a8aa8ca50642fe4d92b65f490fa69246ce48a0158c9c7142f5b891d73d4830848c2ce04286278682833cdbca92adca490711
        else
          if p < 7 then
            0x8682903cdbd792add749071e923e4648978d91ceb54827fc915f2447b86b92c6ed49203492be5849179f924ec748a80e92b5c3490f0a924632489f7991d6a1482fe892ad2e490675923d9d4896e491ce0c482753915e7b47b7c292a49948fde0923508488e4f91c577481ebe9155e647af2d90e655473f9c929c0448f54b922c734885ba91bce2481629914d5147a69890ddc047370792ca2d49237492c9844922cb92c0ef491a3692515e48aaa58ca70143004892c8db49222292c04649198d
          else
            0x915f3147b87892ca3a49238192c9914922d892c0fc491a4392516b48aab28ca70e43005592c8e849222f92c05349199a9250c248aa0992b7be49110592482d48a17491d89c4831e38c2e3f42878692c83f49218692bfaa4918f192501948a9608ca5bc42ff0392b71549105c92478448a0cb91d7f348313a8683393cdc8092ae804907c7923eef48983691cf5e4828a5915fcd47b91492c7964920dd92bf01491848924f7048a8b78ca51342fe5a92b66c490fb39246db48a02291d74a483091
    else
      if p < 12 then
        if p < 10 then
          if p < 9 then
            0x92c06d4919b49250dc48aa2392b7d849111f92484748a18e91d8b64831fd92ca4749238e92c99e4922e592c109491a5092517848aabf92c8f549223c92c0604919a79250cf48aa1692b7cb49111292483a48a18191d8a94831f092c84c49219392bfb74918fe92502648a96d92b72249106992479148a0d891d80048314792ae8d4907d491cf6b4828b2915fda47b92192c7a34920ea92bf0e491855924f7d48a8c492b679490fc09246e848a02f91d75748309e92ade449072b91cec2482809
          else
            0x91bc2d481574914c9c47a5e390dd0b473652906d7a46c6c19292ba48ec01922329487c708c78cc42d21391b398480cdf9064e546be2c8ff554464e9b92ca7b4923c292ca6e4923b592c9c549230c92c130491a7792519f48aae692ca614923a892c9b84922ff92c123491a6a92519248aad98ca73543007c92c90f49225692c07a4919c19250e948aa3092b7e549112c92485448a19b91d8c348320a92ca5449239b92c9ab4922f292c116491a5d92518548aacc8ca72843006f92c902492249
        else
          if p < 11 then
            0x924626489f6d8c9bc942f51091d695482fdc92a48d48fdd49234fc488e4391c56b481eb29155da47af21929bf848f53f922c674885ae91bcd648161d914d4547a68c906e2346c76a92c638491f7f92bda34916ea924e1248a7598ca3b542fcfc92b50e490e5592457d489ec48c9b2042f46791d5ec482f3392ac794905c0923ce848962f8c928b42ebd291cd5748269e92a3e448fd2b923453488d9a91c4c2481e098c1a654273ac91553147ae7890e5a0473ee7929b4f48f496922bbe488505
          else
            0x92500d48a95492b70949105092477848a0bf8c9d1b42f66291d7e748312e8c2d8a4286d192ae744907bb923ee348982a91cf52482899915fc147b90892c78a4920d192bef549183c924f6448a8ab92b660490fa79246cf48a0168c9c7242f5b991d73e48308592adcb490712923e3a48978191cea94827f0915f1847b85f92a53648fe7d9235a5488eec91c614481f5b91568347afca8bac2642056d90e6f247403992c6e149202892be4c491793924ebb48a8028ca45e42fda592b5b7490efe
      else
        if p < 14 then
          if p < 13 then
            0x91569047afd790e6ff47404692c6ee49203592be594917a0924ec848a80f92b5c4490f0b924633489f7a8c9bd642f51d91d6a2482fe992a49a48fde1923509488e5091c578481ebf9155e747af2e929c0548f54c922c744885bb914d5247a699906e3046c77792ca2e49237592c9854922cc92c0f0491a3792515f48aaa68ca70243004992c8dc49222392c04749198e9250b648a9fd8ca65942ffa092b7b24910f992482148a1688c9dc442f70b91d8904831d792c83349217a92bf9e4918e5
          else
            0x92516c48aab38ca70f43005692c8e949223092c05449199b9250c348aa0a92b7bf49110692482e48a1758c9dd142f71891d89d4831e492c84049218792bfab4918f292501a48a96192b71649105d92478548a0cc91d7f448313b8c2d974286de92ae814907c8923ef048983791cf5f4828a6915fce47b91592c7974920de92bf02491849924f7148a8b892b66d490fb49246dc48a02391d74b48309292add849071f923e4748978e915f2547b86c92a54348fe8a9235b2488ef991c621481f68
        else
          if p < 15 then
            0x92c85a4921a192bfc549190c92503448a97b92b73049107792479f48a0e691d80e48315592ae9b4907e291cf794828c0915fe847b92f92ca4849238f92c99f4922e692c10a491a5192517948aac08ca71c43006392c84d49219492bfb84918ff92502748a96e92b72349106a92479248a0d991d80148314892c7a44920eb92bf0f491856924f7e48a8c592b67a490fc19246e948a03091d75848309f92a55048fe9791c62e481f7591569d47afe492ca3b49238292c9924922d992c0fd491a44
          else
            0x90e657473f9e929c0648f54d922c754885bc91bce448162b90ddc2473709906e3146c77892ca7c4923c392ca6f4923b692c9c649230d92c131491a789251a048aae78ca74343008a92ca624923a992c9b949230092c124491a6b92519348aada92c91049225792c07b4919c29250ea48aa3192b7e649112d92485548a19c91d8c448320b92ca5549239c92c9ac4922f392c117491a5e92518648aacd92c90349224a92c06e4919b59250dd48aa2492b7d949112092484848a18f91d8b74831fe
  else
    if p < 24 then
      if p < 20 then
        if p < 18 then
          if p < 17 then
            0x923ef148983891cf604828a78c2503427e4a915fcf47b91692c7984920df92bf0349184a924f7248a8b98ca51542fe5c92b66e490fb59246dd48a02491d74c48309392add9490720923e4848978f91ceb74827fe915f2647b86d92a54448fe8b9235b3488efa91c622481f698671683ccaaf91569147afd890e70047404792c6ef49203692be5a4917a1924ec948a8108ca46c42fdb392ad30490677923d9f4896e68c934242ec8991ce0e48275592a49b48fde292350a488e5191c579481ec0
          else
            0x9246ea48a03191d7594830a092ade649072d923e5548979c91cec448280b915f3347b87a92a55148fe989235c0488f0791c62f481f7691569e47afe590e70d47405492ca3c49238392c9934922da92c0fe491a4592516d48aab48ca71043005792c8ea49223192c05549199c9250c448aa0b8ca66742ffae92b7c049110792482f48a1768c9dd242f71991d89e4831e592c84149218892bfac4918f392501b48a9628ca5be42ff0592b71749105e92478648a0cd91d7f548313c92ae824907c9
        else
          if p < 19 then
            0x92ae9c4907e3923f0b48985291cf7a4828c1915fe947b9308bb58c420ed392ca4949239092c9a04922e792c10b491a5292517a48aac18ca71d43006492c8f749223e92c0624919a99250d148aa188ca67442ffbb92b7cd49111492483c48a1838c9ddf42f72691d8ab4831f292c84e49219592bfb949190092502848a96f92b72449106b92479348a0da91d80248314992ae8f4907d6923efe48984591cf6d4828b4915fdc47b92392c7a54920ec92bf10491857924f7f48a8c692b67b490fc2
          else
            0x92519448aadb8ca73743007e92c91149225892c07c4919c39250eb48aa3292b7e749112e92485648a19d8c9df942f74091d8c548320c8c2e684287af92ca5649239d92c9ad4922f492c118491a5f92518748aace8ca72a43007192c90449224b92c06f4919b69250de48aa2592b7da49112192484948a1908c9dec42f73391d8b84831ff92c85b4921a292bfc649190d92503548a97c8ca5d842ff1f92b7314910789247a048a0e78c9d4342f68a91d80f4831568c2db24286f98683553cdc9c
      else
        if p < 22 then
          if p < 21 then
            0x92bfba49190192502948a97092b72549106c92479448a0db91d80348314a92ae904907d7923eff48984691cf6e4828b5915fdd47b92492c7a64920ed92bf11491858924f8048a8c792b67c490fc39246eb48a03291d75a4830a192ade749072e923e5648979d915f3447b87b92a55248fe999235c1488f0891c630481f7791569f47afe690e70e47405592ca7d4923c492ca704923b792c9c749230e92c132491a799251a148aae88ca74443008b92ca634923aa92c9ba49230192c125491a6c
          else
            0x8ca72b43007292c90549224c92c0704919b79250df48aa2692b7db49112292484a48a19191d8b948320092c85c4921a392bfc749190e92503648a97d8ca5d942ff2092b7324910799247a148a0e891d8104831578683563cdc9d92ae9d4907e4923f0c48985391cf7b4828c2915fea47b93192ca4a49239192c9a14922e892c10c491a5392517b48aac28ca71e43006592c8f849223f92c0634919aa9250d248aa1992b7ce49111592483d48a1848c9de042f72791d8ac4831f392c84f492196
        else
          if p < 23 then
            0x91d8ba48320192c85d4921a492bfc849190f92503748a97e92b73349107a9247a248a0e991d81148315892ae9e4907e591cf7c4828c3915feb47b93292ca7e4923c592ca714923b892c9c849230f92c133491a7a9251a248aae98ca74543008c92ca644923ab92c9bb49230292c126491a6d92519548aadc8ca73843007f92c91249225992c07d4919c49250ec48aa3392b7e849112f92485748a19e91d8c648320d8c2e694287b092ca5749239e92c9ae4922f592c119491a6092518848aacf
          else
            0x8ca73a43008192c91449225b92c07f4919c69250ee48aa3592b7ea49113192485948a1a091d8c848320f92ca7f4923c692ca724923b992c9c949231092c134491a7b9251a348aaea8ca74643008d92ca654923ac92c9bc49230392c127491a6e92519648aadd92c91349225a92c07e4919c59250ed48aa3492b7e949113092485848a19f91d8c748320e92ca5849239f92c9af4922f692c11a491a6192518948aad092c90649224d92c0714919b89250e048aa2792b7dc49112392484b48a192
    else
      if p < 28 then
        if p < 26 then
          if p < 25 then
            0x85f72b804cce418b3e7fdd3d308c2742d15c3cb76e41f23a85ee96369d804113187f65173014018a4a40794b2986559241e9a585e6013694eb417a1485767036255a410a833b602635b5c9300b6c2a610f8a41ab7eecf17942947398378427bd34d6a76d7e4992ca824923c992ca814923c892ca744923bb92c9cb49231292c136491a7d9251a548aaec92ca804923c792ca734923ba92c9ca49231192c135491a7c9251a448aaeb92ca664923ad92c9bd49230492c128491a6f92519748aade
          else
            0x42f6544286c33cdc66427e2e8bb55636b9e342fe408c9c648c2cd38c243e420df4805ff342fd978c9bbb8681cd8c1b004204b68056b5426bb28ba2da8ca3a73cda6b8c927d427c33420ca28608fe36b7e842e32f42739e42040d3c59b036af5341947c7a3c1e8c81538c11c28ba231804d778b32a0308cd08c78be42627485ef3f369e298aba7a3014aa40a4303cd9c242eb1b8c22433cd12d420bf986085536b73f8c893f8c19ae866f513c590736aeaa8b3a8c363f197a3b7542d9f1426a60
        else
          if p < 27 then
            0x427d92860a5d8060008ca45d42f50f42857e8681da42ec7a3cd28c420d588609b436b89e42e3e54274543cc9f786011f8056c28b3beb3640787a3cd48c82098c127886681b3c51d136a774418c9d308d8642f4664284d586813186789c420caf86090b36b7f542e33c4273ab8600768056198b3b428590e57fe6887a3c2b8c81608c11cf3c512836a6cb418bf436373a308cdd42d212426281865edd3bd9027fd55e3b697135bf1474111384a0997ef63c42ff928c9db642876c8683c88ca5a2
          else
            0x8c9df78c2e668684098ca67f42f7314287a04300628ca67242f7243cdd368ca5c942f67b4286ea3cdc8d8c250e420ec48060c342fe678c9c8b8c2cfa86829d427dac8bb4d442ffac8683e242f66e4286dd42edd9427e48420eb73c645a36b9fd8c9c7e8c2ced8c93e98c24588bb4c780600d42fdb142f51c42858b8681e78c9340427cf68609c136b8ab8c8aab8c1b1a86012c8056cf41953f7a3ce142db5d426bcc3c51de36a7818b33638683d58c94858c24f4867a973c644d36b9f042ed23
      else
        if p < 30 then
          if p < 29 then
            0x42edcd8c24f53cd3df420eab860b0736b9f18ca5074286288682848c93dd427d938679ef8bb4bb3c63a58c8b488c1bb73c5b1036b0b38b3c953641227a3d7e8c2c383cdb228c8a9f8670b18bab7d3c5a678056c342db518c12793cc16341fc2f85f88b8ac3c679c4af8c2b8f3cda798c22fa3cd1e43cc94f8baad43c59be80561a8b3b433bea2d7fe68942daa8426b1786677341fb8685f7e2418bf58588518ac31d7f6e6379c4067419a98c093b3cb82585102b35bf158a4af73af9e142ffd3
          else
            0x3be24f8519777f6f1a8ca68d42f73f8c2e673cdd5143007042ffc78c9deb4287a18683fd42ff1e8c9d428c2db18c251c420ed28060d142ff118c9d358683478ca52142f5d38c2cfb3cdbe58c1bd14205878ca6668c2e403cdd2a8ca5bd3cdc818c9493427e49420eb8860b1436b9fe42fe5b42f5c642863586829142ed318bb4c83c63b242e49c42750b42057a36b0c04195e97a3d8b8ca46b8c2c453cdb2f42e3f38c1b1b3c5a748056d08c821741fc3c85f898411d1a8c2e333cdd1d3cdc74
        else
          if p < 31 then
            0x860b2f8060d28c2e4e3cdd388ca5cb42f67d4286ec86834842ede83cd3fa420ec6860b2236ba0c42fe698c9c8d8c2cfc3cdbe68c93f8427dae867a0a8bb4d63c63c042e4aa4275193ccabc8601e48057878b3cb07a3d998c2e413cdd2b42f6704286df86833b867aa6420eb9860b1536b9ff8c9c808c2cef3cdbd98c93eb8c245a3cd3448bb4c93c63b342e49d42750c8601d780577a8b3ca37fe7e97a3d8c427cf88679548c8aad8c1b1c3cca0685919d36408742db5f426bce86682a8b3365
          else
            0x8ca74742ffd88c9dfc8c2e6b8ca73942ffd78c9dfb86840d4300738ca68342f7358c2e5d3cdd4742ff218c9d458c2db4868357427e668bb58e8ca68f3cdd5342ffc942f7344287a38683ff8c9d448c2db38c94af8c251e8bb58d8060d38ca6758c2e4f3cdd3942ff1342f67e4286ed8683498c94a2427e58860b2336ba0d8ca5238c9c8e8c2cfd3cdbe742ed408bb4d73c63c18c8b648c1bd38601e58057884195f83cdd528ca6814287a28683fe42edf5427e64

private def decode (n : Nat) : Meaning :=
  ⟨fun i => ⟨n / 13 ^ i.val % 13, Nat.mod_lt _ (by decide)⟩, decide (13^6 ≤ n)⟩

def table (id : Nat) : Option Meaning :=
  if 60501 ≤ id ∧ id ≤ 62544 then
    let n := id - 60501
    some (decode (page (n / 64) / 16777216 ^ (n % 64) % 16777216))
  else none

theorem outside (id : Nat) (h : id < 60501 ∨ 62544 < id) : table id = none := by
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
end Maths.SixSpeciesClassification.Hybrid.MinorDictionary890

/-! Interpret the entire Cramer block in exactly the valuation of the
wall and product clauses. Negative pairs assert incompatibility only.
The two possible atom implications are verified individually. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
open Maths.Counterexample TraceBlocks
open AveragedFamilyClauses (Literal holds)
open MinorDictionary890 (table)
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

theorem cramer_checked : cramer.length = 253 ∧ cramer.all cramerCheck = true :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section WallGroup890
-- Generated by generate.py from 890 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer890

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup890
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary890 (key table)
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

-- Optional core positions 2686 through 2707.
def bundle0 : Bundle :=
  ⟨(![0,1,2,4,5],false,3), ⟨60519,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows0 : List Row :=
  [⟨1,[(834,false),(60519,false)]⟩,
   ⟨2,[(835,false),(60519,false)]⟩,
   ⟨3,[(836,false),(60519,false)]⟩,
   ⟨16,[(849,false),(60519,false)]⟩,
   ⟨17,[(850,false),(60519,false)]⟩,
   ⟨18,[(851,false),(60519,false)]⟩,
   ⟨19,[(852,false),(60519,false)]⟩,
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

theorem verified0 : checked key table bundle0 = true := by decide +kernel

theorem accepts0 : rows0.all (accepts bundle0) = true := by decide +kernel

theorem decoded0 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows0, Satisfied v w :=
  group diag fit bound active verified0 accepts0

-- Optional core positions 2708 through 2708.
def bundle1 : Bundle :=
  ⟨(![0,1,3,4,5],true,2), ⟨60580,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows1 : List Row :=
  [⟨56,[(889,false),(60580,false)]⟩]

theorem verified1 : checked key table bundle1 = true := by decide +kernel

theorem accepts1 : rows1.all (accepts bundle1) = true := by decide +kernel

theorem decoded1 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows1, Satisfied v w :=
  group diag fit bound active verified1 accepts1

-- Optional core positions 2709 through 2709.
def bundle2 : Bundle :=
  ⟨(![0,1,4,5,9],true,2), ⟨60636,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows2 : List Row :=
  [⟨56,[(889,false),(60636,false)]⟩]

theorem verified2 : checked key table bundle2 = true := by decide +kernel

theorem accepts2 : rows2.all (accepts bundle2) = true := by decide +kernel

theorem decoded2 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows2, Satisfied v w :=
  group diag fit bound active verified2 accepts2

-- Optional core positions 2710 through 2715.
def bundle3 : Bundle :=
  ⟨(![0,1,4,5,11],false,2), ⟨60637,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows3 : List Row :=
  [⟨41,[(874,false),(60637,false),(62087,false)]⟩,
   ⟨43,[(876,false),(60637,false),(62087,false)]⟩,
   ⟨56,[(889,false),(60637,false),(62087,false)]⟩,
   ⟨57,[(890,false),(60637,false),(62087,false)]⟩,
   ⟨58,[(891,false),(60637,false),(62087,false)]⟩,
   ⟨59,[(892,false),(60637,false),(62087,false)]⟩]

theorem verified3 : checked key table bundle3 = true := by decide +kernel

theorem accepts3 : rows3.all (accepts bundle3) = true := by decide +kernel

theorem decoded3 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows3, Satisfied v w :=
  group diag fit bound active verified3 accepts3

-- Optional core positions 2716 through 2722.
def bundle4 : Bundle :=
  ⟨(![0,1,4,5,11],true,3), ⟨60638,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows4 : List Row :=
  [⟨36,[(869,false),(60638,false),(62118,false)]⟩,
   ⟨37,[(870,false),(60638,false),(62118,false)]⟩,
   ⟨38,[(871,false),(60638,false),(62118,false)]⟩,
   ⟨39,[(872,false),(60638,false),(62118,false)]⟩,
   ⟨52,[(885,false),(60638,false),(62118,false)]⟩,
   ⟨53,[(886,false),(60638,false),(62118,false)]⟩,
   ⟨54,[(887,false),(60638,false),(62118,false)]⟩]

theorem verified4 : checked key table bundle4 = true := by decide +kernel

theorem accepts4 : rows4.all (accepts bundle4) = true := by decide +kernel

theorem decoded4 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows4, Satisfied v w :=
  group diag fit bound active verified4 accepts4

-- Optional core positions 2723 through 2723.
def bundle5 : Bundle :=
  ⟨(![0,1,5,10,11],false,3), ⟨60673,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62102,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows5 : List Row :=
  [⟨54,[(887,false),(60673,false),(62130,false)]⟩]

theorem verified5 : checked key table bundle5 = true := by decide +kernel

theorem accepts5 : rows5.all (accepts bundle5) = true := by decide +kernel

theorem decoded5 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows5, Satisfied v w :=
  group diag fit bound active verified5 accepts5

-- Optional core positions 2724 through 2732.
def bundle6 : Bundle :=
  ⟨(![0,2,3,4,5],false,1), ⟨60713,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows6 : List Row :=
  [⟨36,[(869,false),(60713,false)]⟩,
   ⟨37,[(870,false),(60713,false)]⟩,
   ⟨40,[(873,false),(60713,false)]⟩,
   ⟨44,[(877,false),(60713,false)]⟩,
   ⟨45,[(878,false),(60713,false)]⟩,
   ⟨52,[(885,false),(60713,false)]⟩,
   ⟨53,[(886,false),(60713,false)]⟩,
   ⟨60,[(893,false),(60713,false)]⟩,
   ⟨61,[(894,false),(60713,false)]⟩]

theorem verified6 : checked key table bundle6 = true := by decide +kernel

theorem accepts6 : rows6.all (accepts bundle6) = true := by decide +kernel

theorem decoded6 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows6, Satisfied v w :=
  group diag fit bound active verified6 accepts6

-- Optional core positions 2733 through 2733.
def bundle7 : Bundle :=
  ⟨(![0,3,4,8,11],false,1), ⟨60931,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows7 : List Row :=
  [⟨56,[(889,false),(60931,false)]⟩]

theorem verified7 : checked key table bundle7 = true := by decide +kernel

theorem accepts7 : rows7.all (accepts bundle7) = true := by decide +kernel

theorem decoded7 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows7, Satisfied v w :=
  group diag fit bound active verified7 accepts7

-- Optional core positions 2734 through 2734.
def bundle8 : Bundle :=
  ⟨(![0,5,7,9,10],false,2), ⟨61073,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows8 : List Row :=
  [⟨42,[(875,false),(61073,false)]⟩]

theorem verified8 : checked key table bundle8 = true := by decide +kernel

theorem accepts8 : rows8.all (accepts bundle8) = true := by decide +kernel

theorem decoded8 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows8, Satisfied v w :=
  group diag fit bound active verified8 accepts8

-- Optional core positions 2735 through 2738.
def bundle9 : Bundle :=
  ⟨(![1,2,3,4,11],true,0), ⟨61132,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,3,5,4]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows9 : List Row :=
  [⟨50,[(883,false),(61132,false),(61127,true)]⟩,
   ⟨56,[(889,false),(61132,false),(61127,true)]⟩,
   ⟨58,[(891,false),(61132,false),(61127,true)]⟩,
   ⟨60,[(893,false),(61132,false),(61127,true)]⟩]

theorem verified9 : checked key table bundle9 = true := by decide +kernel

theorem accepts9 : rows9.all (accepts bundle9) = true := by decide +kernel

theorem decoded9 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows9, Satisfied v w :=
  group diag fit bound active verified9 accepts9

-- Optional core positions 2739 through 2741.
def bundle10 : Bundle :=
  ⟨(![1,2,3,5,11],false,0), ⟨61143,![0,1,2,3,4,5]⟩,
   ![⟨62073,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows10 : List Row :=
  [⟨48,[(881,false),(61143,false),(62073,false)]⟩,
   ⟨52,[(885,false),(61143,false),(62073,false)]⟩,
   ⟨56,[(889,false),(61143,false),(62073,false)]⟩]

theorem verified10 : checked key table bundle10 = true := by decide +kernel

theorem accepts10 : rows10.all (accepts bundle10) = true := by decide +kernel

theorem decoded10 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows10, Satisfied v w :=
  group diag fit bound active verified10 accepts10

-- Optional core positions 2742 through 2745.
def bundle11 : Bundle :=
  ⟨(![1,2,3,10,11],true,0), ⟨61180,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,2,4,5,3]⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,2,4,5,3]⟩,⟨62310,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨61160,![0,1,2,4,5,3]⟩,⟨61168,![0,1,2,4,5,3]⟩,⟨61174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows11 : List Row :=
  [⟨50,[(883,false),(61180,false),(61128,true),(61160,true),(61168,true),(61174,true)]⟩,
   ⟨56,[(889,false),(61180,false),(61128,true),(61160,true),(61168,true),(61174,true)]⟩,
   ⟨58,[(891,false),(61180,false),(61128,true),(61160,true),(61168,true),(61174,true)]⟩,
   ⟨60,[(893,false),(61180,false),(61128,true),(61160,true),(61168,true),(61174,true)]⟩]

theorem verified11 : checked key table bundle11 = true := by decide +kernel

theorem accepts11 : rows11.all (accepts bundle11) = true := by decide +kernel

theorem decoded11 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows11, Satisfied v w :=
  group diag fit bound active verified11 accepts11

-- Optional core positions 2746 through 2749.
def bundle12 : Bundle :=
  ⟨(![1,3,4,8,11],true,0), ⟨61322,![0,1,2,3,4,5]⟩,
   ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62362,![0,1,2,4,5,3]⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61317,![0,1,2,3,5,4]⟩,⟨0,id⟩]⟩

def rows12 : List Row :=
  [⟨50,[(883,false),(61322,false),(61317,true)]⟩,
   ⟨56,[(889,false),(61322,false),(61317,true)]⟩,
   ⟨58,[(891,false),(61322,false),(61317,true)]⟩,
   ⟨60,[(893,false),(61322,false),(61317,true)]⟩]

theorem verified12 : checked key table bundle12 = true := by decide +kernel

theorem accepts12 : rows12.all (accepts bundle12) = true := by decide +kernel

theorem decoded12 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows12, Satisfied v w :=
  group diag fit bound active verified12 accepts12

-- Optional core positions 2750 through 2755.
def bundle13 : Bundle :=
  ⟨(![2,3,4,6,11],true,1), ⟨61530,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows13 : List Row :=
  [⟨9,[(842,false),(61530,false)]⟩,
   ⟨32,[(865,false),(61530,false)]⟩,
   ⟨40,[(873,false),(61530,false)]⟩,
   ⟨48,[(881,false),(61530,false)]⟩,
   ⟨49,[(882,false),(61530,false)]⟩,
   ⟨56,[(889,false),(61530,false)]⟩]

theorem verified13 : checked key table bundle13 = true := by decide +kernel

theorem accepts13 : rows13.all (accepts bundle13) = true := by decide +kernel

theorem decoded13 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows13, Satisfied v w :=
  group diag fit bound active verified13 accepts13

-- Optional core positions 2756 through 2779.
def bundle14 : Bundle :=
  ⟨(![3,4,6,8,11],false,1), ⟨61839,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows14 : List Row :=
  [⟨1,[(834,false),(61839,false)]⟩,
   ⟨8,[(841,false),(61839,false)]⟩,
   ⟨16,[(849,false),(61839,false)]⟩,
   ⟨17,[(850,false),(61839,false)]⟩,
   ⟨20,[(853,false),(61839,false)]⟩,
   ⟨21,[(854,false),(61839,false)]⟩,
   ⟨24,[(857,false),(61839,false)]⟩,
   ⟨25,[(858,false),(61839,false)]⟩,
   ⟨28,[(861,false),(61839,false)]⟩,
   ⟨29,[(862,false),(61839,false)]⟩,
   ⟨32,[(865,false),(61839,false)]⟩,
   ⟨33,[(866,false),(61839,false)]⟩,
   ⟨36,[(869,false),(61839,false)]⟩,
   ⟨37,[(870,false),(61839,false)]⟩,
   ⟨40,[(873,false),(61839,false)]⟩,
   ⟨41,[(874,false),(61839,false)]⟩,
   ⟨45,[(878,false),(61839,false)]⟩,
   ⟨48,[(881,false),(61839,false)]⟩,
   ⟨49,[(882,false),(61839,false)]⟩,
   ⟨52,[(885,false),(61839,false)]⟩,
   ⟨53,[(886,false),(61839,false)]⟩,
   ⟨56,[(889,false),(61839,false)]⟩,
   ⟨57,[(890,false),(61839,false)]⟩,
   ⟨60,[(893,false),(61839,false)]⟩]

theorem verified14 : checked key table bundle14 = true := by decide +kernel

theorem accepts14 : rows14.all (accepts bundle14) = true := by decide +kernel

theorem decoded14 {B : Interaction} (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    {r : State} {v : Nat → Prop} (bound : Binds table v B r) (active : Active v B r) :
    ∀ w ∈ rows14, Satisfied v w :=
  group diag fit bound active verified14 accepts14

-- Optional core positions 2780 through 2780.
def bundle15 : Bundle :=
  ⟨(![4,5,6,7,11],true,3), ⟨61958,![0,1,2,3,4,5]⟩,
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨62457,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩],
   ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]⟩

def rows15 : List Row :=
  [⟨37,[(870,false),(61958,false),(62491,false)]⟩]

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup890

-- cert36 section WallGroups890
-- Generated by generate.py from 890 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallGroup890

namespace Maths.SixSpeciesClassification.Hybrid.WallGroup890
open Maths.Counterexample
open WallClauses (Row Bundle checked accepts Active Satisfied group)
open MinorLinks (Binds)
open MinorDictionary890 (key table)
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
  rw [MinorLinks.extend,MinorDictionary890.free] at h
  exact active s h

theorem rows_length : rows.length = 95 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.WallGroup890

-- cert36 section MinorProducts890
-- Generated by generate.py from 890 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiCramer890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallClauses

/-! Sparse dictionary of all 1,494 product atoms used by the optional
point-890 core. A second packed table selects 1,511 of their defining
clauses, retaining the original one-based core position. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts890
open Maths.Counterexample
open MinorDictionary890 (table)
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Ref Satisfied)
noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def productPage0 (x : Nat) : Nat :=
  if x < 99223 then
    if x < 84045 then
      if x < 72645 then
        if x < 67317 then
          0xed54106f20000ed4f10668f286ed5010667f274ed010fe100000ed020fe0ff278ecef0fe0c0000ecf00fe0bf275ecff0fded0000ed000fdeaf286eccc0fcdbf275ecde0fa250000ecdd0fa22f274ecde0fa200000ecdd0fa1ff287eca30f9650000eca40f962f2a6ec670f9610000ec680f95e0000eca30f95cf286eca40f95bf2a600000f94d0000f2860f94af275ecb80f9410000ecb70f93ef277ecae0f9340000ecad0f933f286ec600f6d90000ec5f0f6d60000ec560f510f287ec550f50ff274ec670f5080000ec680f507
        else
          0xf36511bc2f356ec5f11bc10000ec6011bbef273000011bad0000f36511baaf279eec211a600000eec111a5ff357ec5711a5c0000ec5811a5b0000ee8a1199df276ee891199af2a6f3181153900000000115360000ede410f58f287ede310f57f2a6ed6610f550000ee1110dacf275ee1210dab0000ecca10da8f2dbecc910da7f275ed99107750000ed9a10772f2dbec94107710000ec931076ef274ed991076c0000f30f10769f278000010766f2daec94107650000ec93107620000ed7d106f9f279ed7e106f6f287ed53106f5
      else
        if x < 74706 then
          0xef1b123d1f278ef1c123ce0000ef1b123cdf277ef1c123caf286eef9123c90000eefa123c6f2740000123840000f38e12383f278ef17123800000ef181237f0000f38d122b0f2750000122af0000ec93122acf356ec94122ab0000f38d12294f273000012293f286eedd120bdf286eede120bb0000eede120baf274000011d7c0000f37811d7b0000eed811c34f273eed711c33f274000011c040000f36611c03f278eec811c000000eec711bfff277eec811bfc0000eec711bfbf276eec811bf80000eec711bf7f275000011bc5
        else
          0xf09d1484af2760000147440000f40e14743f286f090146250000f08f14622f274f10c145a80000f10b145a7f2780000145a40000f40a145a30000f391145a0f2da00001459ff276f06713b880000f06813b87f2740000133480000f3cd13347f278effa133440000eff913343f277effa133400000eff91333f0000efd21333cf286efd11333bf276effa133380000f3cb1325df27400001325af274efdf12b440000efe012b43f273efa51292d0000efa61292a0000ef85128edf277ef86128ea0000ef3d123d5f274ef3e123d2
    else
      if x < 97614 then
        if x < 93228 then
          0x1e6000016c2b000cf27916b90018c000016b8f0006f27916b8c0186000016b8b00e8000016a400268f27416a3f0250000016a2900d0000016a280250f27416a2700d0f27416a2601a9f275169b100290000169ae019df275169a5001d0000169a20191f2751699900110000169960185f2751698d000500001698a00100000169680190f27416967018400001695d0004f2741695a0000f24516919f276f24616916f274f20615c7c0000f20515c7b0000f10614b79f276f10514b760000f41014851f27700001484ef286f09e1484d
        else
          0x183f28617d4d0003000017d4a02aff28417ced012f000017cea02baf28117ce9013a000017ce602a3f28417cdd0123000017cda02a1f27e17ccd0121f27e17ccc02a1000017ccb0121000017cca00c4ec6017c7a00c2f28117c500242000017c4f012f000017a6c02aff28317a6b013a000017a6802baf28017a6702a2000017a510122000017a5002a2f28017a4f0122f28017a4e0240f27916cc900c0000016cc602cef27816cc5014e000016cc202e5f27716cc10165000016cbe02f0f27616cbd0170000016cba0066f27916c2c
      else
        if x < 97776 then
          0x1ec000017def006c000017dee01e6f28717ded0066000017dea0042f28717dc401c2000017dc30198f28717d990018f28717d980198000017d970018000017d960192f28717d950012000017d92018cf28717d91000cf28717d90018c000017d8f000c000017d8e0186f28717d8d0006000017d8a01f5f28617d790075000017d7601eff28617d75006f000017d7201e3f28617d6d0063f28617d6c01e3000017d6b0063000017d6a0195f28617d590015000017d56018ff28617d55000f000017d520189f28617d510009000017d4e
        else
          0x3500001838c01b5f28e1838b00110000183440191f28e18343007000001834001f0f2741833f003d00001831001bdf2891830f01b100001830d003100001830c01b1f2891830b0031f2891830a01900000182d900100000182d80190f274182d70010f274182d60216f28717e1d0096f28717e1c0216000017e1b0096000017e1a020af28717e11008a000017e0e02aff28617e0d012f000017e0a01f8f28717df90078000017df601f2f28717df50072f28717df401f2000017df30072000017df201ecf28717df1006cf28717df0
  else
    if x < 116069 then
      if x < 112353 then
        if x < 100403 then
          0x24ff28d1882100cff28d18820024f00001881f00cf00001881e0243f28d1881500c3f28d18814024300001881300c3000018812024df28a1881100cdf28a18810024d00001880f00cd00001880e00c1f28a1880c024100001880b004200001871801c2f28718717003600001870c01b6f2871870b01920000186d90012f287186d601860000186cd00060000186cc0186f287186cb0006f287186ca027ff28b1842100ff00001841e02500000183d900d0f274183d602440000183cd00c4f274183ca004100001839801c1f28e18397
        else
          0x92f2a21b6de00c0000018fc80240f29518fc70165000018fc402e5f29318fc30170000018fc002f0f29118fbf01bc000018ef1003cf29518eee01b6000018eed0036f29518eea0299f28f188bd01190000188ba02dff28d188b9015f0000188b6028df28f188a9010d0000188a602d3f28d188a50153f28d188a401530000188a20281f28f1889901010000188960275f28f1888d00f500001888a0245f28f1884d00c500001884a027ff28d1884100fff28d18840027f00001883f00ff00001883e00f3f28d188340273000018833
      else
        if x < 114040 then
          0x1c8f2a61bd7701c200001bd75004200001bd7401c2f2a61bd730042f2a61bd7201bc00001bd71003c00001bd7001bcf2a61bd6f003cf2a61bd6e019800001bd59001800001bd580198f2a61bd570018f2a61bd56000c00001bd50018cf2a61bd4f018600001bd4d0006f2a61bd4a02d200001bd210152f2a41bd1e012200001bcf002a2f2a41bcef02a1f29e1bced012100001bcea0151f29d1ba9c02d100001ba9b0271f29d1ba1d00f100001ba1a02d200001b8210152f2a21b81e021300001b6ed0093f2a51b6ea021200001b6e1
        else
          0xddf2ac1c56200d100001c5580251f2ac1c557025cf2ab1c53500dc00001c5320250f2ab1c52900d0f2ab1c528025000001c52700d000001c52600cd00001c510024df2a81c50f01a9f2aa1bfb1002900001bfae0191f2aa1bf99001100001bf960185f2aa1bf8d000500001bf8a022800001bdb900a8f2a61bdb6022200001bdb500a2f2a61bdb2021600001bdad0096f2a61bdaa020a00001bda5008af2a61bda201f200001bd950072f2a61bd9201e600001bd8d0066f2a61bd8a01da00001bd85005af2a61bd82004800001bd78
    else
      if x < 125258 then
        if x < 118307 then
          0x15900001ce2002d9f2b01ce1f025d00001cdb900ddf2b21cdb602a300001cdb50123f2b01cdb2025d00001ccf900ddf2a61ccf6024300001ccf500c3f2b01ccf2024500001ccd10245f2a61cccf00c5f2a61ccce024300001cccd00c3f2791ccca00a8f2b21cb38022800001cb370240f2b01c94900c000001c94602cef2af1c945014e00001c94202f0f2ad1c941017000001c93e007ef2b01c8d401fe00001c8d3001ef2b01c834019e00001c833026900001c57100e900001c5700269f2ac1c56f00e9f2ac1c56e025d00001c565
        else
          0x25ceccb1e92d00dceccb1e92c025ceccc1e92b00da00001e8f0025af2bc1e8ef025900001e8ed00d9f2b71e8ea0243f2841e8cd00c300001e8ca0066f2b01e81001e600001e80f0063f2841e80c01e300001e80b0006f2b01e750018600001e74f0003f2841e74c018300001e74b012300001e6cc02a3f2831e6cb024ff2811e01900cf00001e016011f00001ce48029ff2b21ce47014e00001ce4402cef2b11ce43016500001ce4002e5f2b01ce3f017000001ce3c02f0f2ae1ce3b0113f2b21ce26014200001ce2402c2f2b11ce23
      else
        if x < 127277 then
          0x13cf2c01f12c02bc00001f12b013c00001f12a0124f2c01f10c02a400001f10b02baf2be1f101013af2be1f10002ba00001f0ff013a00001f0fe02a2f2be1f0f1012200001f0ee02a100001f0ed0121f2b91f0ea00ddf2ac1f06c025d00001f06b0066f2b21efac01e600001efab014eeccb1e9c802ceeccc1e9c7014eeccc1e9c6017000001e9c402f0f2bc1e9c3017500001e9c002f5f2b71e9bf02b900001e96d0139f2b71e96a012ff2841e95c02af00001e95b012200001e95802a2f2bc1e95702a3f2841e94d012300001e94a
        else
          0xc4f2a61f3d0024300001f3cd00c3f2871f3ca022800001f2b900a8f2c21f2b60090f2c11f218021000001f217020af2c11f215008af2c11f214020a00001f213008a00001f21201fef2c11f20d007ef2c11f20c01fe00001f20b007e00001f20a005af2c11f1e401da00001f1e301b0f2c11f1b9003000001f1b601aaf2c11f1b5002a00001f1b201a4f2c11f1b1002400001f1ae019ef2c11f1ad001e00001f1aa01ef00001f175006ff2861f17202c2f2c01f135014200001f13202e900001f1310169f2b91f12e02bcf2c01f12d

private def productPage1 (x : Nat) : Nat :=
  if x < 194398 then
    if x < 136390 then
      if x < 129854 then
        if x < 128093 then
          0x12ff2871f45a012af2a61f45802aa00001f457012900001f45402a9f2871f4530129f2871f4520124f2a61f45002a400001f44f02a300001f44d012300001f44c02a3f2871f44b0123f2871f44a026ef2c21f44900ee00001f446028500001f4450105f2c11f44200e8f2c21f440026800001f43f027f00001f43d00fff2c11f43a00e2f2c21f438027900001f43500f9f2c11f43200d6f2c21f428028500001f4250105f2871f42200d0f2c21f420027f00001f41d00fff2871f41a00c4f2c21f410027300001f40d00f3f2871f40a
        else
          0x33f28b1fa8c01b300001fa8b02c8f2c21f4c10148f2c21f4c002c800001f4bf02df00001f4bd015f00001f4bc02dff2c11f4bb015ff2c11f4ba0130f2c21f4a002b000001f49f02df00001f49d015f00001f49c02dff2871f49b015ff2871f49a0124f2c21f49002d300001f48d0153f2871f48a0148f2a61f48002c800001f47f02af00001f47d012ff2c11f47a013cf2a61f47002bc00001f46f0123f2c11f46a0136f2a61f46802b600001f467013500001f46402b5f2871f4630135f2871f4620130f2a61f46002af00001f45d
      else
        if x < 131863 then
          0xc4f2ab2030c024400002030b01c20000202290042f2c22022601b600002021d0036f2c22021a01190000200400299f2c72003f010d000020034028df2c720033011500001ffc80295f2c41ffc700fff28d1ffb8027f00001ffb7025900001ffa500d900001ffa40259f2c41ffa300d9f2c41ffa20006f2c11fe50018600001fe4f0003f28d1fe4c018300001fe4b00fff28b1fb98027f00001fb9700f3f28b1fb8c027300001fb8b00e8f2a91fb80026800001fb7f00dcf2a91fb74025c00001fb7301d9f2c61fb41005900001fb3e
        else
          0x2e5f2cc214c501650000214c202f0f2cb214c101700000214be0113f2ce214b002d9f2cc214ad01590000214aa0275f2c2213c100f5f2c2213c002750000213bf00f3f295213bc02730000213bb0240f2cc20d4900c0000020d4602f0f2c920d450170000020d420299f2c8203c101190000203be028df2c8203b5010d0000203b200f5f2c82039c027500002039b0295f2c5203490115000020346027df2c52034100fd00002033e00e8f2ab20330026800002032f00dcf2ab20324025c00002032300d0f2ab203180250000020317
    else
      if x < 151748 then
        if x < 148272 then
          0x2d200002432f02d100002432d0151f2d52432a013c00002430c02bcf2c02430b02b00000242fd0130f2c0242fa02a2f2d9242f901220000242f601240000242ec02a4f2c0242eb0124f2c0242ea02ea0000240c1016a0000240c002eaf2d8240bf016af2d8240be02ba000024091013af2d82408e0139f2d42408c02b900002408b025d000023ffd00ddf2c723ffa02f0f2d723e490170000023e4602f5f2d323e450175000023e420153ec9323e1c02d3ec9423e1b013cf2bf23b7c02bc000023b7b029ff2ce214c9011f0000214c6
        else
          0x2cef2e5250c301650000250c002e5f2e4250bf01f200002503d0072f2e62503a025d00002476500ddf2e02476200110000246980191f2e0246970299f2db24441011900002443e02c8f2da2443d014800002443a0281f2db24421010100002441e02b0f2da2441d013000002441a025df2db243fd00dd0000243fa024bf2db243f100cb0000243ee0245f2db243ed00c50000243ea026ef2da243e900ee0000243e60262f2da243e100e20000243de0250f2da243d500d00000243d2016af2d92434002ea00002433f0152f2d924330
      else
        if x < 165598 then
          0x1b5f2fe286dd00350000286da00420000283c401c2f2fb283c302af000028301012ff2f9282fe01230000282f402a3f2f9282f302a10000282ed0121f2f2282ea01e6f2ea281ad00660000281aa012ff2f52717002af00002716f012df2ee2715802ad000027157012200002714c02a2f2812714b00d0ed502710e02420000270cd00c2f281270ca0135000026ef802b5f2f426ef70145f2ed26ef402c5000026ef302a2f28026ecd0122000026eca01f0000026dd10070f2f626dce00c00000250c80240f2e6250c7014e0000250c4
        else
          0x245f30d2f75100c500002f74e024200002f74d00c2f2a42f74a0165edca2f5c802e5edc92f5c7017500002f5c402f5f3192f5c30152f2a32f59c02d200002f59b015200002f31c02d2f2a22f31b009ff31b2f200021f00002f1ff007e00002b70001fef3152b6ff012300002b6fc02a3f3132b6fb00c000002b6480240f3142b647016500002b64402e5f3122b643022200002b61d00a2f3142b61a01c200002b57d0042f3142b57a0004f2e029bcc0184000029bcb0041000029a9801c1f30c29a9701bbf2fe286e1003b0000286de
  else
    if x < 238016 then
      if x < 220777 then
        if x < 203103 then
          0x66f31c3195001e600003194f000500003194c0185f32a3194b00ddf32831564025d00003156300c400003151c0244f3273151b019df328314a5001d0000314a20191f3283149900110000314960185f3283148d000500003148a019c000031475001cf32731472018df32131451000d00003144e0181f3213144d000100003144a02d200002f81d015200002f81c02d2f2a42f81b0152f2a42f81a02ad00002f7f9012df31a2f7f600d7f30d2f768025700002f76700cd00002f764024df31a2f7630251f30d2f76100d100002f75e
        else
          0xff2f535e6602baf2bb35ded013a000035dea008af334335f4020a0000335f301fef334335ed007e0000335ea011f000033148029ff33233147011ff33233146014e00003314402cef33133143016500003314002e5f3303313f0251000032fe900d1f31c32fe6024f000032fe500cff2e632fe20240f33032c4900c0000032c4602cef32f32c45014e000032c42008af33032be4020a000032be3002af33032b4401aa000032b4300cd000031a10024df32231a0f0072f31c3196401f200003196300110000319600191f32a3195f
      else
        if x < 223227 then
          0x13a0000367fa02adf339367f9012df339367f802ad0000367f702a2f2be367ed0122f2be367ec02a20000367eb01220000367ea01190000367dc0299f32a367db00e80000367d80268f33d367d7026f00003678900eff32a367860265f3393678500e500003678201f20000366c10072f332366be014eee3b360c802f5f337360c501750000360c20145f3373607802c5000036077013a00003606c02baf2bc3606b012f00003606002aff2f53605f0268ee3b3604100e8ee3c3603e0192000035e6d0012f33035e6a018f000035e69
        else
          0x299f34d3a1bf010d00003a1b4028df34d3a1b300dc00003a124025cf3293a1230299f34c39e410119000039e3e028df34c39e35010d000039e320243000039d8d00c3000039d8c0243f30b39d8b00c3f30b39d8a00d6f31c377e802560000377e700d50000377e40255f2fb377e300caf31c377d8024a0000377d700c90000377d40249f2fb377d3007e00003705401fef3343705302c8000036841014800003684002c8f33d3683f0148f33d3683e02b00000368210130f33d3681e02baf2be367fd013af2be367fc02ba0000367fb
    else
      if x < 256938 then
        if x < 244053 then
          0x27ff3143b95300fff3143b95200a8f3513b738022800003b7370222f3513b73500a200003b7320216f3513b72d009600003b72a01f2f3513b715007200003b71201e6f3513b70d006600003b70a01c2f3513b6f5004200003b6f201b6f3513b6ed003600003b6ea0192f3513b6d5001200003b6d20186f3513b6cd000600003b6ca011ff3503b6c802cef34f3b6c5014e00003b6c200e9f33e3b5a0026900003b59f00e8f3303b59c026800003b59b021000003b3990090f3503b39600c000003b2c80240f34f3b2c7011900003a1c0
        else
          0x14800003eba002c8f33d3eb9f02b000003eb810130f33d3eb7e0299f34d3eb61011900003eb5e00a2f3513eaa0022200003ea9f02baf2d83e90d013a00003e90a02f5f3533e6c9017500003e6c6016af2d63e43c02ea00003e43b02dff31b3e431015f00003e42e0148f33c3e41002c800003e40f005900003e28001d9f34b3e27f011f00003ba48029ff3513ba47011ff3513ba46016500003ba4402e5f34f3ba43028100003ba190101f3513ba1602df00003ba15015ff3143ba12028100003b9590101f33f3b956027f00003b955
      else
        if x < 259671 then
          0xca00003f650024af35b3f64f00e3f3593f06c026300003f06b00d600003f0300256f3583f02f00ca00003f024024af3583f02300e500003f0180265f2733f0170210f3573ef09009000003ef06026f00003ef0500eff3563ef0201c8f3573eeb9004800003eeb601bcf3573eeb1003c00003eeae01b0f3573eea9003000003eea601aaf3573eea5002a00003eea20192f3573ee95001200003ee920153edda3ee2c02d3edd93ee2b02ea00003ebbd016af2d93ebba02d200003ebad015200003ebac02d2f2d93ebab0152f2d93ebaa
        else
          0x2c2f3654049d014200004049a02d9f36340499015900004049602e90000404950169f35f4049200cbf35740318024b00004031700c1f35f4031200c00000401480240f36640147014e00004014402cef36440143016500004014002e5f3624013f017000004013c02f0f3604013b000cf35f3f790018c00003f78f00f5eec83f68e012400003f68c02a4f35b3f68b00cbeec73f670024beec83f66f00ee00003f668026ef35b3f66700e800003f6640268f35b3f66300e200003f6600262f35b3f65f00d600003f6580256f35b3f657

private def productPage2 (x : Nat) : Nat :=
  if x < 339255 then
    if x < 290031 then
      if x < 272161 then
        0x169eedd4271e00d1eee7418c002adf281418bd012d0000418ba00e5f281418640265000041863014eeede41246016500004124402e5f36c41243017000004124002f0f3694123f01290000411e402a9f36c411e301280000411d802a8f369411d70121f27e411cc02a10000411cb00caeedd41184024800004115900c80000411580248f3694115700c8f369411560241f27e4114d00c100004114a02cef36d40fc9014e000040fc602e5f36b40fc50165000040fc202f0f36840fc10170000040fbe0293f366404a1011300004049e
      else
        if x < 279963 then
          0xd7000043ae00257f37d43adf0105000043ac80285f37b43ac70279000043abd00f9000043abc0279f37b43abb00f9f37b43aba00fdf28a43ab0027d000043aaf00c9000043a9c0249f37b43a9b024df28a43a9100cdf28a43a90024d000043a8f00cd000043a8e0107f37c43720028700004371f00fbf37c43714027b0000437130124eef64298c02a4eef54298b02a2eee84296d0122eee74296a024beec8428d1024beec7428cf00cbeec7428ce0293eef5427290113eef64272602d9f37142725015900004272202e9eede42721
        else
          0x151f29546cec02d1000046ceb0240f38e469c900c00000469c602e5f38c469c501650000469c202f0f389469c101700000469be0096f38e4698c021600004698b0124ef17449fe0151f28f449fc02d10000449fb02b0eec7449c10130eec8449be02adf28f449bd012d0000449ba00f5ef174471c0285f37f446c901050000446c600fff37f446c4027f0000446c30279f37f446c100f90000446be025000004469500d0f35b44692024a00004469100caf35b4468e0048f377445a801c80000445a70036f3774459c01b600004459b
    else
      if x < 317854 then
        if x < 301623 then
          0x175000049a3402f5f2a349a33027100004995d00f1f2a34995a024a00004991900caf36f49916024100004991500c1f393499120151000048d1c02d1f29e48d1b0121000048cec02a1f29e48ceb027b000048ca500fbf37d48ca20158f39348aa802d8000048aa702d2f39348aa50152000048aa202dd000048aa1015df29d48a9e02d1000048a9d0151f29d48a9a00f1000048a1c0271f29d48a1b00caeedd489d4024aeede489d3016500004884802e5f39548847017000004884402f0f3924884300f5000046cf00275f38e46cef
        else
          0x269f3ae4d93d00e900004d93a02baf3aa4d939013a00004d93602c500004d9350145f2b04d93200e3f39a4d850026300004d84f00d9f3a64d84a00c000004d6480240f3ae4d647014e00004d64402cef3ac4d643017000004d64002f0f3a94d63f01fe00004d5d5007ef3ae4d5d201a400004c5b90024f3a64c5b600e800004bbe40268f3a14bbe300e3f39f4b5ec026300004b5eb00ee00004b5c8026ef39e4b5c700d600004b5b00256f39e4b5af0159ef694aa3802d9ef6a4aa370119ef6249a3a015ff39749a3802df000049a37
      else
        if x < 325843 then
          0x139f2b74f1ec02b900004f1eb02a9f36c4f1d5012900004f1d2026000004f17900e0f3b24f1760259f2b74f16d00d900004f16a0255f36c4f16900d500004f166024800004f16500c8f3b24f162001ef3a64f000019e00004efff0019f2b74effc019900004effb000cf3a64efdc018c00004efdb0009f36c4efd8018900004efd702cef3b54efc9014e00004efc602f0f3b14efc5017000004efc200e3f39d4eec4026300004eec30293f3ae4d9a9011300004d9a602c2f3ad4d9a5014200004d9a202e900004d9a10169f3a64d99e
        else
          0xe2f39e52d2c0262000052d2b01c8000052c310048f3bb52c2e026f000052a0900eff3c152a0602630000529fd00e3f3c1529fa00e5f2c4529a802650000529a702c2efd2511390142efd15113600e3ef85510780263ef865107700c5efc55003002a1f2bc5002d012100005002a00e5f2bc4ffe4026500004ffe301f200004ff0d0072f3aa4ff0a0011efc54ff0801edf2bc4ff05006d00004ff0202cef3b64f9c9014e00004f9c602f0f3b44f9c5017000004f9c20121f2b94f96c02a100004f96b00cbf39f4f8d4024b00004f8d3
  else
    if x < 436215 then
      if x < 376513 then
        if x < 359163 then
          0x17000005794802f0f3cf5794702d9ef4a579250159ef495792202f0f3ce576c901700000576c600c0000055b480240f3cd55b470170000055b4402f0f3c955b43026ef3a15343900ee0000534360268f3a15343500e80000534320262f3a15343100e200005342e00dcf3a15342c025c00005342b005a00005334401daf3bd533430107f3c252db00287000052daf00fbf3c252da4027b000052da3027d000052d4100fd000052d40027df2c552d3f00fdf2c552d3e00f1000052d3c0271f2c552d3b00eef39e52d38026e000052d37
        else
          0x16500005bebe0072f3eb5be3c01f200005be3b01b600005a7b50036f3d75a7b201b200005a7b10032f35b5a7ae01b1f2e25a7ad003100005a7aa02d9ef6a58cb10159ef6958cae0119f03d5844002f5f2d75843d017500005843a0115f2d75838402950000583830170000057e4802f0f3d157e4702d1000057e2d0151f2d557e2a027b000057db500fbf3c257db202f0f3d057bc90170000057bc60139f2d457b8c02b9000057b8b00e3f3c157b040263000057b0300ddf3c157b00025d000057aff00d9f2d457afc0259000057afb
      else
        if x < 392527 then
          0xfdf0905fd4a0136f09e5f020012300005eff802a3f3f55eff70139f2f25eff402b900005eff302adf2f25eff1012df2f25eff002ad00005efef012d00005efee0121f2f25efec02a100005efeb01ecf3e65eeb5006c00005eeb20136f0905de9602b5f3f15de79013500005de76012d00005de5802adf2ee5de57012800005de5402a8f3695de53024800005ddd500c8f3695ddd2014e00005dc4802cef3f25dc47016500005dc4402e5f3f05dc430240f3eb5bec900c000005bec602cef3e95bec5014e00005bec202e5f3e75bec1
        else
          0xd600006a7f40256f3f16a7f30240f419689c900c00000689c602e5f417689c501650000689c20272000065dd100f2f37f65dce0271f30f65dcd00f1000065dca00f50000646100275f4106460f0151f3076460c02d100006460b01050000645a80285f40e645a700f900006459c0279f40e6459b0245f40c637d100c50000637ce02a10000637cd0121f303637ca0255f40a637a900d50000637a600cd000063790024df3036378f027b00006341500fbf40b634120122eee76006c02a2eee86006b0107f3df5fd50028700005fd4f
    else
      if x < 481928 then
        if x < 454224 then
          0x245f42a6ee4f0121f3226ee4c02a100006ee4b024af4296ee2500ca00006ee220259f3226ee1500d900006ee1200c1f3226ee0c000cf41b6ecd4018c00006ecd302d2ef616caad0152ef626caaa0107f4126c3e0028700006c3df00fdf1416c3da02ad00006b079012d00006b07802adf31a6b077012df31a6b07600d700006afe80257f40c6afe702dd00006ae29015df3196ae2600fd00006ada8027df3196ada7016500006abc802e5f41a6abc7028700006a8590107f40a6a85600d6f1416a85400d700006a7f80257f40a6a7f7
        else
          0x2c5000075a87012df33975a7802ad000075a7700d7f42a759e802570000759e70145f337752f802c50000752f702b5f3f1752e901350000752e602cef43c750c9014e0000750c600c00000731c80240f43a731c7014e0000731c402cef438731c3006cf43571b9001ec000071b8f01b00000702e90030f421702e601a40000702e10024f421702de018c0000702d1000cf421702ce025df42d6f57d00dd00006f57a00c5f42d6f56c024500006f56b01a3f42d6f501002300006f4fe019df42d6f4fd001d00006f4fa00c500006ee50
      else
        if x < 516678 then
          0x2c800007d4810148f4357d47e02aff44e7d47d012f00007d47a0016f4357d2e60015f4167d2e4019500007d2e300ff00007bf44027ff4127bf43026300007a7fd00e3f44a7a7fa01c8f445788b900480000788b60042f445788b401c20000788b3003cf445788b001bc0000788af01a4f445788a1002400007889e013aefc57710402baefc6771030145f33b7640802c50000764070139f33b7640402b900007640302a9f3f5763f501290000763f2026300007637d00e3f42d7637a02cef43d75ac9014e000075ac60145f33975a88
        else
          0xfffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff00000000fffff0170f03d7ff4802f0f03e7ff470170f03e7ff4602d9f1517fcb50159f1527fcb2015df3557fa3802dd00007fa370107f44b7f9c8028700007f9c702c500007f7990145f3547f796026f00007f71900eff44a7f716026900007f71500e9f44a7f712026500007f71100e5f3547f70e0165f1417f53802e5f1427f5370105f1427f4b60240f4507e24900c000007e246

private def productPage (x : Nat) : Nat :=
  if x < 128010 then
    productPage0 x
  else
    if x < 263326 then
      productPage1 x
    else
      productPage2 x

private def refPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x10b619482885a4ca40442cc651f22163328f510ad18b2f8855cc595c42a862ca621513164b10a598b2308520c58f0428a62c6421423162f109f98b13884e4c53b0426c629c42133314df109818a6b884a8c4ce4424e6266a21212fa30108f17d170846cbe89042305f44421122f9c7108797cdf88424bda4c41fa5dcde20fa2ee67107a17730083c4bb97841d65d85e20e82ec2710729761188388bb06c41b25d82a20d62ec111066975f388328baf7c41885d78620c12ebbb105d975ce082e0bae6841585c91620a92e483105196f9888280b7cb441345be3020972df16
        else
          0x11209b5ba088f8dada844706d6d0223536b5e11191b5ad888bcdad4c44526d518222636a8a11119b54008880da9f844346d02222173680d110a1b40288844da00444166cf7a2208367b910ff9b11b887f0d88cc43f26c45e21f33587410f81ac39087a8d527443ce6a93221e13540c10ef1aa050876cd500043b06a7fc21d2353f410e79a9f908724d4fa0438c6a7cc21c03534f10de9a9a3886e8d4d0c436e6a67621b13530710d71a97f886a0d3c80434a69e3c21a234f1410cf9a7890864cd336043206999e218733fac10c219fd1085e0cb82442ea65c0a217232e01
      else
        if x < 3 then
          0x1192a1e5408c890f278463887870231943c361189a1e0b88c410f03c45f08769822f543b431177a0aba08bb1055c845c67c4d822e03e262116d1ec7a08b5cf63a845a87b1ce22d13d8df11659eae608b20f572845847a4e022bf3d26f115e1e93388ad8f43e445667a1ec22b03d0ec11569e87508aa8f4384454e7a1ba22a13b298114f1d94b08a54e67604524733ac228f399cc11461cce508a18e670045067337c2280399b5113e9ccd8889dce66a844e272e30226e3970e11341c0e608994e072844b86f70e225937b7f11299bd6408940deaf8448e6d700224436b76
        else
          0x11fa23b6408fc51daf847dc8ed7823eb476b211f2a3b4c08f891da3847b28ecd023d64766511e9a3b3088f411d97847948eae023c4474f111e0a3a7688eed1bd1047708de8423b546f3811d92379b08ea51bbcc474c8dde023a346eee11d02377588e6911970472e88ca423944465011c8a232308e3911910471688c7423884463811c2a231708dfd1121446f8889022373442b111b82215808db510ab446ce8854a2364442a111ada1f6008d610faf8469e87cf6234c43e7811a4a1f3b08d190f9cc468087a28233d43d0a119ba1e7808cd10f398465c87998232b43cc2
    else
      if x < 6 then
        if x < 5 then
          0x127b23d27093c11e8d049da8f45424ea47a281273a3d0f093851e7b049bc8f3c424d5479e0126923cee8933d1e77049988f3b224c9479d6126023cea092f51e74049748f39a24b7479ca1258a3ce4092b91e6f849508f29a24a547949124e23c66092651e320492c8f18a2493478c21246a3c60092291e2d849028f168247e478b0123da3c56891e11e2a848e48f150246f4789e1234a3c36091991e18848c08f0c0245d47856122a23c24091451e114489c8f082244b4783e1216a3c06090a91e00848488f0002421477f6120da3bfa090611dfa848248efd0240f477de
        else
          0x12ed24c2d09745261004b9c9307a25cb4983912e424c1b096fd260d04b789306225b94982d12db24c150969d260944b4893042259e4954812cda4aa309655254904b2492a44258c4948b12c4a4a41896012519c4afa928c8257a4946212bba4a2f895c5231904adc918b4256848b8b12b2a45c18957d22d9c4ab8916be255648ac812a9a45630953522a904a94915442544489cc12a0a44e5094f9227004a769137c2535489301299244970948d2249c4a4091248251d48922128d2448f894452222c4a1c91110250b48886128424441893fd1e96049f88f4a824f947a51
      else
        if x < 7 then
          0x135629b6809aa54db384d46a6d9026a0536be134d297ea89a5d4bf444d22a5cb0268e52e4e13442943189a154a16c4cfea498e267c524bf133b29251899cd4926c4cda95eb0266a4af561333a57a6099912bd284cc295e80265e4af3e132c25669899552b32c4c9e9598e264c4acbf132024d1c098f5268b84c7493458263749a22131724cfe098ad267c84c50933de2625499ee131124cf309871267304c32933842613499a8130824ccf09829263a04c0e931bc25fe498c412fda4c60897e1262f44bea9317425ef4989d12f624c4c8978d261904bc0930c225dd4985d
        else
          0x13f6aa7cb09f9153df04fc2a9ef227de54f7513edaa7b909f5553cc04fa4a9e5c27c353f1413e029f8509ee94fb304f6ea7d8427b153ea813d729f4f09e894e4ac4f3ea724427995391f13cb29c8b89e414e41c4f1aa71fe2787538ef13c229c7389df94e2fc4ef6a716e2775538a713b929c4f89da54e23c4ecca711027635388713aea9c3409d694e1984ea2a70be274e5385c13a5a9c2c89d214e15c4e7ea70a6273c53850139ca9c2709cd94e12c4e5aa7016272a538081393a9c0309c914e00c4e3ca6fe0271b537ee138aa9bf389c494df7c4d6aa6ec626b25375b
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0x1459ad0210a2b55ab605154ad5ac28a756acc14522b5650a2855ab00513cad57c289b56ab4144c2b5590a2495a9d0511ead4d8288c56a6a1444ab5300a2195a9785100ad256287d56923143d2b48f8a1dd5a45c50e2acdd6286e566e31435ab36f8a1a159b5c50beacce6285c5666f142cab3358a1595999c50a6accbe284d561a814252b0d28a11156f705082ab7a4283e55bd0141daade30a0e156f10506aab774282f55a7d14162ad3c8a08d562745040ab13228115505314072a8280a02d541385010aa09628025502f13ffaa81389fe5540204fecaa00c27f054fa0
        else
          0x14be2e9828a5e574c1052ecba60029735d2fd14b82e97d0a5a974b5052ceba59429615d2c714af2e95f8a5617451452aaba282294f5cf0514a62e7808a50d6f5605280b7aac293d5bd54149d2dea60a4dd6f5285268b7a8029315bd3e1495ade238a4a16f0fc5244b782a291f5bc11148e2de040a4656f0185220b77d0290d5bbde14822ddc48a4056ee1451fcb770228f85bad0147aadd670a3bd6eb1c51d8b757e28e65ba681471add2f0a3756e0c451b4b705a28d75b825146a2dc108a3396d7c45196b6bda28c85b5e51462adaf08a2fd6d1905178b68c428b65a04c
      else
        if x < 11 then
          0x153f2ee4f8a9ed7725c54eabb8f42a725dc6f1537aee338a9a57718854ccbb8ae2a635dc4f152eaee190a9697709c54aebb83e2a515db7215272edb38a92d76d7c548abb0562a425d822151caeb240a8d975914545abac802a2a5d63d1513aeb1c8a891758d85436bac502a185d625150aaeb108a849758785418bab5a2a095d5a91501aea960a8017548853f4baa4029f75d51614f8aea8a0a7b97542853d0baa1029e55d4fe14e3aea2f8a7117515c5358ba74029a95d39614d32e9c98a68d74e2c5334ba71029975d38514ca2e9c08a64574df85316ba64a29885d321
        else
          0x159daeeee8ace17775c566abbba82b325ddd21597aeee78aca5776c8564cbbb4e2b235dd9f158d2eec10ac5d776045628bbafa2b115dd7715872eeb80ac2d775bc560abbaa22b025dd4d157faeea00abd9774e455e6bba6a2af05dd2c1576aee950aba9774a055c8bba442ae15dd17156f2ee878ab557742455a4bba0a2acf5dcfc15662ee7d0ab25773e05580bb9e42abd5dcf1155d2ee768aadd7739c5568bb9c82ab15dce215572ee6f8aaa177370554abb9a42aa25dccf154faee638aa59773085526bb9822a905dcbd1546aee5b8aa29772c0550ebb95e2a815dcaa
    else
      if x < 14 then
        if x < 13 then
          0x160e304b48b059825245826c128a2c0d609251605304908b011819ec5802c0ce62bfb6065715fc303278afc98030057dec017c2be96009c15f33004d0af817fd6057babfeac2bd75ff2915ea2ff928af097fbbc577ebfdd82bbc5feea15dcaff738aecd7ebc45760bf5da2bad5fae515d52fd708ae917cb245742be58a2b9b5f2a515cc2f9508ae497ca04571ebe4fa2b895f25d15c32f92c8ae017c71056fabe3742b745efa515b8af7d08ad897791456bebbc842b5c5de4115acaef1e8ad59778dc56a6bbc682b505de3215a6aef180ad29778bc5682bbbc42b3e5dde1
        else
          0x167a361200b3c5b08f859dcd84762ce86c1b31672b60d58b37db069459b8d83422cd66bff71669b5ff78b335aeb705994d75a42cc76bad0166235d630b2f9ae9505976d74a42cb56b2751659359388b2b18f9705952c7ca42ca663e501651b1f230b2818f910593ac7c742c9763e12164a31f040b2458f7f85910c768a2c8563b41164131d9e8b1fd8ecd458f8c76622c6d627dc1635313e90b19d89f4058c8c4f8c2c5b60b44162c3059d0b14982c80589ec162c2c4960ad51623305688b10182770587ac13a42c37609c4161a304dd0b0a182644584ac131a2c1f6096d
      else
        if x < 15 then
          0x16f23792c0b785bc9585bbcde4982ddb6f24a16ec379200b755bc8f85b9ede16e2dcc6f0af16e1b6b178b701b589c5b74da7902db76d3c616d8b66620b6b9b32e85b56d99702da86ccae16d1366320b67db31685b38d98b02d996cc4e16c9b65fc0b641b2fb85b14d97a82d876cbca16c0b65e40b5f9b2ef85af0d97782d756cbb216b7b65d20b5b1b2e685accd97002d636cb7616a1364e08b4fdb26f45a72d93222d366c98d1698364c38b4b5b25fc5a48d92482d216c922168db647b8b461b23bc5a2ad91d82d126c8e21684b64620b419b23045a06d91802cf76c243
        else
          0x1767412800bb2e093f85d91049e82ec5824f2175b4116c0bace08b585d61045982ead822ca1753c112b8ba920893c5d3d040ee2e9b8206f174c410370ba25f4d945d0cfa6c22e807cfc8173ebe7e30b9d1e52905ce2f29342e6b7949817343ca470b97de2d305cb8f16942e56789031729bc47d8b935e23705c94f11b42e44788c71720bc45f8b8ede14205c70f09fc2e32754511717baa268b8a5d50245c4cea80a2e1d753e4170d3a9f10b851d4cb05c1cea4ce2e0b7525f1702ba6740b809d33985bfee99ba2dfc74cd916fb3a6340b7cdd31785bdae92e62dea7496b

private def refPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x17d64a6100bea6530785f47297e22fa094bed17ceca5f20be6a52f885f292805a2f919402917c5c9faa0be224fd485f0527be02f7f93de617bcc9ee60bdda4f7085ee127b502f6d93d9e17b3c9eaf8bd924f55c5eb7279e82f5893cea17a7c9e740bd324f3785e751d0ae2f378e854179a474290bcc63a13c5e571cfd62f288e7e317914731c8bc7e398d45e391cc582f198e62a1789c73120bc42398685e151cbe82f078e5ea1782472f38bc063977c5df71c2b02ef88e156177ac70a60bbca385285dd91c1aa2ee98e0d11771c6caa0bb82365485db51ac022ed78d5fd
        else
          0x184551b480c21e8da18610346886307ea343b183c5112d0c1d68894060e54448c306ca21691834d10b28c18e8851060c144284305aa2120182bd108f0c1468830c609d441763048a1b471822d0d9f8c10a86cec607f436663039a19c8181b50cdf0c0c268774605b343b230279a1c818124d0df0c06264f60602b327ac3012993d41807cc9e60c03264f286013327803006993be18004c7dd8bff663ecc5ff531f5e2ff798fa717f8cc26e0bfba613485fd7309a02fe8984c617f14c1d68bf7e60ea45fb33039a2fd6981c917e24a7180bf06538b45f652985a2faf94c29
      else
        if x < 19 then
          0x18b458c2b0c57eb950062b95ca7c3156ae51c18a9d728d0c51eb8db062895c6d4313eadac4189dd6d5d0c4d6b6a8062655b52c3123ad8a7189056c520c476b628862355b13e3114a67b91888d33da8c43a99eb062174cf543105a67891881533c28c3fe99df061f94cef430f6a50fc1879d287d0c3aa8e30c61cf4718030e4a38be1870d1c5d8c36e8e18c61b1470b630cfa37f8186651bfa8c3268dfc4618d46fdc30bda37ed185d51bf48c2de8df94615d46f9030aba37c5185451be08c2968def8613f46f28309ca3792184cd1bc40c25a8de18612146d36308da3693
        else
          0x194a5d64a0ca46eb2286517758623288bac2d19415d3c00c9fee9df864e765db03270b2ed61936d976a0c9aacbb3064cf65d943261b2e4b192f597218c96ecb8fc64b165c6e324fb2c0b1926596018c926caffc648d657f63243b2bf7191ed92d40c8eac9694646964b403231b25961915d92c40c8a2c95f8644564a80321fb2536190cd92940c85ac94786421649c0320db24d61903d92640c812c92f863fd6490031fbb247618fad92340c7cac91786349648b431a1b245018cf592230c662c8384632b641ba3192b20d518c7d90688c626c6b2c630d63584316bb1858
    else
      if x < 22 then
        if x < 21 then
          0x19cfdf1840ce72f8c18672d7c5e03393be2ee19c25e8a28ce06f450466f77a1203378bd08e19b95e8360cdbef41a866d37a0903366bd04619aa5e68e0cd46f3448669d79a1e334bbcd0719a2de6160cd0af30886679798283339bcc0a1999de5fe0ccc2f2fc86655797e03327bcbe61990de5e00cc7af2ed865ef7950832f4bca8219775e19b8cbaef0cbc65c57860e32dfbc304196e5e1810cb66f0bfc65a7785c032d0bc2de19655e1418cb1ef09ec65837844832bebc21a195c5dff08cad6eff74655f7765032acbbb1e19535da2e0ca8eed148653b7596a329abacb1
        else
          0x1a3161ac30d1730d59468b386ac23453c348e1a2561a058d11f0d02068898680c3441c34031a1de19f40d0e30cf78686585eb8342fc2f521a16617a80d0a70bd18684d85e883423c2f3a1a0ee06f20d06b03768682f81bb03414c0dce1a08e06e60d03b03708681781b7e3408c0db71a01604a48cfff0251467f98127033f6c03d819f9e01eb0cfc300f3067db8079433eac03c019f3e01df0cf9300ed067c38076433d8be6b019eadf3568cf3ef8eb067997c74833c9be3a219e1df1a88cf02f8d3467757c67033b7be33619d8df1960cebaf8ca867517c64033a5be31e
      else
        if x < 23 then
          0x1a9d6686a8d4df343446a6396140352ecb09e1a946582c0d4972c1586a399606e3519cb0341a8b658190d44f2c0bc6a1b96022350acb00d1a82657ea0d4072bf4869e595f6834efcafb11a76657d68d3a72bea869c794ac234e0ca55d1a6d6529e8d35f294e4699d8f94834cbc7ca21a62e3e238d30b1f0fc69738f4e634b6c7a6f1a59e3d358d2b71d5f069558eae434a7c75701a5263ab30d2871d58c693d8eab63498c4a421a4ae251c0d24b128b869198925a3489c49291a41e1b6a0d2030db3068fb86d94347ac36c01a3be1b5f0d1bb0d6b068d786b543465c3588
        else
          0x1b04ecffc8d81b67fd46c01b3fe035fdd9fe61afd6cff18d7df67f6c6be3b3fae35eed9fcf1af46cf2a0d797679486bbfb3afa35dcd9d791aeb6cc6c0d74f663586ba1b319835cdd98ca1ae3ea3680d71351b386b83a8d8a35bed46c11adc69eae0d6d74f5486b65a7aa035afd3d461ad669ea20d6a74f4e86b47a794a35a0d3ca11acd66efe0d65f377d46b299bbe2358ecdd431ac5e6e9d8d623374e06b0b9ba5c357fcd5561abce6a2e0d5db351486ae19a89a356dcd4491ab3e6a220d593350e86aab9a77e3552cd3b71aa6669d98d52734eac6a879a1f23540cd0f5
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0x1b72746718db87a336c6db7d177036d8e8bae1b6af45d60db4ba2e886d9fd173e36cce8b971b63744788db0fa23b46d81d11c036bae82d81b5bf416b0dad3a0b306d63d059436aee82c01b55f415f0da97a05fc6d45d02ee369ce512b1b4cf28910da4f8ceb06d21c6754367ee21c51b3df10e08d9d7885606ce5c42ac366ce21101b34f10870d95f7faa06ca9bfd4c364edceb01b25ee7548d92373a946c8bb9d383642dce9a1b1e6e60b8d8e77303c6c67b96963630dcb431b16ee59f8d8ab72cdc6c49b4ea83621da7521b0ded3620d86369b086c25b4bde360fda5e7
        else
          0x1bd3f80490de93c02206f43e00fc379beffad1bcc77fd48de4bbf49c6f1fdfa3e378cefd1a1bc4f7e880de1bbf4186f01ddab8377deed521bbd776a80dddfbb5186edddd88a376beec411bb2f753e8dd8bba9e46eb9dab8a3759ed5c11ba876ac00dd37b55d86e8fda8d63744ed4631b9f76a240dcefb50f86e6bda8783732ed4321b97f6a178dcb3b509c6e4dda0023723ecffd1b90767fa8dc77b3fc46e2fd9f2a3714ecf911b88f67c48dc3bb3e146e11d9eb83705ecf521b81767a80dbffb3d186df3d989a36f6ecc491b787467e0dbb7a33c86dd5d19e036e7e8ce6
      else
        if x < 27 then
          0x1c4f0387a8e26c1c3c4712a0d7b0389206bd61c46035b80e2241ad9871060c8b83880064521c3d008ec0e1dc0475870e8023983871011ca1c327ce560e187e728870b7f39403858f9c961c297ce4a0e13fe72287093f390a3846f9c811c207cce60e0f7e67287069f12223831f890d1c147c4768e097e23a47027f0f863810f87c01c06fc3df0e02be1eec7009f0f683801f87b21bfdfc3d48dfe3e1e946fe5f0f0a37eff87811bf4fc2498df9be122c6fc1efc3637ddf7e131bebfbefb8df53df7bc6f91ef9f237c5f7cf51bdcf99d60dedbcce886f61e62d237adf3165
        else
          0x1cc70cde20e62066db0730a336c4397c19b081cbc8cd830e5cc66bf072e0335f4396a1997f1cb38ccbb8e5846536072bc329ac395b194cc1cac0ca650e5484f170729e278a4394c13c501ca489e230e5184f110728627874393d13ab51c9d09d588e4c43dc7c725c1ee2e392b0f7131c9407b858e4943dc2072441edfc38fe0a6141c7d853050e3d42330871e41197038ef08cae1c74845468e39822a2471c00f5b038dd07ad61c6b83d438e3501e9fc71960f23e38c8079171c61039ae0e2fc1cd4871720e54a38b6072a11c56838868e2a81c42471480e20238a1070fd
    else
      if x < 30 then
        if x < 29 then
          0x1d391fbf40e9bcfdf9874d87efb83a693f7da1d319ceae0e980e754874ba73aa03a5a39d461d2a18cb98e944c65ac749c632d03a4b3195e1d1f969180e8f0b48b874725a44a3a362d2211d181687c0e8b4b43d8744e5a1a83a242d0d21d0f153ba0e86ca9da8743054ece3a152a75f1d079537e0e830a9bc8740c54d603a032a6ae1cfb94e1f8e7d0a70dc73be4028839dc201421ceb0fbf88e74c7dfb473a03efc039ca1d0621ce20e7f40e70473f98737c39fba39bb1cfd91cd78e7ea0e6b073f44735239f9a39a61cfca1cd00e7e28e67473f04732e3984039941cc16
        else
          0x1dcaacaa50ee3d54ac07718aa55a3b68508bb1db2a84598ed7d4228c76b8a11363b56508731da9a84358ed35381e076949c0dc3b444e0451da0a70208eca537c10764c9bdf43b204def81d8ea6f770ebfd32bc075f8995dc3af94cae51d7b265708ebc1329c075da994cc3ae74ca401d722651b0eb613289875a498cfa3acf4c6791d64a30040eb1917ff87580897423abd44b9d1d5d225c80eac5045ac755c822d03aab411661d54208b18ea8903ee0753e81f6c3a9940a7b1d4b205398ea41023e0751a811ec3a87403581d42201ab0e9f8fe42c74f67f2063a783f8fe
      else
        if x < 31 then
          0x1e42bbec18f209df5ec78feefaf03c7c77d6e1e3b3bc5a0f1cdde2b478e0ef1523c6773dcc1e3239ee50f16dbdfdc78b0defde3c4f69a2c1e2634d110f119a68747886d34323c3d69a111e1d34d068f0d1a67907862d33b43c106530d1e06b29860f02994c287808c58323c0162c151dfdb16068efe18b02477e4c57c03bef62bd61df4b153b8ef998a9bc77c0c20b83bdd610521debb07cc8ef5183e54779cc1ed23bcb60f681de4307b28ef09836e4777ec1b6a3bb95f8e91ddb2fc728eec17e2f0775abf1643ba75f25c1dd22f9290ee79655607736b2aac3b985954c
        else
          0xf3b9ff76079d6ffbac3ce87fdd41e713fb100f37dfd85879b2fdd523cd67eea81e69bf7528f329fb564798efdaaa3cc17e6cb1e5f3f3618f2d5f952c7964fca863cac7e53f1e54bf29b8f299f94cc7946fca563c9d7dfa81e4d3efd30f251f7890791cf4db83c8b7a6d2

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

def db : Database := MinorProducts.database 62546 (by decide) lookup

def refAt (k : Nat) : Ref :=
  let z := refPage (k / 48) / 137438953472^(k % 48) % 137438953472
  (z / 3145728, z / 3 % 1048576, ⟨z % 3,Nat.mod_lt _ (by decide)⟩)

def item (k : Nat) : Nat × List Literal :=
  let t := refAt k
  (t.1,MinorProducts.clause db t.2.1 t.2.2)

def rows : List (Nat × List Literal) := (List.range 1511).map item

theorem count : rows.length = 1511 := by
  rw [rows,List.length_map,List.length_range]

/-- Unit, both forward implications, reverse implication, atom 3,
and the final row exercise both lookup tables. -/
theorem examples :
    item 0 = (2781,[(62727,false)]) ∧
    item 1 = (2782,[(62728,false),(60519,true)]) ∧
    item 22 = (2819,[(64731,true),(60620,false),(62086,false)]) ∧
    item 52 = (2861,[(70969,false),(62118,true)]) ∧
    item 436 = (3480,[(124748,false),(3,true)]) ∧
    item 1510 = (5199,[(524104,false),(61501,true)]) := by decide +kernel

theorem sound {v : Nat → Prop} (bound : MinorProducts.Binds db v) :
    ∀ row ∈ rows, Satisfied v row.2 := by
  intro row hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact MinorProducts.clause_sound bound (refAt k).2.1 (refAt k).2.2

def truth (base : Nat → Prop) (B : Interaction) (r : State) :=
  MinorProducts.extend db (MinorLinks.extend table base B r)

theorem lower (base : Nat → Prop) (B : Interaction) (r : State) (id : Nat) (h : id < 60501) :
    truth base B r id ↔ base id := by
  rw [truth,MinorProducts.below db _ id (show id < 62546 by omega),
    MinorLinks.extend,MinorDictionary890.outside _ (Or.inl h)]

theorem bindings (base : Nat → Prop) (B : Interaction) (r : State) :
    MinorProducts.Binds db (truth base B r) ∧ MinorLinks.Binds table (truth base B r) B r := by
  refine ⟨MinorProducts.binds_extend _ _,?_⟩
  intro id meaning lookupEq
  have h : id < 62546 := by
    by_contra! h
    rw [MinorDictionary890.outside _ (Or.inr (show 62544 < id by omega))] at lookupEq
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
end Maths.SixSpeciesClassification.Hybrid.MinorProducts890

-- cert36 section ProductTrace890
-- Generated by generate.py from 890 and model.py.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.TraceBlocks
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorProducts890

/-! Decode the exact interleaving of product clauses with the remaining
sum-sign clauses. Positions in this file are zero-based. Position zero
is core input 2781. Literal numbers stay one-based throughout. -/
namespace Maths.SixSpeciesClassification.Hybrid.ProductTrace890
open AveragedFamilyClauses (Literal)
open TraceBlocks (Clauses All)
open MinorProducts890 (db refAt item)
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def selectorPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x14c05218480510140611184004f013804d183c04c012c60e01280491834048011c046011460c0110043182c042010460a010003f00f803d182403c00ec60800e803900e0037181c606181403600d4604180c03400cc602180460000c803100c05ff00bc02e00b402c17f85fd00ac02a00a402817f00270098025009002317ec0220084020007c5fa007801d17e401c006c01a00645f8006001717dc01617d85f517d001500505f3004c01217c8011004000f00385f117c000d00305ef17b800b00285ed002400817b000700185eb17a85e9001400417a000300085e70004000
        else
          0x2a00a702980a502900a318f40a2028463c18ec0a0027c09e18e809d027063918e009b026863718d809902600970258635025409418d00930248633024409018c808f0238631023408c18c008b022862f18b862d18b062b18a8629022408818a0087021862718980850210625020c0820204080189007f01f862301f407c01ec62201e807901e007701d8075188407401cc620187c07201c407001bc61e01b806d01b006b187406a187006901a061b019c06618686190194064186006301886171858061018005f0178615017405c016c05a1850059016005701586130154054
      else
        if x < 3 then
          0x19bc0f603d40f403cc66e19b40f203c40f003bc66c03b80ed03b00eb19ac0ea03a466a19a40e8039c0e603940e419a0667038c0e203840e019980df037866503740dc1990663036c0da03640d819880d7035866119800d503500d3034865f03440d019780cf033865d03340cc197065b032c0ca03240c8196865919606571958655195065319480c7031865103140c419400c3030864f03040c0193864d193064b1928649192064702fc0be02f40bc19180bb02e864519100b902e00b702d864302d464202d00b319040b202c40b002bc64018fc0ae02b40ac02ac63e02a80a9
        else
          0x1a70149052069b051c1461a681450510699050c1421a60141050013f04f813d04f069704ec13a1a5813904e06951a5069304dc13604d41341a4869104cc13204c413004bc69004b812d1a3c12c04ac68e04a81291a3468c04a012704981251a2c124048c68a1a241220484120047c6881a1c11e047411c046c6861a1411a0464118045c6841a0c6821a041160454680045011319fc112044467e044010f19f467c043810d043010b19ec10a042467a042010719e41060414678041010319dc102040467604000ff03f80fd19d40fc03ec67419cc67219c40fa03e40f803dc670
    else
      if x < 6 then
        if x < 5 then
          0x1b74188061c18606146dc06101831b6c18206046da060017f1b646d805f817d05f017b1b5c17a05e46d61b546d41b4c17805dc6d205d81751b4417405cc6d01b3c6ce05c81711b3417005bc6cc05b816d1b2c16c05ac6ca05a81691b24168059c6c81b1c16605941641b1816305886c51b10161058015f05786c31b0815d057015b05686c11b00159056015705586bf05541541af815305486bd1af06bb1ae86b91ae06b71ad86b51ad06b31ac86b11ac06af1ab86ad1ab06ab1aa86a91aa06a71a986a51a906a31a886a11a80151054069f053c14e1a7814d053069d052c14a
        else
          0x78c1e21c081e107807011c006ff077c1de07741dc076c6fe07681d91bf41d8075c6fc07581d51bec1d4074c6fa1be41d207441d0073c1ce07341cc1be01cb07286f707241c8071c1c61bd86f507141c41bd06f3070c1c207046f207001bf1bc41be06f46f006f01bb1bbc1ba06e41b806dc6ee06d81b506d01b31bb41b206c46ec06c01af1bac1ae06b41ac06ac1aa06a41a8069c6ea06981a506901a306886e906841a0067c19e1ba019d067019b06686e71b98199066019706581951b94194064c6e40648191064018f063818d1b8c18c062c6e21b8418a06246e01b7c6de
      else
        if x < 7 then
          0x8d423408cc2321cc023108c022f1cbc72e08b822d08b022b08a872d08a4228089c72c1cac2260894224088c2221ca87290884220087c21e087421c086c728086821908602171c9c7260858215085021308482111c94210083c20e1c9020d083020b1c8c20a08242081c8820708182051c84204080c2021c80201080071f1c781ff07f871d1c701fd07f01fb07e871b1c681f907e01f707d871907d41f41c601f307c871707c41f01c581ef07b871507b41ec1c507131c487111c4070f1c3870d1c301eb07a870b1c287091c207071c1870507a41e8079c1e61c1070307941e4
        else
          0xa1c2861d7875d0a142840a0c2820a0475c1d6c75a1d6428009fc27e09f47581d5c27c09ec75609e82791d5427809dc75409d82751d4c27409cc7521d4475009c82711d3c27009bc74e09b826d1d3426c09ac74c09a82691d2c268099c74a09982651d24264098c74809882611d1c260097c7461d147441d0c742097825d097025b1d0425a0964258095c74009582551cfc254094c73e09482511cf4250093c73c093824d1cec73a093024b1ce47381cdc736092824909202470918245091024309087351cd0241090023f08f823d08f023b1ccc23a08e42381cc873108dc236
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xb6878b0b642d81e282d70b582d50b507890b4c2d21e202d10b407870b3c2ce0b342cc0b2c2ca1e182c90b207851e102c70b187830b142c41e082c30b082c10b007810afc2be0af42bc1e002bb0ae877f0ae42b81df82b70ad877d0ad42b41df02b30ac877b0ac42b01de87791de07771dd87751dd07731dc87710abc2ae1dc02ad0ab076f0aac2aa1db876d0aa42a81db02a70a982a50a9076b1da82a30a882a11da47681d9c2a00a7c29e0a747660a7029b1d9429a0a647640a602971d8c2960a542940a4c7620a482911d842900a3c7600a3828d0a3028b0a282891d7c288
        else
          0xca43281ef03270c987bb0c943241ee83230c887b90c843201ee031f0c787b71ed831d0c707b51ed031b0c687b31ec87b11ec07af0c643180c5c3161eb83150c507ad0c4c3120c443101eb030f0c387ab0c3430c0c2c30a1ea83090c203070c187a90c143041ea03030c087a70c043001e987a50bfc2fe0bf42fc1e907a31e887a10bec2fa0be42f81e802f70bd879f0bd42f40bcc79e1e7479c1e6c2f20bc479a0bc02ef1e647980bb82ed1e5c2ec0bac7961e542ea0ba47940ba02e71e4c2e60b947920b902e31e442e20b847900b802df1e3c2de0b7478e1e342dc0b6c78c
      else
        if x < 11 then
          0xe0037f0df837d1f9437c0dec37a0de47e40de03771f8c7e20dd83750dd03731f843720dc47e01f7c3700dbc36e0db47de1f7436c0dac36a1f707db0da43680d9c3661f683650d903630d887d90d843600d7c35e1f6035d0d707d70d6c35a0d647d60d603571f543560d547d40d503531f4c3520d447d20d4034f0d3834d1f4434c0d2c7d00d283491f3c3480d1c7ce1f347cc0d183450d103430d083410d007cb0cfc33e0cf433c1f2833b0ce83390ce07c90cdc3361f203350cd07c71f187c51f107c30ccc3321f087c11f007bf0cc43300cbc32e1ef832d0cb032b0ca87bd
        else
          0xefc3be20983bd0ef08250eec3ba209082320883b90ee03b70ed83b520843b40ecc3b20ec4820207c3b00ebc3ae0eb43ac20783ab0ea881d0ea43a820703a70e9881b0e943a420683a30e888190e843a0206039f0e788170e7439c205839b0e6881520508132048811204080f203880d203080b2028809202080720188052010803200880120007ff1ff87fd0e643980e5c7fc0e583950e503931fec3920e447fa1fe47f81fdc7f61fd47f41fcc3900e3c7f21fc438e0e347f00e3038b1fbc7ee1fb438a0e247ec0e203871fac3860e147ea1fa47e81f9c3840e0c3820e047e6
    else
      if x < 14 then
        if x < 13 then
          0x103040b10284091020859101c40610148581010403100840110003ff0ff83fd215c8560ff03fb21543fa0fe43f821503f70fd88530fd43f421483f30fc88510fc43f021403ef0fb884f0fb43ec213884d213084b0fac3ea21283e90fa08490f9c3e621203e50f90847211884521108430f8c3e20f843e021083df0f788410f743dc21003db0f6883f0f643d820f83d70f5883d20f083b20e883920e083720d883520d083320c83d50f508310f4c3d220c082f0f443d00f3c3ce20b83cd0f3082d0f2c3ca20b03c90f2082b0f1c3c620a83c50f108290f0c3c220a03c10f00827
        else
          0x1184884118045f117845d220c45c220845b116888111644582200457115887f21f887d21f0455115087b114c45221e84511140879113c44e21e044d1130877112c44a21d88751124448111c44621d04451110873110c44221c887121c086f110444010fc43e21b843d10f086d10ec43a21b086b10e443821a843710d886921a043510d0433219c43210c443010bc42e10b486610b042b10a886510a4428219042710984251090423218c86210884212184420107c860107841d217c41c217885d106c41a10644182170417105885b1054414104c4121044410216840f103840d
      else
        if x < 15 then
          0x12f04bb12e88a912e44b812dc4b622a04b512d08a712cc4b212c44b012bc4ae22984ad12b04ab12a84a912a08a5129c4a612948a412904a312884a1128049f228c49e12748a2127049b228449a12648a0227c89e227489c1260497226c496125489a12504932264898225c89622544921244894124048f123848d1230893122c48a22484891220487121889112144842240483120888f1204480223847f11f888d11f447c11ec47a223047911e088b11dc476222847511d088911cc47211c4470222046f11b846d11b088711ac46a11a4468119c46622184651190885118c462
        else
          0x143450c236050b14288d714245082358507141850514108d523508d3140c502234850114008d113fc4fe23404fd13f08cf13ec4fa23388cd13e44f823308cb13dc4f623288c923208c723184f513d04f313c88c513c44f023104ef13b88c313b44ec23084eb13a88c113a44e823004e713988bf22f88bd13944e422f08bb22e84e313888b913844e022e04df13784dd22dc4dc136c8b613684d913604d713588b513544d4134c4d222d08b313444d022c84cf13388b113344cc22c08af132c4ca22b84c913208ad131c4c622b04c513104c313088ab13044c012fc4be22a84bd

private def selectorPage1 (x : Nat) : Nat :=
  if x < 17 then
    0x156090d155c5562430555155090b2428909154c5522420907241890524109031544550240854f153854d240454c240054b152854915208ff23f88fd151c546151454423f054315088fb150454023e853f23e453e14f48f823dc53c14ec8f614e853923d453814dc8f414d853514d053323cc53214c453014bc52e14b48f214b052b23c48f014a852914a0527149852523bc8ee23b48ec23ac8ea23a48e8239c8e62394524148c8e4148852114808e3147c51e238851d14708e1146c51a23808df1464518237851714588dd145451423708db144c5122368511144050f14388d9
  else
    if x < 18 then
      0x167c946167859d2514944250c942250494024fc93e24f493c24ec59c166c93a166859924e4598165c938165859524dc594164c93624d493424cc93224c4930164859124bc590163c92e24b492c24ac92a24a4928249c926163858d163058b249458a16249241620587248c92224845862480585161091f160c5822478581160057f247491c15f857d15f057b246c57a15e491a15e0577246457615d491815d0573245c57215c4570245856f15b856d15b091515ac56a15a45682450567159856515909132448911158c5621584560244055f157890f157455c243855b1568559
    else
      0x97425cc5e617945e425c85e3178897117845e0177c97025bc5de177496e17705db25b496c17685d925ac5d8175c5d6175496a17505d325a45d225a05d11740967173c5ce17345cc25985cb17285c9259496417205c7258c96217185c5258496017105c3257c5c2170495e17005bf25745be16f495c256c95a2564958255c9562554954254c5bc16ec5ba25485b916e095116dc5b625405b516d094f16cc5b225385b116c094d16bc5ae25305ad16b05ab252c5aa16a494a16a05a725245a6169494816905a3251c5a216845a0

private def selectorPage (x : Nat) : Nat :=
  if x < 16 then
    selectorPage0 x
  else
    selectorPage1 x

private def offsetPage0 (x : Nat) : Nat :=
  if x < 5 then
    if x < 2 then
      if x < 1 then
        0x57101584055101513053501476050d013f404d68131404b501294049501232047d011b4045d01134043d010b4041d0103403fd00fd203ec80f9203dc80f5203cc80ef403ad00e92039500e05037100d930349c0ce4033080c75030940c0202f100b8402d880b2402bcc0ad202a140a350279409950255009230240808c40221008350200c07d301e14074401bd406d201ac806740194806230180805e20169005460148804d501214042600fcc039600d50033200c4802f200b0c0284008d402120075001b2005d00134003d000d2002c80083001100004
      else
        0xad482b320ac482af20ab482ab20a9d02a340a7d029b40a5d029340a3d028b40a0e027f409ed0279209dc8271609ad826650989025e40969025640949024e40929024640909023e408e90236408d08232208c0822c408a1022440881021c40861021440841020c408210204407f981fa407e081f6207c901ee407a901e64078901de4076181d44074101cc4072101c44070101bc406e101b4406c101ac406a101a440681019c40661019440648819020638818c20628818820618818420601017c405e10174405c88170205b8816c205a881682059881606
    else
      if x < 3 then
        0x1040840a61019040240ff903fa40fd903f330fbd03eb40f9d03e340f6e03d470f4103ca60f1903c240ef903bb30edd03b340ebd03a960e8d839f40e70c39390e35838850e0d437e50de9037640dba036a40d99036240d80835e20d69035640d49034e40d29034640d09033e40cf0833a20ce0833440cc1032c40ca8832820c91032040c71031840c51031040c34c30940c15030140bf502f940bd502f140bb502e940b9502e320b8482df20b7482db20b6482d720b5482d320b4482cf20b3482cb20b2482c720b1482c320b0482bf20af482bb20ae482b72
      else
        if x < 4 then
          0x15b9056a41599056061571055841545c54d415214544415088540214f88538614d88532414b9052a41499052241480851e21469051641449050e4142905064140904fe413e904f6413d084f2213c084ec413a104e26137904da4135904d24133904cc2132104c3512fd04bb412dd04b2512b904aa4129904a24127904995125504914123144884120d447f411e94476411c9046e411a9046641189045e411690458211510450411310448411110440410f10438410d10430410b8842c210a8842821098842421088842021071041a2106084162105084122
        else
          0x1b2c86c921b1c86c341b0486bf21af486b761ac586ad41aa506a541a85069d41a65069721a4d069121a35068b21a24868721a0d067f419ed0675619c5066b6199586614197506594195c86516193c864d2192c864561905063d418ec8639218dc8634318c1062e218a90626418908620418710618418510610418310608418110600417f4c5f9417cd85ef417ad05e38177d05dd2176505d54173d85c96171505c1416f505b9416d505b1416bc85ad216ac85a92169c85a52168c85a12167c859b4165d05934163d058b416158581415f8c57a415d905724
  else
    if x < 7 then
      if x < 6 then
        0x203d080b4202488045200107fb51fd947f241fb907ea41f9907e241f7907da41f5907d241f3907cc21f2887c821f1887c421f0887c021ef887bc21ee887b821ed887b421ec887b021eb887ac21ea887a821e9887a421e8887a021e78879a41e55479141e3c878d21e2c878921e1c878521e0c877f41df4877941dd5077321dc4876d41da5076541d8c876121d75075941d51474f51d2d074741d0d073f41ced073741ccd073031cb1072841c89871c61c61071351c3d070b41c1d070341bf586f941bd506f141bbc86e871b8986dd51b5d86d341b3d06cd2
      else
        0x25d10970425ad496832591096042571095a22560895622549094e42529094642509093e424e90936424c9092e424b0892a22499092242479091a42460891442441090d324250902723f908fb323d1c8f0423b108e84239108e13237508d94235508cd8231248c0422da88b2422b908a95229508a14227508994225508914223c888d2222c88874220d087f421ed0879221dc8875221cc886d621a5086542185085d42165085722154885322144884f22134884b221248847221148843220fd083b420dd0833420bd082b4209d08234207d081b4205d08134
    else
      if x < 8 then
        0x2bd48af142bb50aea32b990ae242b790ada42b590ad242b390aca42b118ac042af10ab842ac98ab022ab88aaa42a990aa242a790a9a42a590a9242a390a8a42a208a8622a108a80429f10a78429d10a70429b10a68429910a62229808a5c429688a58229510a50429310a493290d8a3d628e50a35428c50a2d428a50a25428850a1d4285d8a116282d8a056280509fa727cdc9ef4279e09e34277d09db4276489d72275489d32273d09cb4271d09c52270c89c1226fc89bb426d589b2326b549a94269509a14267509976264d098f4262d09856260149788
      else
        if x < 9 then
          0x30ad0c292309c8c252308c8c212307c8c1d2306c8c192305c8c134303d0c0b4301d0c03430048bff22ff48bfb22fe48bf722fcd0bef42fb48beb22fa48be722f948be322f848bdf22f658bd542f450bcf22f348bca32f190bc242ef90bba42ed90bb242eb90baa42e990ba242e754b9762e494b9022e388b8862e110b8042de98b7642dc90b7022db88b6a42da08b6622d908b6222d808b5c42d610b5532d3d8b4b42d1d0b4342cfd0b3b42ce0cb3442cc10b2c42ca10b2442c798b1682c490b1022c25cb0722c148b0322c048aff22bf48afb22be48af72
        else
          0x33390ccb3331d0cc3432fd0cbb432dd0cb3432bd0ca9632950ca2332790c99532550c932323d0c8d232250c872320d0c7f431ed0c77431d48c73231c48c6f231b48c6b231a48c67231948c61431750c59431550c51431350c49431150c41430f50c39430d50c2f6

private def offsetPage (x : Nat) : Nat :=
  offsetPage0 x

private def payloadPage0 (x : Nat) : Nat :=
  if x < 8 then
    if x < 4 then
      if x < 2 then
        if x < 1 then
          0x10771883b743b76820ed310766883b2c41d8a20ed80ed948837cc41bda20deb106f2876ec0419a220ccf0edca0769443f8421fc1f0fe0c87f05c3b3601da510fded87ef543b3b41d9290fcdb0766f43b4041e59d0f2a607d12c3e88a1d9de0eced87d1043e87e1d95c0f96587cb143e5861f2bd0ecde0765243b3701f2b90f95b87633c3b3641e5850f2a607960c3e5361f2950f2870766c43e5061f27d0ecae07668c3e4d21f2670ec660765243b2d41e5650f2a607b6cc3db5a1d9260ec6787a8843d43e1d8e20ec6e87a8443d41e1d8aa
        else
          0x1237f8777b048ac22455f122ac89155c3bda41de951229489149c3b2502417b120ba877a483bd2a241760ef1788ebe4475ee1dd900eee388e1a4470ce1d8cc11c0488e01c47002237ff0eef608dfe446fee1dde011bf888dfbc3bba02378b11bc288de0c46efa1ddec0eede88dd6c46eaa1d8be11a6088d2fc46972234b70eed70762bc3bb341dd9d0ec580775f446676233350ed280799cc3cd5422a7311536879aa83ca9a1e6a20f3518795303b96221eb110f57887aa83b91e21b5910dab886d444369e1dbfc0f33287953041dd620ee5
      else
        if x < 3 then
          0xf27207917c571f22b8f70f18a07a0dc3ca98296f314b76877b743c57c290a31484e8a426c5212a1e2a40f1428a3a2451d0e1de94146258a31143c50428b51145a78a2d245168e28b411459f878a084ee222770f0eef98785883c18a1dd9613348899a3c4cd12266870efd1099a044ccfe266791333b877b483c0fa266701325d8992d43bf161e07a0eff5895a244ad0e1df020ecde877ef83beee2525b1292a8766884a3b6251d50eef0077c9c3b2c8247ab123d2891e8c48f3a1ddf2123cd891e5448f262478d0ef6e091c2448e0e24701
        else
          0xec640762c45b3262d98d16cc58b66145b3062d97d16cbd8b65d40047c2d85916c2b80062c3b1602d72116b8f80065c3b1601d8af16b908b5c7c0092c2d71916b8b80062c3b160000170ec580762ac5a9022d47f0005a0002145a8a62d44d0ec550762ac5a8a22d44f000420004545a6c62d35d0ec550003f45a6962d3450ec550003945a6662d32d0ec550003345a6362d3150ec550762ac5a5a22d2cf000420001b45a5762d2b50ec550001543b1541d8ab0002a0000f43b1541d8ab0001e0000943b1541d8ab000120b48cc5a45a1e091
    else
      if x < 6 then
        if x < 5 then
          0x708763383b19e000e00006a8763383b19e000d4000648763383b19e000c80002e8beacc5f55a1d8ce000288beaac5f54a1d8ce000228bea8c5f53a1d8ce0001c8bea6c5f52a1d8ce000168763383b19e0002c000108763383b1a2003200ec678000800002a1d8ce0ec678000503b19a2f9db17cea8be74c5f39a001d20025d8be6ec5f36a1d8ca000cb8be6645f32e1d8cc0ec668be66c5f32a001960ec658007ac5f1e81d8cb17c508be27c009441d8c717a6c8bd35c5e9a22f4cf0008a0003945e9462f49d0ec63000f945e9422f49f
        else
          0x17e1b8009205f8462fc1d001488bf06c5f82a1d8ce17df98befb4004da1d8ce17df58bef94004c21d8ce0ec678befa45f7ce0026017df18bef74004aa1d8ce0ec678bef845f7be0025417ded8bef54004921d8ce0ec678bee245f70e001a017d998becb40035a1d8ce0ec678becc45f65e001ac17d958bec94003421d8ce17d918bec740032a1d8ce0ec678bec845f63e0019417d8d8bec54003121d8ce0008e8bebcc5f5da1d8ce000888bebac5f5ca1d8ce0007c8beb6c5f5aa1d8ce0ec678beb645f5ae000f8000768763383b19e000ec
      else
        if x < 7 then
          0xec718c40646202e001940ec718c38c461c5e000200ec718c386461c2e00008186d98c36b4000421d8e2186cd8c3654000121d8e20ec718c366461b2e000080ec6e8c210c6107a000b40ec6e8c1ecc60f5a000240ec6e8c1e6c60f2a0000c000a28c1cc460e5e1d8dc000968c1c6460e2e1d8dc000728c1a2460d0e306811833f87637000122306211830f8763700010a1d8dc0ec6e800210000f2306191830b8763703b1ba3061b1830a8001e00004a305b1182d78763703b1ba305b3182d68000905f8762fc35001248763383b19e2fc39
        else
          0xec790763d463bb631dd5002750001dc3b1e41d8f5001bb0c45ec622ea00291188b98c45b43b1c431153188a68009e462296311450ec71076394622a63114d0013c8c4520622663112d00130876388622363111500124876388621363109500124876388003a2310831883e8763883b1c6310811883f8007403b1c631069188338006e0003a2310431881e8763883b1c6310411881f800740003723102b188128763883b1c631029188138006e00035a310231880e8763883b1c6310211880f8006b0003421d8e2002508763903b1c6001a0
  else
    if x < 12 then
      if x < 10 then
        if x < 9 then
          0xeca4076524001bc000d30eca4076524001a4000c70eca40765240018c0008b0eca4076524001140007f0eca4076524000fc000730eca4076524000e4000670eca4076524000cc0002b0eca4076524000540001f0eca40765240003c1d949000090009846f48637a3d0eca107650c6f3c2379df001300009546f3b6379d50eca10007dc6ea72375370eca00765046e87637435000fb0005146e0863703d0ec9d0005746dbb636dd50ec9d0005146db8636dbd0ec9d0763cc63f2231f8f18fc48c7e1c63f0231f7f0011f0c778c63bba001f7
        else
          0xeca48ded6c6f6aa002a60eca48ded2c6f68a0025e0eca48decac6f64a0025e0eca48dec6c6f62a002460eca38007fc6f6081d9491bd858dec14003fc37af11bd7780082c3b29037ae91bd738007fc3b2901d9491bd758deb94003fc37ae11bd6f8007cc3b2901d9491bd718deb74003e437ab11bd578006ac3b2901d9491bd598deab40035437aa11bd4f80064c3b2901d9491bd4d8dea540030c0014b0eca4076524002940013f0eca40765240027c001330eca407652400264001270eca40765240024c000eb0eca4076524001d4000df
      else
        if x < 11 then
          0x1c93e8008f872352391a7000dd876590720d239067000dd8765903b2c6390691c8338012e80008e1d9640ecb1800d18715c238adf0012f8765703b2ba38ae31c56e8009783b2ba38acb1c5628009187156238aaf0012f8765703b2ba38a6b1c532800798714a238a4f000ff8765703b2ba38a531c5268007f80035638a211c50f8765700033e1d95c0ecae8006783b2b60049e0008a8dfd8c6feba1d94e000728dfccc6fe5a1d94e000668dfc6c6fe2a1d94e0002a8765380004a1d94e0eca48dedcc6f6da002ca0eca48dedac6f6ca002be
        else
          0x1e92b8008683b3460051b1e92d07668c7a3c23d1df000e900071c7a3b63d1d50ecd100062c7a3363d1950ecd107668c7a0423d01f1e80c8f405c000141d9a31e7508f3a7c79d323ce970000507667c79b323cd97001e60f00cc7805a1d9921ce488e723c7391239c871ce408e71fc738f239c770ecb80765bc7389239c471ce208e70fc7389839b731cdb68e6dac736ca1d96e1ccf98e67b4733d6399e50ecb70e668c7333a3999b1ccca8765b83b2e23999b1ccca8e66783b2d6396711cb37800b283b2ca392931c9468e4a2c7250a39283
    else
      if x < 14 then
        if x < 13 then
          0xecd88f89ac7c4ca3e2631f12e800ac87c4b23e257001538766c03b3623e25b1f12a800a987c4323e217001538766c0004be3e2011f0ff8766c03b3623e2031f0fe8009783b35e0025f1f1010766c47c3c63e1dd0012f0766c47c3b63e1d5001290f83647c1ae001870ecd80f7d647beae000c70ecd807668c7a7223d38f1e9c48f4e1c7a7023d37f0011f07668c00a7e3d3891e9c38f4e047a6fe3d38c000e38f4b6c7a5aa1d9a20ecd18f4ae47a56e3d2b11e957800688003163d29b1e94a8766883b34a3d29b1e94a8012283b3463d259
        else
          0x1f3ca8f9e803b3723e5731f2b6800b280000e1d9b80ecd98f90c47c85e0029c1f2158f9094005221d9b20ecd98f90a47c84e002901f20d8f9054004f21d9b20ecd98f90647c82e002780ecd98f8f247c78e001d01f1b98f8db4003ba1d9b21f1b58f8d94003a21d9b21f1b18f8d740038a1d9b21f1ad8f8d54003721d9b20008e8766c83b3660011c000888766c83b36600110000828766c83b366001040007c8766c83b366000f8000708f8bac7c5ca1d9b20002e8766c83b3660005c000288766c83b36600050000228766c83b36600044
      else
        if x < 15 then
          0x1f49a8fa5003b37a3e91b1f48a8fa4803b37a3e8fb1f47a8fa4003b3763e9011f47f8fa3d03b3763e8e11f46f8fa3507d1a23e8cf1f4648fa31c3b3781d9bb1f4688fa33c7d1881d9bd1f45d8fa2d47d1803e8b11f4578fa2a47d14e1d9bc0ecdd8fa2c47d15e3e8a41f4508fa27c7d1323e8970ecde0766f47d1363e8951f4500fa24c7d11a3e88b1f4428766e83b37a3e87b1f43a8fa2003b3763e8811f43f8fa1d03b37a3e86b1f4328fa1c03b37a3e84b1f4228fa1403b37a3e83b1f41a8fa1003b37a3e81b1f40a8fa0803b37a3e79b
        else
          0x13c876750003ba3ff911ffc7876750003423ff711ffb7876750003a21d9d40ecea8007403b3a6004d0000e28ffd247fe8e1d9d40ecea8ffd2c7fe8a001c41fe508ff27c000123fc991fe4b8767503b3963f7311fb978002103b3963f7191fb8b8001b03b3963f7011fb7f8001503b3963f6e91fb738000f0002ea3f6831fb3e8767280016a1d9ca0ece58fd4647ea2e0006c1f4c08fa5fc7d2f23e9770ecde0766f47d2f63e9751f4c00766ec7d2f23e9771f4c10766ec7d3023e97f1f4ba0fa5047d27e3e9391f49b8766f03b37a3e93b

private def payloadPage1 (x : Nat) : Nat :=
  if x < 24 then
    if x < 20 then
      if x < 18 then
        if x < 17 then
          0x214ad90a554852c042781213bf909de484eee1da000ecff909de484eee427820008e8767c8002221d9f2000828767c83b3e241a9320d46906a2c8350a0023e000538767c080f064077d0015f87676880ed640765001538767683b3b6407392039b800a9800416406932034687676800416406832033e876768003fe1d9da0eced8007f83b3b6406612032f8006783b3b640649203238006183b3b640631203178006783b3b6406192030b800618808a64044d0003f876768808764043500033876768801024007f00148876750800d240067
        else
          0x8000afc90d024867f0ed28000afc90cc24865f0ed2807694490cb6486550015912186490c2e002470ed2807693c90c3248617002a307694490bf6485f5242f99217b4004bc485d9242eb80091c3b4a01da4f001239217500052248183240be8769283b49a48183240be8016403b49648181240bf800a4000522481232408e8769283b496481192408b800a108fff647ff5000dc8769283b49247c9323e4691f22c8f90a0023e000f591f0e48f86e1da480ed2191dbe48edee000fc214c990a6348531642985214c190a5f43b3fc1da01
      else
        if x < 19 then
          0xed530005149b7464db9d0ed530769ac943224a18f250c492861c943024a17f0011f1281ec940ea001a30ed350000bc3b4d41da5d24765923b14001f8000e5246989234bc3b4b8488832443e9221ec910ea002d50ed2912210c9107a4883b2441a800a943b4a4487fb243fa8009d43b4a4487e3243ee8009443b4a4487db243ea8009143b4a4487d3243e68008843b4a4487c3243de8008843b4a4487ab243d28007943b4a4001c10ed2907694c003801da550025a07694c003681da53000c807694c003081da530002007694c000681da53
        else
          0x2b57a80080c3b6440008f0ed910006243b5fc1daff000c414de64a6f2e1dafc000a294d4c4a6a5e1daf800036876be0a1b8650dbd00098876b48a1b7650db500092876b48000e21dad2283c4941e1c003421dacc0ed6494180ca0bfa005740ed639417a4a0bce002740012894176ca0baa1dac6281ad940d540018a1dac6000e9938b849c5be1daac000d7938ac49c55e1daac000c5938a649c52e1daac0ed55938a649c52e0048a0ed5580080c9c4381daad270cd938654003141daa726ef89377bc9bbd24dde7000900003349bb364dd95
    else
      if x < 22 then
        if x < 21 then
          0x3144d98a2543b7dc0000d0edf7076fbc00018000eb0ede3000924be0725f0370edd8076ec4be0765f03500124076ec4bdfe65efed0013617bb44bdd9e001ad2f76497bb1c3b7601dbb12f76197baf4003401dbb12f75197ba74bdd365ee95000c4076eacbd7225eb8f2f5c497ae1c0047c1dbab2f59c97acdc003d40012d2f31c9798dc3b750001752f200978ffc3b750001310eda515b804adbfe002792b6fc95b7dc3b6501db29000100000243b6501db2900004076c8cad92256c8f2b64495b21c0047c56c3b2b61a80080c3b64456afb
        else
          0x32fe5997f143b8441dc1932c49996234cb116658850011f195f24caf8e001d30ee0c195a24cad0e001d30ee0c00017c3b830001c10ee0307701c00020000050ee030006acc68426341f0edfe00061c3b7f81dbfd000c3076fec0090c632c93196398cb04c657e000df0edfe18ca84c653e632993194b80031c3b7f81dbef3156498ab1c001f81dbef3151c98a8dc000d8000fd314a598a5143b7dc000e53149998a4b43b7dc000cd3148d98a4543b7dc0009d3147598a3943b7dc0003d0edf70000c4c51466289d0edf70000943b7dc00019
      else
        if x < 23 then
          0x1239b3f6cd9faa1dc8e0ee479b3f64d9fae002460ee479b3ee4d9f6e6cfb1367d78007f8d9e266cf0d000d59b3c2cd9e0a1dc8e366c19b35f4001be1dc8e0ee428014fcd83166c185360c800077cd81e26c0ef0ee420006ecd81b26c0d70ee4200068cd81826c0bf0ee42077214d81066c07d00119077214d79b66bcd535e699af33400044000fd35ded9aef543b8fc66be9335f38009d43b8601dc31335ed99af54004e8001010ee18198a44cc51e6628933143998a04cc4fe1dc240ee11998a24cc50e662813313f998a30cbfa665fcd
        else
          0x11f0002fc3ba2c743813a1bf800afc3ba00743693a1b3800a9c3ba00001e70ee80077404003cc742493a12380061c3ba0073c8339e3e800a443b9ec73c6b39e328009e43b9ec001b90ee7b0773dc003700018939d8d9cec543b9ec1dcf739d8c9cec5c003106efd1377e79bbf24ddf8e1dcb0377d89bbebcddf526efa70ee581b82a4dc14e000f50ee501b420cda0fa002bf0ee4707723cda1026d07f0015f1b410cda07a002bf0ee4700091cd9ff66cff50ee4707723cd9ff26cff70012307723cd9fe26cfef0013507723c00ad66cff2
  else
    if x < 28 then
      if x < 26 then
        if x < 25 then
          0xc3877488002961dd22000998774880024e1dd22000758774883ba46000ea0006f8774883ba46000de000698774883ba46000d2000638774883ba46000c6000458774883ba460008a0003f877488000e61dd220ee918001c8000ce1dd220ee918001983ba460002a0ee91800078000261dd220ee918000480000e1dd220ee918000183ba4276d8b3b6c29db640ed68276b3f3b59c9dacdc3ba401dd1d3b3999d9cb4005380011d0ee8e0004143ba38000f90ee8e0001743ba38000510ee8e0001143ba38000390ee8e07745cecb227658f
        else
          0xeebb0775d4f9b267cd8d0011f0775bcf90f27c877000ae000514f90c67c85d0eeb70775bcf90427c81f0008a0775bcf8a027c4ff0005a0005843ba68774913ba479dd224ee90e1dd280ee939dd224ee90e7748c3ba199dd0b4ee856774250ee931dcaccee55a772ab3b9528774983ba52772b33b9569dca983ba4676e713b737800b28edcd676e650015f877488edcb676e5500153877488edc5676e250012f877488edc3676e1500123877488edbd676de5000ff877488edbb676dd5000f3877488edb5676da5000cf877488edb3676d95
      else
        if x < 27 then
          0x3ef059f7814005141dd853eeb99f75b4003f41dd853eeb19f7574003c41dd853eea99f7534003941dd853eea59f7514003941dd853ee959f749400334000ab0eec207761400154000930eec20001ec3bb08000630eec2077614000c40004b0eec207761400094000330eec2077614000640001b0eec20775fcfb8b27dc57001520775f4faef67d77500153000a9cfaeb27d7570eebe0775f4faeb67d755001531f5d04fae7e0025f0eebe0775f4fae067d6fd0012f0775f4fad867d6bd000ff1f5504faa7e0013f0eebe0009e4fa4367d215
        else
          0xeed5a00a450051e8028940143a00a05004fe802794013b800ba8fde427ef1f000cb8776703bb367ef213f78f8012583bb2e7ed193f68b800a8cfda387ece13f66f80090c3bb307ecd13f6678008ac3bb307ecc93f6638008ac3bb307ecc13f65f80084c3bb307ecb13f6578007ec3bb307eca13f64f80078c3bb301dd99000e5077664003641dd99000cd07761cfc1b27e0d70008407761cfc0c27e05f0004807761cfc0927e0470003c07761cfc0627e02f0002a0001843bb0c1dd87000300001243bb0c000310eec3077614fbc267de0d
    else
      if x < 30 then
        if x < 29 then
          0xeefc80120d0a33c1ddf9428d1a146740030484e5342726a1392d09c8a84e434271e8777c83bbb28317b418baa0c60106192830c70eeec07771c00a7e8248941243a09205048fe8248c00263a08f250478e1ddc80eee3a08f250478e001c600257a08ec50475e1ddc800245a08e650472e1ddc80eee48007dd046101ddc941159a08ab40095c1ddc741158a08abc0035c0018b4114da08a543bb8c1ddc540fc9a07e3503f1681f8540fc1a07df400300809434049ea024ed0126a8093340496a024ad0124a1ddae0eed7a018c500c5e80624
        else
          0x446c1a235f4004261de36000fd8778d8009f61de380ef1b8007e911a5688d25000cd8778d911a4688d1d000c18778d83bc6e88b51445a78001e83bc6e88b394459b8001890eb82875bf00136877870003ba8759143ac78778700038a8757943abb8778703bc3a8757b43aba800710003428756143aaf8778700038a8753943a9b8778700035a1de1c0ef0e8006b0003428752143a8f8778703bc3a8752343a8e8006803bc2686e414371f8005403bc2686e29437138004e0001221de124298ca14c5c005461ddf80eefca14b6d0a5aa0025a
      else
        if x < 31 then
          0x49915a4c8943bd941deaf48d1ca468dc004901deaf48ceca4675c004909194b48ca28006543bd5c0020f48aa8a4553c3bd581dead48aa5a4551522a869153d00101077ab522a7691535000f50007ad22872914370ef5600065d22752913a70ef56077a9d221229108f48844a4421c003008d9e146cefa367651b3ae1de7c0ef3ca34e4d1a71a8d38b469c2a34e0d1a6fa002ea4698ca34c5c005461de780ef1da24fe5127ee893fc449c1a24df5126f6893750ef1d0778e40054688e38446c9a23634004561de360ef1ba2362511b0e0022a
        else
          0x4d9a6a6cd2d3668a9b3434d99e877d29364f69b2754d939a6c9b5364d69b2650efa5077d2d361429b09f4d84a077d1d359229ac8f4d644a6b21d359029ac7f0017526aead3574a002730efa3262dcd316da001c70ef9325df252ef8e0022b0ef8a00072c3be281df15000e500060c3be281df15000c1077c0d2d7b296bd700129077c0d2d72296b8f00105077c0d2d6c296b5f001050006ac3be041df0500255077c0c00354000310ef7c2551c52a8de002d30ef72077b2d268e29346f49a34a4d19d268e8932bb4995a877b29264669322d

private def payloadPage2 (x : Nat) : Nat :=
  if x < 37 then
    if x < 34 then
      if x < 33 then
        0xefcaa8016d400aaa00604ffe4a7ff1c3bf281df954ff0da7f8553fc169fe054ff08077e153e7269f38d4f9c5a7ce1400594002474f96ca7cb5c3bf081df834f96ca7cb5c00a8c9f1a94f8d380064c3bf081df774f1eca78f5c00374001974f1d5a78e943beec1df794f1d5a78e940092c001df4f179a78bb43beec001bb4f16da78b543beec1df794f169a78b353c5969e2c500257077ddd3c0029dfff4effca77fdc000741df774efdca77edd3bf629dfaf0000b077dd53bf269df8d4efc5a77e14003001df734eec4a7761c006909b353
      else
        0xd9877ff14cd12a668700055877ff14b6c2a5b5f002e5877fb03bfd6a5b6152daf800b294b692a5b47002d9877fb03bfd6a5b4952da3800ac8004161dfea0eff68014283bfd60020a000ffa96a0d4b4fa1dfea0eff5a96a054b4fe001fe0eff5a969e54b4ee001e60eff5a969c54b4de001aa0eff5a969654b4ae0019252c31a96174001161dfea0eff2a9504d4a81a0029c0eff2a94fed4a7ea00284000ee877f903bfca001dc000e8a94d454a69e1dfe400075877ee80020a1dfb851139a889b4005a61dfae0efd7a883c5441de001b2
    else
      if x < 35 then
        0x5843dac21d561100b0709583838782103c0eeafc9157e47800b280054eafc5b57e2a8781d95f6d6afb65000f98781d83c0f2afb6b57db28013c83c0eaaf79357bc6800a70004f2af71957b8b8781d15ec12af607000e28781d03c0e6af60957b038013115ec02af5ff000dcabd7e55ebee1e0740f037abca455e51e0023e000fbabc92d5e48a1e06e0f036abb64d5db1a001800f021aada4556d1eab68955b43800ba8004561dffc0effe8008a83bffaa6873534368007283bffaa686b534328007283bffaa68635342e8006c94d0b2a6857
      else
        if x < 36 then
          0x1222f75ad7baca000d10f0a30784ac0041ebbd2c0f096aef3cd779da001de000d1aef2c57795e1e12c0f095aef2c57795e004a2000cbaef2a57794e1e12c0024baeeead7774a1e12a0f093aee2457711ebb8895dc438006003c1f2b7d935bec6adf62d6fb0ab7d835bebe800ba83c1eeb7c795be3b8015683c1ce000c45a7b5ad3d9569ec6b4f5d5a7adad3d543c19c001cb0f06107830c003941e0c3000d900060c3c1841e0b5000e00006d43c1681e0b5000c20782d4000081e0a7000240000643c14c1e09158cb1ac6574005441e085
        else
          0xf0fe80138991842c8c1f00152b230659182e1e1dc645a8b22d3c004421e1dc6459cb22cdc004421e1dc637d1b1be7400492c6f9b637ca878718003bac6f53637a68787183c38ec6f216378f8006800032a1e1c60f0e38006503c382c682b634128004e0000f21e1c0000318786583c32e000620f0cb800068000061e1966006cb0035c004861e1680f0b1afea857f53ebfa940f0a4800ac57c0801e1475eff8af7fbd7bfd2bdfe70013a0009157bfc6bdfdd0f0a30785257bfc6bdfdd002a207851d7bfc2bdfdf0012207851d7bfb2bdfd7
  else
    if x < 39 then
      if x < 38 then
        0x2377285bb93e002476ee4cb7725c3c6281e3156ee25b77114003e41e3156ee15b770940030c001930f18a078c54003241e31500243b77061bb352dd9a700009878c51b2ab6d955500151878b183c57ed87c16c3dfb61ed0004c2d60f36b076878a783c53ed60f16b0778009803c53ed5fd16afe78006b03c53ad5c536ae2680080800406d5b516ada7878a703c52ed57916abc78006003c52ad50b36a856b542a1a9fe2d4fef6a7f4b53f9c3c5281e265689c9b44e35a2716d13850017532ee8d9773acbb9b65dca878828003c61e1fa
      else
        0x175078d9dc6e42e371f00129078d9c0018c000070f1b3078d9c0000c001b30f19e078cf4003640019b0f19e078cf400334001830f19e078cf4003041e33b00241078cf5c0ba6e05cd00025078cf5c0b86e05bd00019078cf5c0b46e059d0000137abedbd5ea002750f18f078c7dbd5b2dead7001220006d43c63c1e31f000da0006443c63c1e31f000c80006143c63c1e31f000c237a80dbd3fa001010f18f37a7edbd3ea000f50f18f0001043c63c1e31f000200000d43c63c1e31f0001a0000443c63c1e31f000080000143c63c1e31f
    else
      if x < 40 then
        0xf2143c4585e22be001e30f2140790a5e2286f113d000d900024c3c8500007b0f21400018c3c8501e4290003100012c3c850000330f21400006c3c850000030f2140790a400004ee209771038009cc3c7f01e3e376408bb203c004e81e3e376404bb201c004e8ec7eb763f28009443c7c4ec6fb7637a8007043c7c41e3d575ac9bad634005940025f75a88bad43c3c7a80025f75a78bad3bc3c7a8eb3d1759e78006ac3c7a81e3c7752f8ba97bc003a4001af752e9ba97343c78c1e3c5750c9ba8634003001e393731c8b98e3dcc712e6387
      else
        if x < 41 then
          0x1698793903c9c6002d37ff463fe5adff2ca002b10f26f000afdfe8e2ff46f0f26e3fce45fe71e0020b0f26e07936dfe722ff38f00285000a45fde66fef2d0f26b3fb8cdfdc5a001dd0f26b079365fdc66fee2d0026e3fb8adfdc4a001d17f711bfb8743c9ac0020f7f538bfa9bc3c9a81e4d300107bfa5b03c97afc4937e246800ba9f5206fa8fd7d47dbea3d43c9441e4a37d2e4be971df4b981e4930002e0791fdefd12f7e87000fd0007cc3c8bc1e4597a7fdbd3fd400508001c50f22c0790a5e22e6f116d000fd3c45a5e22ce001fb
        else
          0x1ffd22ffe8f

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

def leftover : Clauses := (List.range 910).map remaining

def row (i : Nat) : List Literal :=
  if selector i < 1511 then (item (selector i)).2
  else remaining ((selector i - 1511) % 910)

def suffix : Clauses := (List.range 2421).map row

def block (start count : Nat) : Clauses := (List.range' start count).map row

theorem counts : leftover.length = 910 ∧ suffix.length = 2421 := by
  simp [leftover,suffix]

theorem row_sound {v : Nat → Prop} (bound : MinorProducts.Binds db v)
    (rest : All v leftover) (i : Nat) : MinorProducts.Satisfied v (row i) := by
  rw [row]
  split
  · exact MinorProducts.clause_sound bound (refAt (selector i)).2.1 (refAt (selector i)).2.2
  · apply rest
    exact List.mem_map.mpr ⟨(selector i - 1511) % 910,
      List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 910)),rfl⟩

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
    [[(62727,false)],
     [(62728,false),(60519,true)],
     [(60501,false),(62727,true),(62728,true),(60526,true)],
     [(62735,false),(60501,true)],
     [(62736,false)],
     [(60529,false),(62735,true),(62736,true),(60519,true)],
     [(63190,false)],
     [(63193,false),(60512,true)],
     [(60563,false),(63190,true),(63193,true)],
     [(62118,false),(62130,true)],
     [(60597,false),(60580,true)],
     [(63795,false)],
     [(63796,false),(60590,true)],
     [(60518,false),(63795,true),(63796,true),(60625,true)],
     [(63806,false)],
     [(63809,false),(60600,true)],
     [(60590,false),(63806,true),(63809,true),(60632,true)],
     [(63818,false)],
     [(63821,false)],
     [(62087,false),(63818,true),(63821,true),(62145,true)],
     [(62118,false),(62146,true)],
     [(63835,false),(60580,true)],
     [(63836,false)],
     [(60633,false),(60519,true),(63835,true),(63836,true)],
     [(60636,false),(60580,true)],
     [(63838,false)],
     [(63841,false),(60519,true)],
     [(63842,false)],
     [(63845,false),(60579,true)],
     [(60638,false),(63838,true),(63841,true),(63842,true),(63845,true)],
     [(64031,false)],
     [(64032,false),(60638,true)],
     [(60590,false),(64031,true),(64032,true),(60653,true)],
     [(64034,false)],
     [(64037,false),(60638,true)],
     [(60655,false),(64034,true),(64037,true)],
     [(62118,false),(62158,true)],
     [(60673,false),(60638,true)],
     [(64731,true),(60620,false),(62086,false)],
     [(64731,false),(60564,true)],
     [(65002,false)],
     [(65005,false),(60671,true)],
     [(60653,false),(65002,true),(65005,true),(60712,true)],
     [(65035,false)],
     [(65036,false),(60655,true)],
     [(65039,false)],
     [(65040,false),(60673,true)],
     [(60632,false),(65035,true),(65036,true),(65039,true),(65040,true),(60712,true)],
     [(67175,false),(60752,true)],
     [(67176,false)],
     [(60874,false),(67175,true),(67176,true)],
     [(67314,false)],
     [(67317,false),(60755,true)],
     [(67318,false),(60798,true)],
     [(67321,false)],
     [(60888,false),(67314,true),(67317,true),(67318,true),(67321,true),(60820,true)],
     [(67426,false)],
     [(67429,false),(60564,true)],
     [(67430,false)],
     [(67433,false)],
     [(67436,true),(60825,false),(62068,false)],
     [(67436,false),(67426,true),(67429,true),(67430,true),(67433,true)],
     [(67438,false)],
     [(67441,false),(60564,true)]] := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.ProductTrace890

-- cert36 section SumBatch890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.ProductTrace890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Trace414Real
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MinorAtoms

/-! Certify the remaining point-890 sum clauses against their exact
one-based core positions. A frame is checked once for every mode that
uses it. All column modes share the 36 right-hand factor pairs. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
open Maths.Counterexample
open MinorDictionary890 (key table)
open MinorIncidence (Mode Data label factors Atoms)
open MinorSigns (Five appendColumn basisColumns interactionCode)
open MinorLinks (Link)
open MinorProducts890 (db)
open ProductTrace890 (selector remaining)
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
  2781 ≤ q.core ∧ q.core ≤ 5201 ∧ q.index < 910 ∧
    selector (q.core - 2781) = 1511 + q.index

instance (q : Request) : Decidable (aligned q) := by unfold aligned; infer_instance

def accepts (a : Data) (q : Request) : Bool :=
  decide (aligned q) &&
    SumClauses.accepts db (factors a) q.term q.negative q.leftNegative q.trigger (remaining q.index)

def passed (cols : Columns) (f : Frame) (gs : List Group) : Bool :=
  gs.all fun g => g.requests.all (accepts (system cols f g.mode))

def indices (gs : List Group) : List Nat :=
  gs.flatMap fun g => g.requests.map Request.index

def Located (k : Nat) : Prop :=
  ∃ n : Nat, 2781 ≤ n ∧ n ≤ 5201 ∧ selector (n - 2781) = 1511 + k ∧
    ProductTrace890.row (n - 2781) = remaining k

theorem located {q : Request} (h : aligned q) : Located q.index := by
  obtain ⟨lo,hi,small,eq⟩ := h
  refine ⟨q.core,lo,hi,eq,?_⟩
  rw [ProductTrace890.row,eq,ite_eq_right (by omega),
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
    (complete : Covers (List.range 910))
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (low : Trace414.Low base B r) :
    TraceBlocks.All (MinorProducts890.truth base B r) ProductTrace890.leftover := by
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  obtain ⟨products,bound⟩ := MinorProducts890.bindings base B r
  exact (complete k hk).2 diag fit principal bound
    (MinorIncidence.atoms_of_lower (fun n lo hi =>
      (MinorProducts890.lower base B r n (by omega)).trans (low n lo hi))) products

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumOrder890
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch890

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def packet0 : List Nat :=
  ((((List.range' 0 2 ++ (List.range' 2 1 ++ List.range' 3 1)) ++ (List.range' 4 1 ++ (List.range' 5 2 ++ List.range' 7 1))) ++ ((List.range' 8 1 ++ (List.range' 9 3 ++ List.range' 12 2)) ++ (List.range' 14 1 ++ (List.range' 15 1 ++ List.range' 16 1)))) ++ (((List.range' 17 1 ++ (List.range' 18 1 ++ List.range' 19 1)) ++ (List.range' 20 1 ++ (List.range' 21 2 ++ List.range' 23 1))) ++ ((List.range' 24 1 ++ (List.range' 25 1 ++ List.range' 26 2)) ++ (List.range' 28 1 ++ (List.range' 29 1 ++ List.range' 30 1)))))

def packet1 : List Nat :=
  ((((List.range' 31 3 ++ (List.range' 34 2 ++ List.range' 36 3)) ++ (List.range' 39 1 ++ (List.range' 40 1 ++ List.range' 41 2))) ++ ((List.range' 43 2 ++ (List.range' 45 1 ++ List.range' 46 2)) ++ (List.range' 48 1 ++ (List.range' 49 1 ++ List.range' 50 1)))) ++ (((List.range' 51 1 ++ (List.range' 52 1 ++ List.range' 53 1)) ++ (List.range' 54 3 ++ (List.range' 57 1 ++ List.range' 58 1))) ++ ((List.range' 59 1 ++ (List.range' 60 1 ++ List.range' 61 1)) ++ (List.range' 62 1 ++ (List.range' 63 1 ++ List.range' 64 1)))))

def packet2 : List Nat :=
  ((((List.range' 65 1 ++ (List.range' 66 1 ++ List.range' 67 15)) ++ (List.range' 82 6 ++ (List.range' 88 3 ++ List.range' 91 6))) ++ ((List.range' 97 39 ++ (List.range' 136 13 ++ List.range' 149 24)) ++ (List.range' 173 5 ++ (List.range' 178 3 ++ List.range' 181 2)))) ++ (((List.range' 183 3 ++ (List.range' 186 46 ++ List.range' 232 5)) ++ (List.range' 237 11 ++ (List.range' 248 6 ++ List.range' 254 1))) ++ ((List.range' 255 6 ++ (List.range' 261 1 ++ List.range' 262 1)) ++ (List.range' 263 13 ++ (List.range' 276 11 ++ List.range' 287 25)))))

def packet3 : List Nat :=
  ((((List.range' 312 2 ++ (List.range' 314 25 ++ List.range' 339 7)) ++ (List.range' 346 10 ++ (List.range' 356 13 ++ List.range' 369 2))) ++ ((List.range' 371 3 ++ (List.range' 374 4 ++ List.range' 378 1)) ++ (List.range' 379 2 ++ (List.range' 381 6 ++ List.range' 387 8)))) ++ (((List.range' 395 17 ++ (List.range' 412 2 ++ List.range' 414 3)) ++ (List.range' 417 3 ++ (List.range' 420 6 ++ List.range' 426 4))) ++ ((List.range' 430 1 ++ (List.range' 431 3 ++ List.range' 434 2)) ++ (List.range' 436 1 ++ (List.range' 437 2 ++ List.range' 439 4)))))

def packet4 : List Nat :=
  ((((List.range' 443 4 ++ (List.range' 447 1 ++ List.range' 448 2)) ++ (List.range' 450 2 ++ (List.range' 452 6 ++ List.range' 458 1))) ++ ((List.range' 459 12 ++ (List.range' 471 6 ++ List.range' 477 3)) ++ (List.range' 480 4 ++ (List.range' 484 3 ++ List.range' 487 3)))) ++ (((List.range' 490 1 ++ (List.range' 491 6 ++ List.range' 497 12)) ++ (List.range' 509 1 ++ (List.range' 510 2 ++ List.range' 512 6))) ++ ((List.range' 518 5 ++ (List.range' 523 2 ++ List.range' 525 8)) ++ (List.range' 533 2 ++ (List.range' 535 33 ++ List.range' 568 5)))))

def packet5 : List Nat :=
  ((((List.range' 573 1 ++ (List.range' 574 4 ++ List.range' 578 1)) ++ (List.range' 579 1 ++ (List.range' 580 7 ++ List.range' 587 1))) ++ ((List.range' 588 17 ++ (List.range' 605 8 ++ List.range' 613 10)) ++ (List.range' 623 2 ++ (List.range' 625 1 ++ List.range' 626 2)))) ++ (((List.range' 628 1 ++ (List.range' 629 9 ++ List.range' 638 2)) ++ (List.range' 640 1 ++ (List.range' 641 4 ++ List.range' 645 3))) ++ ((List.range' 648 10 ++ (List.range' 658 11 ++ List.range' 669 2)) ++ (List.range' 671 2 ++ (List.range' 673 1 ++ List.range' 674 1)))))

def packet6 : List Nat :=
  ((((List.range' 675 5 ++ (List.range' 680 3 ++ List.range' 683 3)) ++ (List.range' 686 1 ++ (List.range' 687 1 ++ List.range' 688 6))) ++ ((List.range' 694 5 ++ (List.range' 699 1 ++ List.range' 700 2)) ++ (List.range' 702 3 ++ (List.range' 705 2 ++ List.range' 707 8)))) ++ (((List.range' 715 4 ++ (List.range' 719 3 ++ List.range' 722 2)) ++ (List.range' 724 1 ++ (List.range' 725 1 ++ List.range' 726 5))) ++ ((List.range' 731 13 ++ (List.range' 744 7 ++ List.range' 751 1)) ++ (List.range' 752 1 ++ (List.range' 753 2 ++ List.range' 755 5)))))

def packet7 : List Nat :=
  ((((List.range' 760 4 ++ (List.range' 764 2 ++ List.range' 766 1)) ++ (List.range' 767 2 ++ (List.range' 769 4 ++ List.range' 773 4))) ++ ((List.range' 777 1 ++ (List.range' 778 1 ++ List.range' 779 2)) ++ (List.range' 781 1 ++ (List.range' 782 6 ++ List.range' 788 7)))) ++ (((List.range' 795 1 ++ (List.range' 796 1 ++ List.range' 797 4)) ++ (List.range' 801 2 ++ (List.range' 803 5 ++ List.range' 808 3))) ++ ((List.range' 811 2 ++ (List.range' 813 1 ++ List.range' 814 1)) ++ (List.range' 815 2 ++ (List.range' 817 1 ++ List.range' 818 2)))))

def packet8 : List Nat :=
  ((((List.range' 820 3 ++ (List.range' 823 1 ++ List.range' 824 1)) ++ (List.range' 825 7 ++ (List.range' 832 18 ++ List.range' 850 10))) ++ ((List.range' 860 4 ++ (List.range' 864 1 ++ List.range' 865 1)) ++ (List.range' 866 2 ++ (List.range' 868 4 ++ List.range' 872 4)))) ++ (((List.range' 876 1 ++ (List.range' 877 13 ++ List.range' 890 2)) ++ (List.range' 892 1 ++ (List.range' 893 1 ++ List.range' 894 1))) ++ ((List.range' 895 2 ++ (List.range' 897 1 ++ List.range' 898 2)) ++ (List.range' 900 4 ++ (List.range' 904 3 ++ List.range' 907 1)))))

def packet9 : List Nat :=
  List.range' 908 2

def ordered : List Nat :=
  (((packet0 ++ packet1) ++ (packet2 ++ (packet3 ++ packet4))) ++ ((packet5 ++ packet6) ++ (packet7 ++ (packet8 ++ packet9))))

theorem partition : ordered = List.range 910 := by decide +kernel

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumColumns890
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumBatch890

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def cols : Columns :=
  ![fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62071,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨62170,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62072,![0,1,2,3,5,4]⟩,⟨62068,![0,1,2,3,4,5]⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨62294,![5,0,1,2,3,4]⟩,⟨62171,![0,5,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩] : Fin 6 → MinorLinks.Link) i,
    fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,5,2,3,4]⟩,⟨62087,![0,1,2,5,3,4]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨62295,![5,0,1,2,3,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,2,3,5,4]⟩,⟨1,id⟩] : Fin 6 → MinorLinks.Link) i]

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
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumPilot890
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns890

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame0 : Frame :=
  ⟨![0,1,2,4,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60519,![0,1,2,3,5,4]⟩,⟨60521,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60523,![0,1,2,3,5,4]⟩,⟨60525,![0,1,2,3,5,4]⟩,⟨60527,![0,1,2,3,5,4]⟩,⟨60529,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60520,![0,1,2,3,5,4]⟩,⟨60522,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60524,![0,1,2,3,5,4]⟩,⟨60526,![0,1,2,3,5,4]⟩,⟨60528,![0,1,2,3,5,4]⟩,⟨60530,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame0_checked : validFrame frame0 = true := by decide +kernel

def groups0 : List Group :=
  [⟨.column 3,[⟨0,2783,3,false,false,60501⟩]⟩,
   ⟨.column 5,[⟨1,2786,6,false,false,60529⟩]⟩]

theorem match0 : passed cols frame0 groups0 = true := by decide +kernel

theorem cover0 : Covers (List.range' 0 2) :=
  (batch columns_checked frame0_checked match0).transport (by decide +kernel)

def frame1 : Frame :=
  ⟨![0,1,2,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62109,![0,1,2,4,5,3]⟩,⟨62115,![0,1,2,4,5,3]⟩,⟨60564,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60576,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60511,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62101,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60575,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame1_checked : validFrame frame1 = true := by decide +kernel

def groups1 : List Group :=
  [⟨.column 2,[⟨2,2789,6,true,true,60563⟩]⟩]

theorem match1 : passed cols frame1 groups1 = true := by decide +kernel

theorem cover1 : Covers (List.range' 2 1) :=
  (batch columns_checked frame1_checked match1).transport (by decide +kernel)

def groups59 : List Group :=
  [⟨.face 41,[⟨181,3292,4,true,true,251⟩]⟩,
   ⟨.face 57,[⟨182,3295,6,false,false,60576⟩]⟩]

theorem match59 : passed cols frame1 groups59 = true := by decide +kernel

theorem cover59 : Covers (List.range' 181 2) :=
  (batch columns_checked frame1_checked match59).transport (by decide +kernel)

def frame2 : Frame :=
  ⟨![0,1,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62130,![0,1,2,3,4,5]⟩,⟨60598,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60597,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame2_checked : validFrame frame2 = true := by decide +kernel

def groups2 : List Group :=
  [⟨.column 5,[⟨3,2790,2,true,false,62118⟩]⟩]

theorem match2 : passed cols frame2 groups2 = true := by decide +kernel

theorem cover2 : Covers (List.range' 3 1) :=
  (batch columns_checked frame2_checked match2).transport (by decide +kernel)

def groups65 : List Group :=
  [⟨.face 59,[⟨254,3440,2,false,false,357⟩]⟩]

theorem match65 : passed cols frame2 groups65 = true := by decide +kernel

theorem cover65 : Covers (List.range' 254 1) :=
  (batch columns_checked frame2_checked match65).transport (by decide +kernel)

def frame3 : Frame :=
  ⟨![0,1,3,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60580,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60591,![0,1,2,3,5,4]⟩,⟨60593,![0,1,2,3,5,4]⟩,⟨60595,![0,1,2,3,5,4]⟩,⟨60597,![0,1,2,3,5,4]⟩,⟨60599,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60504,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60579,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60592,![0,1,2,3,5,4]⟩,⟨60594,![0,1,2,3,5,4]⟩,⟨60596,![0,1,2,3,5,4]⟩,⟨60598,![0,1,2,3,5,4]⟩,⟨60600,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame3_checked : validFrame frame3 = true := by decide +kernel

def groups3 : List Group :=
  [⟨.column 4,[⟨4,2791,6,false,false,60597⟩]⟩]

theorem match3 : passed cols frame3 groups3 = true := by decide +kernel

theorem cover3 : Covers (List.range' 4 1) :=
  (batch columns_checked frame3_checked match3).transport (by decide +kernel)

def frame50 : Frame :=
  ⟨![0,1,2,3,4],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62067,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60502,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60501,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame50_checked : validFrame frame50 = true := by decide +kernel

def groups50 : List Group :=
  [⟨.face 2,[⟨67,2986,5,false,false,18⟩,⟨68,2987,6,true,true,60501⟩]⟩,
   ⟨.face 4,[⟨69,2988,5,false,false,30⟩,⟨70,2989,6,true,true,60501⟩]⟩,
   ⟨.face 6,[⟨71,2990,5,false,false,42⟩,⟨72,2991,6,true,true,60501⟩]⟩,
   ⟨.face 8,[⟨73,2994,6,true,true,60501⟩]⟩,
   ⟨.face 10,[⟨74,2997,5,false,false,66⟩]⟩,
   ⟨.face 16,[⟨75,3000,6,true,true,60501⟩]⟩,
   ⟨.face 18,[⟨76,3003,6,true,true,60501⟩]⟩,
   ⟨.face 20,[⟨77,3006,6,true,true,60501⟩]⟩,
   ⟨.face 22,[⟨78,3009,6,true,true,60501⟩]⟩,
   ⟨.face 42,[⟨79,3014,5,false,false,66⟩,⟨80,3015,6,true,true,60501⟩]⟩,
   ⟨.face 46,[⟨81,3018,5,false,false,90⟩]⟩]

theorem match50 : passed cols frame50 groups50 = true := by decide +kernel

theorem cover50 : Covers (List.range' 67 15) :=
  (batch columns_checked frame50_checked match50).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover0, ``cover1, ``cover59, ``cover2, ``cover65, ``cover3, ``cover50] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumStress890
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns890

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame60 : Frame :=
  ⟨![0,1,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60580,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,3,4,5]⟩,⟨60579,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame60_checked : validFrame frame60 = true := by decide +kernel

def groups61 : List Group :=
  [⟨.face 1,[⟨186,3305,2,true,true,9⟩]⟩,
   ⟨.face 2,[⟨187,3306,2,true,true,15⟩,⟨188,3307,6,false,false,60580⟩]⟩,
   ⟨.face 3,[⟨189,3308,2,true,true,21⟩,⟨190,3309,6,false,false,60580⟩]⟩,
   ⟨.face 8,[⟨191,3310,2,true,true,51⟩,⟨192,3311,6,false,false,60580⟩]⟩,
   ⟨.face 9,[⟨193,3312,2,true,true,57⟩,⟨194,3313,6,false,false,60580⟩]⟩,
   ⟨.face 10,[⟨195,3314,2,true,true,63⟩,⟨196,3315,6,false,false,60580⟩]⟩,
   ⟨.face 11,[⟨197,3316,2,true,true,69⟩,⟨198,3317,6,false,false,60580⟩]⟩,
   ⟨.face 16,[⟨199,3318,2,true,true,99⟩,⟨200,3319,6,false,false,60580⟩]⟩,
   ⟨.face 17,[⟨201,3320,2,true,true,105⟩,⟨202,3321,6,false,false,60580⟩]⟩,
   ⟨.face 18,[⟨203,3322,2,true,true,111⟩,⟨204,3323,6,false,false,60580⟩]⟩,
   ⟨.face 19,[⟨205,3324,2,true,true,117⟩,⟨206,3325,6,false,false,60580⟩]⟩,
   ⟨.face 24,[⟨207,3326,2,true,true,147⟩,⟨208,3327,6,false,false,60580⟩]⟩,
   ⟨.face 25,[⟨209,3328,2,true,true,153⟩,⟨210,3329,6,false,false,60580⟩]⟩,
   ⟨.face 26,[⟨211,3330,2,true,true,159⟩,⟨212,3331,6,false,false,60580⟩]⟩,
   ⟨.face 27,[⟨213,3332,2,true,true,165⟩,⟨214,3333,6,false,false,60580⟩]⟩,
   ⟨.face 32,[⟨215,3336,2,true,true,195⟩]⟩,
   ⟨.face 33,[⟨216,3339,6,false,false,60580⟩]⟩,
   ⟨.face 35,[⟨217,3344,2,true,true,213⟩,⟨218,3345,6,false,false,60580⟩]⟩,
   ⟨.face 41,[⟨219,3350,2,true,true,249⟩,⟨220,3351,6,false,false,60580⟩]⟩,
   ⟨.face 42,[⟨221,3356,2,true,true,255⟩,⟨222,3357,6,false,false,60580⟩]⟩,
   ⟨.face 43,[⟨223,3360,6,false,false,60580⟩]⟩,
   ⟨.face 46,[⟨224,3364,2,true,true,255⟩,⟨225,3365,5,false,false,114050⟩]⟩,
   ⟨.face 48,[⟨226,3368,2,true,true,291⟩]⟩,
   ⟨.face 50,[⟨227,3371,2,true,true,303⟩]⟩,
   ⟨.face 54,[⟨228,3374,2,true,true,303⟩]⟩,
   ⟨.face 56,[⟨229,3377,2,true,true,339⟩]⟩,
   ⟨.face 58,[⟨230,3380,2,true,true,351⟩]⟩,
   ⟨.face 59,[⟨231,3383,2,true,true,357⟩]⟩]

theorem match61 : passed cols frame60 groups61 = true := by decide +kernel

theorem cover61 : Covers (List.range' 186 46) :=
  (batch columns_checked frame60_checked match61).transport (by decide +kernel)

def frame200 : Frame :=
  ⟨![7,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61501,![1,2,3,4,5,0]⟩,⟨61787,![1,2,3,4,5,0]⟩,⟨61941,![1,2,3,4,5,0]⟩,⟨62011,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62066,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61502,![1,2,3,4,5,0]⟩,⟨61788,![1,2,3,4,5,0]⟩,⟨61942,![1,2,3,4,5,0]⟩,⟨62012,![1,2,3,4,5,0]⟩,⟨62544,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62065,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame200_checked : validFrame frame200 = true := by decide +kernel

def groups216 : List Group :=
  [⟨.face 61,[⟨908,5200,1,false,false,524102⟩,⟨909,5201,6,false,false,62066⟩]⟩]

theorem match216 : passed cols frame200 groups216 = true := by decide +kernel

theorem cover216 : Covers (List.range' 908 2) :=
  (batch columns_checked frame200_checked match216).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover61, ``cover216] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumPacked890_00
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns890

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame4 : Frame :=
  ⟨![0,1,3,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60590,![0,1,2,4,5,3]⟩,⟨60600,![0,1,2,4,5,3]⟩,⟨60610,![0,1,2,4,5,3]⟩,⟨60618,![0,1,2,4,5,3]⟩,⟨60626,![0,1,2,4,5,3]⟩,⟨60630,![0,1,2,4,5,3]⟩,⟨60632,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60518,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60589,![0,1,2,4,5,3]⟩,⟨60599,![0,1,2,4,5,3]⟩,⟨60609,![0,1,2,4,5,3]⟩,⟨60617,![0,1,2,4,5,3]⟩,⟨60625,![0,1,2,4,5,3]⟩,⟨60629,![0,1,2,4,5,3]⟩,⟨60631,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame4_checked : validFrame frame4 = true := by decide +kernel

def groups4 : List Group :=
  [⟨.column 2,[⟨5,2794,2,false,false,60518⟩]⟩,
   ⟨.column 4,[⟨6,2797,4,true,true,60590⟩]⟩]

theorem match4 : passed cols frame4 groups4 = true := by decide +kernel

theorem cover4 : Covers (List.range' 5 2) :=
  (batch columns_checked frame4_checked match4).transport (by decide +kernel)

def frame5 : Frame :=
  ⟨![0,1,4,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,4,5]⟩,⟨60634,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame5_checked : validFrame frame5 = true := by decide +kernel

def groups5 : List Group :=
  [⟨.column 5,[⟨7,2800,3,true,false,62087⟩]⟩]

theorem match5 : passed cols frame5 groups5 = true := by decide +kernel

theorem cover5 : Covers (List.range' 7 1) :=
  (batch columns_checked frame5_checked match5).transport (by decide +kernel)

def groups71 : List Group :=
  [⟨.face 5,[⟨287,3558,3,false,false,34⟩,⟨288,3559,6,true,true,60633⟩]⟩,
   ⟨.face 6,[⟨289,3560,3,false,false,40⟩,⟨290,3561,6,true,true,60633⟩]⟩,
   ⟨.face 7,[⟨291,3562,3,false,false,46⟩,⟨292,3563,6,true,true,60633⟩]⟩,
   ⟨.face 18,[⟨293,3566,6,true,true,60633⟩]⟩,
   ⟨.face 20,[⟨294,3567,3,false,false,124⟩,⟨295,3568,6,true,true,60633⟩]⟩,
   ⟨.face 21,[⟨296,3569,3,false,false,130⟩,⟨297,3570,6,true,true,60633⟩]⟩,
   ⟨.face 22,[⟨298,3571,3,false,false,136⟩,⟨299,3572,6,true,true,60633⟩]⟩,
   ⟨.face 23,[⟨300,3573,3,false,false,142⟩,⟨301,3574,6,true,true,60633⟩]⟩,
   ⟨.face 36,[⟨302,3577,6,true,true,60633⟩]⟩,
   ⟨.face 37,[⟨303,3580,6,true,true,60633⟩]⟩,
   ⟨.face 38,[⟨304,3583,6,true,true,60633⟩]⟩,
   ⟨.face 39,[⟨305,3586,6,true,true,60633⟩]⟩,
   ⟨.face 46,[⟨306,3589,3,false,false,232⟩]⟩,
   ⟨.face 52,[⟨307,3594,3,false,false,316⟩,⟨308,3595,6,true,true,60633⟩]⟩,
   ⟨.face 54,[⟨309,3600,3,false,false,328⟩,⟨310,3601,6,true,true,60633⟩]⟩,
   ⟨.face 55,[⟨311,3604,3,false,false,334⟩]⟩]

theorem match71 : passed cols frame5 groups71 = true := by decide +kernel

theorem cover71 : Covers (List.range' 287 25) :=
  (batch columns_checked frame5_checked match71).transport (by decide +kernel)

def frame6 : Frame :=
  ⟨![0,1,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60636,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,4,5]⟩,⟨60635,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame6_checked : validFrame frame6 = true := by decide +kernel

def groups6 : List Group :=
  [⟨.column 5,[⟨8,2801,2,false,true,62118⟩]⟩]

theorem match6 : passed cols frame6 groups6 = true := by decide +kernel

theorem cover6 : Covers (List.range' 8 1) :=
  (batch columns_checked frame6_checked match6).transport (by decide +kernel)

def groups72 : List Group :=
  [⟨.face 0,[⟨312,3605,6,false,false,60636⟩]⟩,
   ⟨.face 59,[⟨313,3608,2,true,true,357⟩]⟩]

theorem match72 : passed cols frame6 groups72 = true := by decide +kernel

theorem cover72 : Covers (List.range' 312 2) :=
  (batch columns_checked frame6_checked match72).transport (by decide +kernel)

def frame7 : Frame :=
  ⟨![0,1,4,5,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,3,4,5,2]⟩,⟨60579,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60633,![0,1,2,3,5,4]⟩,⟨60635,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60637,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60520,![0,1,3,4,5,2]⟩,⟨60580,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60634,![0,1,2,3,5,4]⟩,⟨60636,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60638,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame7_checked : validFrame frame7 = true := by decide +kernel

def groups7 : List Group :=
  [⟨.column 2,[⟨9,2804,6,false,false,60633⟩]⟩,
   ⟨.column 3,[⟨10,2805,6,true,true,60636⟩]⟩,
   ⟨.column 5,[⟨11,2810,6,true,true,60638⟩]⟩]

theorem match7 : passed cols frame7 groups7 = true := by decide +kernel

theorem cover7 : Covers (List.range' 9 3) :=
  (batch columns_checked frame7_checked match7).transport (by decide +kernel)

def frame8 : Frame :=
  ⟨![0,1,4,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,3,4,5,2]⟩,⟨60589,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60638,![0,1,2,4,5,3]⟩,⟨60644,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60650,![0,1,2,4,5,3]⟩,⟨60654,![0,1,2,4,5,3]⟩,⟨60656,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60530,![0,1,3,4,5,2]⟩,⟨60590,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60637,![0,1,2,4,5,3]⟩,⟨60643,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60649,![0,1,2,4,5,3]⟩,⟨60653,![0,1,2,4,5,3]⟩,⟨60655,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame8_checked : validFrame frame8 = true := by decide +kernel

def groups8 : List Group :=
  [⟨.column 3,[⟨12,2813,3,false,false,60590⟩]⟩,
   ⟨.column 4,[⟨13,2816,6,true,true,60655⟩]⟩]

theorem match8 : passed cols frame8 groups8 = true := by decide +kernel

theorem cover8 : Covers (List.range' 12 2) :=
  (batch columns_checked frame8_checked match8).transport (by decide +kernel)

def frame9 : Frame :=
  ⟨![0,1,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60670,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62158,![0,1,2,3,4,5]⟩,⟨60669,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame9_checked : validFrame frame9 = true := by decide +kernel

def groups9 : List Group :=
  [⟨.column 5,[⟨14,2817,2,false,true,62118⟩]⟩]

theorem match9 : passed cols frame9 groups9 = true := by decide +kernel

theorem cover9 : Covers (List.range' 14 1) :=
  (batch columns_checked frame9_checked match9).transport (by decide +kernel)

def frame10 : Frame :=
  ⟨![0,1,5,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60541,![0,1,3,4,5,2]⟩,⟨60599,![0,1,3,4,5,2]⟩,⟨60637,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60662,![0,1,2,4,5,3]⟩,⟨60668,![0,1,2,4,5,3]⟩,⟨60672,![0,1,2,4,5,3]⟩,⟨60674,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60542,![0,1,3,4,5,2]⟩,⟨60600,![0,1,3,4,5,2]⟩,⟨60638,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60661,![0,1,2,4,5,3]⟩,⟨60667,![0,1,2,4,5,3]⟩,⟨60671,![0,1,2,4,5,3]⟩,⟨60673,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame10_checked : validFrame frame10 = true := by decide +kernel

def groups10 : List Group :=
  [⟨.column 4,[⟨15,2818,6,true,true,60673⟩]⟩]

theorem match10 : passed cols frame10 groups10 = true := by decide +kernel

theorem cover10 : Covers (List.range' 15 1) :=
  (batch columns_checked frame10_checked match10).transport (by decide +kernel)

def frame11 : Frame :=
  ⟨![0,1,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60563,![0,1,3,4,5,2]⟩,⟨60619,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62163,![0,1,3,4,5,2]⟩,⟨62167,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60708,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60564,![0,1,3,4,5,2]⟩,⟨60620,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62156,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60707,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame11_checked : validFrame frame11 = true := by decide +kernel

def groups11 : List Group :=
  [⟨.column 2,[⟨16,2820,3,true,false,64731⟩]⟩]

theorem match11 : passed cols frame11 groups11 = true := by decide +kernel

theorem cover11 : Covers (List.range' 16 1) :=
  (batch columns_checked frame11_checked match11).transport (by decide +kernel)

def groups81 : List Group :=
  [⟨.face 56,[⟨379,3819,6,false,false,60708⟩]⟩,
   ⟨.face 63,[⟨380,3824,4,true,true,287⟩]⟩]

theorem match81 : passed cols frame11 groups81 = true := by decide +kernel

theorem cover81 : Covers (List.range' 379 2) :=
  (batch columns_checked frame11_checked match81).transport (by decide +kernel)

def frame12 : Frame :=
  ⟨![0,1,9,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60575,![0,1,3,4,5,2]⟩,⟨60629,![0,1,3,4,5,2]⟩,⟨60653,![0,1,3,4,5,2]⟩,⟨60671,![0,1,3,4,5,2]⟩,⟨60689,![0,1,3,4,5,2]⟩,⟨60701,![0,1,3,4,5,2]⟩,⟨60707,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60712,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60576,![0,1,3,4,5,2]⟩,⟨60630,![0,1,3,4,5,2]⟩,⟨60654,![0,1,3,4,5,2]⟩,⟨60672,![0,1,3,4,5,2]⟩,⟨60690,![0,1,3,4,5,2]⟩,⟨60702,![0,1,3,4,5,2]⟩,⟨60708,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60711,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame12_checked : validFrame frame12 = true := by decide +kernel

def groups12 : List Group :=
  [⟨.column 4,[⟨17,2823,4,true,true,60653⟩]⟩]

theorem match12 : passed cols frame12 groups12 = true := by decide +kernel

theorem cover12 : Covers (List.range' 17 1) :=
  (batch columns_checked frame12_checked match12).transport (by decide +kernel)

def frame13 : Frame :=
  ⟨![0,1,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,3,4,5,2]⟩,⟨60631,![0,1,3,4,5,2]⟩,⟨60655,![0,1,3,4,5,2]⟩,⟨60673,![0,1,3,4,5,2]⟩,⟨60691,![0,1,3,4,5,2]⟩,⟨60703,![0,1,3,4,5,2]⟩,⟨60709,![0,1,3,4,5,2]⟩,⟨60711,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,3,4,5,2]⟩,⟨60632,![0,1,3,4,5,2]⟩,⟨60656,![0,1,3,4,5,2]⟩,⟨60674,![0,1,3,4,5,2]⟩,⟨60692,![0,1,3,4,5,2]⟩,⟨60704,![0,1,3,4,5,2]⟩,⟨60710,![0,1,3,4,5,2]⟩,⟨60712,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame13_checked : validFrame frame13 = true := by decide +kernel

def groups13 : List Group :=
  [⟨.column 3,[⟨18,2828,3,false,false,60632⟩]⟩]

theorem match13 : passed cols frame13 groups13 = true := by decide +kernel

theorem cover13 : Covers (List.range' 18 1) :=
  (batch columns_checked frame13_checked match13).transport (by decide +kernel)

def frame14 : Frame :=
  ⟨![0,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62115,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60751,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62228,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60874,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60886,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60752,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62233,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60873,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60885,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame14_checked : validFrame frame14 = true := by decide +kernel

def groups14 : List Group :=
  [⟨.column 2,[⟨19,2831,6,false,false,60874⟩]⟩]

theorem match14 : passed cols frame14 groups14 = true := by decide +kernel

theorem cover14 : Covers (List.range' 19 1) :=
  (batch columns_checked frame14_checked match14).transport (by decide +kernel)

def groups99 : List Group :=
  [⟨.face 56,[⟨450,4005,4,false,false,245⟩]⟩,
   ⟨.face 63,[⟨451,4010,4,false,false,287⟩]⟩]

theorem match99 : passed cols frame14 groups99 = true := by decide +kernel

theorem cover99 : Covers (List.range' 450 2) :=
  (batch columns_checked frame14_checked match99).transport (by decide +kernel)

def frame15 : Frame :=
  ⟨![0,2,7,10,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60560,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60755,![0,1,3,4,5,2]⟩,⟨60797,![0,1,3,4,5,2]⟩,⟨60819,![0,1,3,4,5,2]⟩,⟨60849,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60880,![0,1,2,4,5,3]⟩,⟨60884,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60887,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60559,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60756,![0,1,3,4,5,2]⟩,⟨60798,![0,1,3,4,5,2]⟩,⟨60820,![0,1,3,4,5,2]⟩,⟨60850,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60879,![0,1,2,4,5,3]⟩,⟨60883,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60888,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame15_checked : validFrame frame15 = true := by decide +kernel

def groups15 : List Group :=
  [⟨.column 5,[⟨20,2836,6,true,true,60888⟩]⟩]

theorem match15 : passed cols frame15 groups15 = true := by decide +kernel

theorem cover15 : Covers (List.range' 20 1) :=
  (batch columns_checked frame15_checked match15).transport (by decide +kernel)

def frame16 : Frame :=
  ⟨![0,2,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨60564,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62200,![0,1,3,4,5,2]⟩,⟨62223,![0,1,3,4,5,2]⟩,⟨60825,![0,1,3,4,5,2]⟩,⟨60855,![0,1,3,4,5,2]⟩,⟨60873,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60889,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60894,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨60563,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60826,![0,1,3,4,5,2]⟩,⟨60856,![0,1,3,4,5,2]⟩,⟨60874,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60890,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60893,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame16_checked : validFrame frame16 = true := by decide +kernel

def groups16 : List Group :=
  [⟨.column 3,[⟨21,2842,5,true,true,67436⟩]⟩,
   ⟨.column 4,[⟨22,2847,6,true,true,60890⟩]⟩]

theorem match16 : passed cols frame16 groups16 = true := by decide +kernel

theorem cover16 : Covers (List.range' 21 2) :=
  (batch columns_checked frame16_checked match16).transport (by decide +kernel)

def frame17 : Frame :=
  ⟨![0,3,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62258,![0,1,2,3,4,5]⟩,⟨60944,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60943,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame17_checked : validFrame frame17 = true := by decide +kernel

def groups17 : List Group :=
  [⟨.column 5,[⟨23,2848,2,true,false,62118⟩]⟩]

theorem match17 : passed cols frame17 groups17 = true := by decide +kernel

theorem cover17 : Covers (List.range' 23 1) :=
  (batch columns_checked frame17_checked match17).transport (by decide +kernel)

def frame18 : Frame :=
  ⟨![0,3,7,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60618,![0,2,3,4,5,1]⟩,⟨60758,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60925,![0,1,3,4,5,2]⟩,⟨60945,![0,1,3,4,5,2]⟩,⟨60969,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60994,![0,1,2,4,5,3]⟩,⟨60998,![0,1,2,4,5,3]⟩,⟨61000,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60617,![0,2,3,4,5,1]⟩,⟨60757,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨60926,![0,1,3,4,5,2]⟩,⟨60946,![0,1,3,4,5,2]⟩,⟨60970,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60993,![0,1,2,4,5,3]⟩,⟨60997,![0,1,2,4,5,3]⟩,⟨60999,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame18_checked : validFrame frame18 = true := by decide +kernel

def groups18 : List Group :=
  [⟨.column 4,[⟨24,2853,4,false,false,60926⟩]⟩]

theorem match18 : passed cols frame18 groups18 = true := by decide +kernel

theorem cover18 : Covers (List.range' 24 1) :=
  (batch columns_checked frame18_checked match18).transport (by decide +kernel)

def frame19 : Frame :=
  ⟨![0,4,5,7,12],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60774,![0,2,3,4,5,1]⟩,⟨60900,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61011,![0,1,2,3,5,4]⟩,⟨61013,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61015,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60773,![0,2,3,4,5,1]⟩,⟨60899,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61012,![0,1,2,3,5,4]⟩,⟨61014,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61016,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame19_checked : validFrame frame19 = true := by decide +kernel

def groups19 : List Group :=
  [⟨.column 5,[⟨25,2857,2,false,true,69461⟩]⟩]

theorem match19 : passed cols frame19 groups19 = true := by decide +kernel

theorem cover19 : Covers (List.range' 25 1) :=
  (batch columns_checked frame19_checked match19).transport (by decide +kernel)

def frame20 : Frame :=
  ⟨![0,5,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62289,![0,1,2,3,4,5]⟩,⟨61074,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61073,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame20_checked : validFrame frame20 = true := by decide +kernel

def groups20 : List Group :=
  [⟨.column 5,[⟨26,2858,2,true,false,62118⟩,⟨27,2859,6,false,false,62289⟩]⟩]

theorem match20 : passed cols frame20 groups20 = true := by decide +kernel

theorem cover20 : Covers (List.range' 26 2) :=
  (batch columns_checked frame20_checked match20).transport (by decide +kernel)

def groups118 : List Group :=
  [⟨.face 0,[⟨535,4238,2,false,false,3⟩,⟨536,4239,6,true,true,61073⟩]⟩,
   ⟨.face 1,[⟨537,4240,2,false,false,9⟩,⟨538,4241,6,true,true,61073⟩]⟩,
   ⟨.face 2,[⟨539,4242,2,false,false,15⟩]⟩,
   ⟨.face 3,[⟨540,4243,2,false,false,21⟩]⟩,
   ⟨.face 8,[⟨541,4244,2,false,false,51⟩,⟨542,4245,6,true,true,61073⟩]⟩,
   ⟨.face 9,[⟨543,4246,2,false,false,57⟩,⟨544,4247,6,true,true,61073⟩]⟩,
   ⟨.face 10,[⟨545,4248,6,true,true,61073⟩]⟩,
   ⟨.face 11,[⟨546,4249,2,false,false,69⟩,⟨547,4250,6,true,true,61073⟩]⟩,
   ⟨.face 16,[⟨548,4251,2,false,false,99⟩,⟨549,4252,6,true,true,61073⟩]⟩,
   ⟨.face 17,[⟨550,4253,2,false,false,105⟩,⟨551,4254,6,true,true,61073⟩]⟩,
   ⟨.face 18,[⟨552,4255,2,false,false,111⟩,⟨553,4256,6,true,true,61073⟩]⟩,
   ⟨.face 19,[⟨554,4257,2,false,false,117⟩,⟨555,4258,6,true,true,61073⟩]⟩,
   ⟨.face 24,[⟨556,4259,6,true,true,61073⟩]⟩,
   ⟨.face 25,[⟨557,4260,6,true,true,61073⟩]⟩,
   ⟨.face 27,[⟨558,4261,6,true,true,61073⟩]⟩,
   ⟨.face 32,[⟨559,4264,6,true,true,61073⟩]⟩,
   ⟨.face 34,[⟨560,4267,6,true,true,61073⟩]⟩,
   ⟨.face 40,[⟨561,4270,6,true,true,61073⟩]⟩,
   ⟨.face 42,[⟨562,4273,6,true,true,61073⟩]⟩,
   ⟨.face 48,[⟨563,4276,6,true,true,61073⟩]⟩,
   ⟨.face 50,[⟨564,4279,6,true,true,61073⟩]⟩,
   ⟨.face 56,[⟨565,4282,6,true,true,61073⟩]⟩,
   ⟨.face 58,[⟨566,4285,6,true,true,61073⟩]⟩,
   ⟨.face 59,[⟨567,4288,2,false,false,357⟩]⟩]

theorem match118 : passed cols frame20 groups118 = true := by decide +kernel

theorem cover118 : Covers (List.range' 535 33) :=
  (batch columns_checked frame20_checked match118).transport (by decide +kernel)

def frame21 : Frame :=
  ⟨![0,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62232,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61096,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,1,2,3,4,5]⟩,⟨61095,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame21_checked : validFrame frame21 = true := by decide +kernel

def groups21 : List Group :=
  [⟨.column 5,[⟨28,2862,6,true,true,62293⟩]⟩]

theorem match21 : passed cols frame21 groups21 = true := by decide +kernel

theorem cover21 : Covers (List.range' 28 1) :=
  (batch columns_checked frame21_checked match21).transport (by decide +kernel)

def frame22 : Frame :=
  ⟨![0,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62234,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61100,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61099,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame22_checked : validFrame frame22 = true := by decide +kernel

def groups22 : List Group :=
  [⟨.column 3,[⟨29,2863,6,true,true,62293⟩]⟩]

theorem match22 : passed cols frame22 groups22 = true := by decide +kernel

theorem cover22 : Covers (List.range' 29 1) :=
  (batch columns_checked frame22_checked match22).transport (by decide +kernel)

def frame23 : Frame :=
  ⟨![0,9,10,11,12],
   fun i b => (if b then ![⟨0,id⟩,⟨60712,![0,2,3,4,5,1]⟩,⟨60898,![0,2,3,4,5,1]⟩,⟨61010,![0,2,3,4,5,1]⟩,⟨61066,![0,2,3,4,5,1]⟩,⟨61088,![0,2,3,4,5,1]⟩,⟨61110,![0,2,3,4,5,1]⟩,⟨61118,![0,2,3,4,5,1]⟩,⟨61120,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨0,id⟩,⟨60711,![0,2,3,4,5,1]⟩,⟨60897,![0,2,3,4,5,1]⟩,⟨61009,![0,2,3,4,5,1]⟩,⟨61065,![0,2,3,4,5,1]⟩,⟨61087,![0,2,3,4,5,1]⟩,⟨61109,![0,2,3,4,5,1]⟩,⟨61117,![0,2,3,4,5,1]⟩,⟨61119,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame23_checked : validFrame frame23 = true := by decide +kernel

def groups23 : List Group :=
  [⟨.column 1,[⟨30,2866,1,true,true,60712⟩]⟩]

theorem match23 : passed cols frame23 groups23 = true := by decide +kernel

theorem cover23 : Covers (List.range' 30 1) :=
  (batch columns_checked frame23_checked match23).transport (by decide +kernel)

def frame24 : Frame :=
  ⟨![1,2,3,5,12],
   fun i b => (if b then ![⟨60503,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61122,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61133,![0,1,2,3,5,4]⟩,⟨61135,![0,1,2,3,5,4]⟩,⟨61137,![0,1,2,3,5,4]⟩,⟨61139,![0,1,2,3,5,4]⟩,⟨61141,![0,1,2,3,5,4]⟩,⟨61143,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60504,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61121,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61134,![0,1,2,3,5,4]⟩,⟨61136,![0,1,2,3,5,4]⟩,⟨61138,![0,1,2,3,5,4]⟩,⟨61140,![0,1,2,3,5,4]⟩,⟨61142,![0,1,2,3,5,4]⟩,⟨61144,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame24_checked : validFrame frame24 = true := by decide +kernel

def groups24 : List Group :=
  [⟨.column 0,[⟨31,2867,0,false,false,60504⟩,⟨32,2868,6,false,false,61133⟩]⟩,
   ⟨.column 5,[⟨33,2873,6,false,false,61143⟩]⟩]

theorem match24 : passed cols frame24 groups24 = true := by decide +kernel

theorem cover24 : Covers (List.range' 31 3) :=
  (batch columns_checked frame24_checked match24).transport (by decide +kernel)

def frame25 : Frame :=
  ⟨![1,2,3,9,11],
   fun i b => (if b then ![⟨60511,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61150,![0,1,2,4,5,3]⟩,⟨62319,![0,1,2,4,5,3]⟩,⟨62321,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61173,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61178,![0,1,2,3,4,5]⟩]
        else ![⟨60512,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,2,4,5,3]⟩,⟨61149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61174,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61177,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame25_checked : validFrame frame25 = true := by decide +kernel

def groups25 : List Group :=
  [⟨.column 0,[⟨34,2876,0,true,true,60511⟩]⟩,
   ⟨.column 4,[⟨35,2881,6,true,true,61174⟩]⟩]

theorem match25 : passed cols frame25 groups25 = true := by decide +kernel

theorem cover25 : Covers (List.range' 34 2) :=
  (batch columns_checked frame25_checked match25).transport (by decide +kernel)

def groups135 : List Group :=
  [⟨.face 61,[⟨640,4496,6,true,true,61177⟩]⟩]

theorem match135 : passed cols frame25 groups135 = true := by decide +kernel

theorem cover135 : Covers (List.range' 640 1) :=
  (batch columns_checked frame25_checked match135).transport (by decide +kernel)

def frame26 : Frame :=
  ⟨![1,2,3,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨61160,![0,1,2,4,5,3]⟩,⟨61168,![0,1,2,4,5,3]⟩,⟨61174,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61180,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,2,4,5,3]⟩,⟨62310,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61159,![0,1,2,4,5,3]⟩,⟨61167,![0,1,2,4,5,3]⟩,⟨61173,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61179,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame26_checked : validFrame frame26 = true := by decide +kernel

def groups26 : List Group :=
  [⟨.column 1,[⟨36,2884,6,false,false,61160⟩]⟩,
   ⟨.column 2,[⟨37,2887,6,false,false,61168⟩]⟩,
   ⟨.column 3,[⟨38,2892,6,false,false,61174⟩]⟩]

theorem match26 : passed cols frame26 groups26 = true := by decide +kernel

theorem cover26 : Covers (List.range' 36 3) :=
  (batch columns_checked frame26_checked match26).transport (by decide +kernel)

def groups136 : List Group :=
  [⟨.face 33,[⟨641,4500,0,true,true,193⟩,⟨642,4501,4,true,false,272591⟩]⟩,
   ⟨.face 50,[⟨643,4504,0,true,true,301⟩]⟩,
   ⟨.face 56,[⟨644,4507,6,false,false,61180⟩]⟩]

theorem match136 : passed cols frame26 groups136 = true := by decide +kernel

theorem cover136 : Covers (List.range' 641 4) :=
  (batch columns_checked frame26_checked match136).transport (by decide +kernel)

def frame27 : Frame :=
  ⟨![1,2,3,11,12],
   fun i b => (if b then ![⟨60517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61132,![0,1,2,4,5,3]⟩,⟨61144,![0,1,2,4,5,3]⟩,⟨61156,![0,1,2,4,5,3]⟩,⟨61164,![0,1,2,4,5,3]⟩,⟨61172,![0,1,2,4,5,3]⟩,⟨61178,![0,1,2,4,5,3]⟩,⟨61180,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60518,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61131,![0,1,2,4,5,3]⟩,⟨61143,![0,1,2,4,5,3]⟩,⟨61155,![0,1,2,4,5,3]⟩,⟨61163,![0,1,2,4,5,3]⟩,⟨61171,![0,1,2,4,5,3]⟩,⟨61177,![0,1,2,4,5,3]⟩,⟨61179,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame27_checked : validFrame frame27 = true := by decide +kernel

def groups27 : List Group :=
  [⟨.column 0,[⟨39,2895,0,false,false,60518⟩]⟩]

theorem match27 : passed cols frame27 groups27 = true := by decide +kernel

theorem cover27 : Covers (List.range' 39 1) :=
  (batch columns_checked frame27_checked match27).transport (by decide +kernel)

def frame28 : Frame :=
  ⟨![1,2,4,10,11],
   fun i b => (if b then ![⟨62095,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62333,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61202,![0,1,2,4,5,3]⟩,⟨61208,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61214,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61128,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62328,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61201,![0,1,2,4,5,3]⟩,⟨61207,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61213,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame28_checked : validFrame frame28 = true := by decide +kernel

def groups28 : List Group :=
  [⟨.column 3,[⟨40,2898,3,false,false,61128⟩]⟩]

theorem match28 : passed cols frame28 groups28 = true := by decide +kernel

theorem cover28 : Covers (List.range' 40 1) :=
  (batch columns_checked frame28_checked match28).transport (by decide +kernel)

def groups140 : List Group :=
  [⟨.face 50,[⟨669,4571,6,true,true,61213⟩]⟩,
   ⟨.face 56,[⟨670,4575,3,false,false,281086⟩]⟩]

theorem match140 : passed cols frame28 groups140 = true := by decide +kernel

theorem cover140 : Covers (List.range' 669 2) :=
  (batch columns_checked frame28_checked match140).transport (by decide +kernel)

def frame29 : Frame :=
  ⟨![1,2,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62355,![0,1,2,4,5,3]⟩,⟨61258,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61270,![0,1,2,3,4,5]⟩]
        else ![⟨62109,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61150,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62341,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61257,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61269,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame29_checked : validFrame frame29 = true := by decide +kernel

def groups29 : List Group :=
  [⟨.column 2,[⟨41,2902,3,true,false,73915⟩,⟨42,2903,6,true,true,61257⟩]⟩]

theorem match29 : passed cols frame29 groups29 = true := by decide +kernel

theorem cover29 : Covers (List.range' 41 2) :=
  (batch columns_checked frame29_checked match29).transport (by decide +kernel)

def groups144 : List Group :=
  [⟨.face 33,[⟨675,4598,6,false,false,61270⟩]⟩,
   ⟨.face 40,[⟨676,4601,6,false,false,61270⟩]⟩,
   ⟨.face 56,[⟨677,4604,4,true,true,245⟩]⟩,
   ⟨.face 58,[⟨678,4609,4,true,true,257⟩]⟩,
   ⟨.face 59,[⟨679,4612,6,false,false,61270⟩]⟩]

theorem match144 : passed cols frame29 groups144 = true := by decide +kernel

theorem cover144 : Covers (List.range' 675 5) :=
  (batch columns_checked frame29_checked match144).transport (by decide +kernel)

def frame30 : Frame :=
  ⟨![1,2,8,9,11],
   fun i b => (if b then ![⟨60563,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62349,![0,1,3,4,5,2]⟩,⟨61257,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61289,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61294,![0,1,2,3,4,5]⟩]
        else ![⟨60564,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62321,![0,1,3,4,5,2]⟩,⟨62335,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61258,![0,1,3,4,5,2]⟩,⟨62359,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61290,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61293,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame30_checked : validFrame frame30 = true := by decide +kernel

def groups30 : List Group :=
  [⟨.column 0,[⟨43,2906,0,false,false,60564⟩]⟩,
   ⟨.column 4,[⟨44,2911,6,false,false,61289⟩]⟩]

theorem match30 : passed cols frame30 groups30 = true := by decide +kernel

theorem cover30 : Covers (List.range' 43 2) :=
  (batch columns_checked frame30_checked match30).transport (by decide +kernel)

def frame31 : Frame :=
  ⟨![1,2,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61173,![0,1,3,4,5,2]⟩,⟨61207,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61281,![0,1,3,4,5,2]⟩,⟨61289,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61298,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61174,![0,1,3,4,5,2]⟩,⟨61208,![0,1,3,4,5,2]⟩,⟨62350,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61282,![0,1,3,4,5,2]⟩,⟨61290,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61297,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame31_checked : validFrame frame31 = true := by decide +kernel

def groups31 : List Group :=
  [⟨.column 3,[⟨45,2916,3,false,false,61174⟩]⟩]

theorem match31 : passed cols frame31 groups31 = true := by decide +kernel

theorem cover31 : Covers (List.range' 45 1) :=
  (batch columns_checked frame31_checked match31).transport (by decide +kernel)

def groups147 : List Group :=
  [⟨.face 61,[⟨686,4638,6,false,false,61298⟩]⟩]

theorem match147 : passed cols frame31 groups147 = true := by decide +kernel

theorem cover147 : Covers (List.range' 686 1) :=
  (batch columns_checked frame31_checked match147).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover4, ``cover5, ``cover71, ``cover6, ``cover72, ``cover7, ``cover8, ``cover9, ``cover10, ``cover11, ``cover81, ``cover12, ``cover13, ``cover14, ``cover99, ``cover15, ``cover16, ``cover17, ``cover18, ``cover19, ``cover20, ``cover118, ``cover21, ``cover22, ``cover23, ``cover24, ``cover25, ``cover135, ``cover26, ``cover136, ``cover27, ``cover28, ``cover140, ``cover29, ``cover144, ``cover30, ``cover31, ``cover147] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame32 : Frame :=
  ⟨![1,2,9,11,12],
   fun i b => (if b then ![⟨60575,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61177,![0,1,3,4,5,2]⟩,⟨61211,![0,1,3,4,5,2]⟩,⟨61245,![0,1,3,4,5,2]⟩,⟨61269,![0,1,3,4,5,2]⟩,⟨61285,![0,1,3,4,5,2]⟩,⟨61293,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61298,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60576,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61178,![0,1,3,4,5,2]⟩,⟨61212,![0,1,3,4,5,2]⟩,⟨61246,![0,1,3,4,5,2]⟩,⟨61270,![0,1,3,4,5,2]⟩,⟨61286,![0,1,3,4,5,2]⟩,⟨61294,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61297,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame32_checked : validFrame frame32 = true := by decide +kernel

def groups32 : List Group :=
  [⟨.column 2,[⟨46,2921,6,true,true,61294⟩]⟩,
   ⟨.column 3,[⟨47,2926,3,true,true,61177⟩]⟩]

theorem match32 : passed cols frame32 groups32 = true := by decide +kernel

theorem cover32 : Covers (List.range' 46 2) :=
  (batch columns_checked frame32_checked match32).transport (by decide +kernel)

def frame33 : Frame :=
  ⟨![1,3,5,8,12],
   fun i b => (if b then ![⟨60593,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61138,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61301,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61332,![0,1,2,4,5,3]⟩,⟨61340,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61345,![0,1,2,3,5,4]⟩,⟨61347,![0,1,2,3,5,4]⟩,⟨61349,![0,1,2,3,5,4]⟩,⟨0,id⟩]
        else ![⟨60594,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61137,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61302,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61331,![0,1,2,4,5,3]⟩,⟨61339,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61346,![0,1,2,3,5,4]⟩,⟨61348,![0,1,2,3,5,4]⟩,⟨61350,![0,1,2,3,5,4]⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame33_checked : validFrame frame33 = true := by decide +kernel

def groups33 : List Group :=
  [⟨.column 0,[⟨48,2927,0,false,false,60594⟩]⟩]

theorem match33 : passed cols frame33 groups33 = true := by decide +kernel

theorem cover33 : Covers (List.range' 48 1) :=
  (batch columns_checked frame33_checked match33).transport (by decide +kernel)

def frame34 : Frame :=
  ⟨![1,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61168,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61317,![0,1,3,4,5,2]⟩,⟨62382,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61381,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61394,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61400,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨61167,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61318,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨61382,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61393,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61399,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame34_checked : validFrame frame34 = true := by decide +kernel

def groups34 : List Group :=
  [⟨.column 2,[⟨49,2930,2,true,true,61168⟩]⟩]

theorem match34 : passed cols frame34 groups34 = true := by decide +kernel

theorem cover34 : Covers (List.range' 49 1) :=
  (batch columns_checked frame34_checked match34).transport (by decide +kernel)

def groups158 : List Group :=
  [⟨.face 37,[⟨722,4753,0,false,false,217⟩]⟩,
   ⟨.face 61,[⟨723,4756,6,true,true,61399⟩]⟩]

theorem match158 : passed cols frame34 groups158 = true := by decide +kernel

theorem cover158 : Covers (List.range' 722 2) :=
  (batch columns_checked frame34_checked match158).transport (by decide +kernel)

def frame35 : Frame :=
  ⟨![1,3,8,11,12],
   fun i b => (if b then ![⟨60625,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61172,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61321,![0,1,3,4,5,2]⟩,⟨61349,![0,1,3,4,5,2]⟩,⟨61371,![0,1,3,4,5,2]⟩,⟨61385,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61398,![0,1,2,4,5,3]⟩,⟨61400,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60626,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61171,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61322,![0,1,3,4,5,2]⟩,⟨61350,![0,1,3,4,5,2]⟩,⟨61372,![0,1,3,4,5,2]⟩,⟨61386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61397,![0,1,2,4,5,3]⟩,⟨61399,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame35_checked : validFrame frame35 = true := by decide +kernel

def groups35 : List Group :=
  [⟨.column 0,[⟨50,2933,0,true,true,60625⟩]⟩]

theorem match35 : passed cols frame35 groups35 = true := by decide +kernel

theorem cover35 : Covers (List.range' 50 1) :=
  (batch columns_checked frame35_checked match35).transport (by decide +kernel)

def frame36 : Frame :=
  ⟨![1,4,5,11,12],
   fun i b => (if b then ![⟨60637,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61190,![0,2,3,4,5,1]⟩,⟨61306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61408,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61414,![0,1,2,4,5,3]⟩,⟨61418,![0,1,2,4,5,3]⟩,⟨61420,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60638,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61189,![0,2,3,4,5,1]⟩,⟨61305,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61407,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61413,![0,1,2,4,5,3]⟩,⟨61417,![0,1,2,4,5,3]⟩,⟨61419,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame36_checked : validFrame frame36 = true := by decide +kernel

def groups36 : List Group :=
  [⟨.column 0,[⟨51,2934,6,true,true,61407⟩]⟩]

theorem match36 : passed cols frame36 groups36 = true := by decide +kernel

theorem cover36 : Covers (List.range' 51 1) :=
  (batch columns_checked frame36_checked match36).transport (by decide +kernel)

def frame37 : Frame :=
  ⟨![1,4,6,11,12],
   fun i b => (if b then ![⟨60643,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61198,![0,2,3,4,5,1]⟩,⟨61314,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61407,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61426,![0,1,2,4,5,3]⟩,⟨61430,![0,1,2,4,5,3]⟩,⟨61432,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60644,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61197,![0,2,3,4,5,1]⟩,⟨61313,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61408,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61425,![0,1,2,4,5,3]⟩,⟨61429,![0,1,2,4,5,3]⟩,⟨61431,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame37_checked : validFrame frame37 = true := by decide +kernel

def groups37 : List Group :=
  [⟨.column 3,[⟨52,2937,3,false,false,61313⟩]⟩]

theorem match37 : passed cols frame37 groups37 = true := by decide +kernel

theorem cover37 : Covers (List.range' 52 1) :=
  (batch columns_checked frame37_checked match37).transport (by decide +kernel)

def frame38 : Frame :=
  ⟨![1,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61276,![0,2,3,4,5,1]⟩,⟨61382,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62411,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61502,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61508,![0,1,2,3,4,5]⟩]
        else ![⟨62168,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61275,![0,2,3,4,5,1]⟩,⟨61381,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62416,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61501,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61507,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame38_checked : validFrame frame38 = true := by decide +kernel

def groups38 : List Group :=
  [⟨.column 3,[⟨53,2940,6,true,true,61501⟩]⟩]

theorem match38 : passed cols frame38 groups38 = true := by decide +kernel

theorem cover38 : Covers (List.range' 53 1) :=
  (batch columns_checked frame38_checked match38).transport (by decide +kernel)

def frame39 : Frame :=
  ⟨![1,8,9,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨61290,![0,2,3,4,5,1]⟩,⟨61394,![0,2,3,4,5,1]⟩,⟨61434,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61502,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61512,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61289,![0,2,3,4,5,1]⟩,⟨61393,![0,2,3,4,5,1]⟩,⟨61433,![0,2,3,4,5,1]⟩,⟨62413,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61501,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61511,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame39_checked : validFrame frame39 = true := by decide +kernel

def groups39 : List Group :=
  [⟨.column 1,[⟨54,2942,4,true,true,78648⟩]⟩,
   ⟨.column 2,[⟨55,2947,2,false,false,61289⟩]⟩,
   ⟨.column 3,[⟨56,2952,3,false,false,61393⟩]⟩]

theorem match39 : passed cols frame39 groups39 = true := by decide +kernel

theorem cover39 : Covers (List.range' 54 3) :=
  (batch columns_checked frame39_checked match39).transport (by decide +kernel)

def groups170 : List Group :=
  [⟨.face 57,[⟨766,4864,0,true,true,337⟩]⟩]

theorem match170 : passed cols frame39 groups170 = true := by decide +kernel

theorem cover170 : Covers (List.range' 766 1) :=
  (batch columns_checked frame39_checked match170).transport (by decide +kernel)

def frame40 : Frame :=
  ⟨![2,3,4,11,12],
   fun i b => (if b then ![⟨60723,![1,2,3,4,5,0]⟩,⟨61131,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61522,![0,1,2,4,5,3]⟩,⟨61530,![0,1,2,4,5,3]⟩,⟨61538,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61544,![0,1,2,4,5,3]⟩,⟨61546,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60724,![1,2,3,4,5,0]⟩,⟨61132,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61521,![0,1,2,4,5,3]⟩,⟨61529,![0,1,2,4,5,3]⟩,⟨61537,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61543,![0,1,2,4,5,3]⟩,⟨61545,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame40_checked : validFrame frame40 = true := by decide +kernel

def groups40 : List Group :=
  [⟨.column 1,[⟨57,2953,1,true,true,61131⟩]⟩]

theorem match40 : passed cols frame40 groups40 = true := by decide +kernel

theorem cover40 : Covers (List.range' 57 1) :=
  (batch columns_checked frame40_checked match40).transport (by decide +kernel)

def frame41 : Frame :=
  ⟨![2,3,9,11,12],
   fun i b => (if b then ![⟨60769,![1,2,3,4,5,0]⟩,⟨61177,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61543,![0,1,3,4,5,2]⟩,⟨61577,![0,1,3,4,5,2]⟩,⟨61601,![0,1,3,4,5,2]⟩,⟨61617,![0,1,3,4,5,2]⟩,⟨61625,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61630,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60770,![1,2,3,4,5,0]⟩,⟨61178,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61544,![0,1,3,4,5,2]⟩,⟨61578,![0,1,3,4,5,2]⟩,⟨61602,![0,1,3,4,5,2]⟩,⟨61618,![0,1,3,4,5,2]⟩,⟨61626,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61629,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame41_checked : validFrame frame41 = true := by decide +kernel

def groups41 : List Group :=
  [⟨.column 1,[⟨58,2956,6,false,false,61617⟩]⟩]

theorem match41 : passed cols frame41 groups41 = true := by decide +kernel

theorem cover41 : Covers (List.range' 58 1) :=
  (batch columns_checked frame41_checked match41).transport (by decide +kernel)

def frame42 : Frame :=
  ⟨![2,6,7,8,11],
   fun i b => (if b then ![⟨60843,![1,2,3,4,5,0]⟩,⟨62353,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61708,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61761,![0,1,2,3,5,4]⟩,⟨61765,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61770,![0,1,2,3,4,5]⟩]
        else ![⟨60844,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,2,3,4,5,1]⟩,⟨62474,![0,2,3,4,5,1]⟩,⟨61707,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61762,![0,1,2,3,5,4]⟩,⟨61766,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61769,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame42_checked : validFrame frame42 = true := by decide +kernel

def groups42 : List Group :=
  [⟨.column 3,[⟨59,2963,6,false,false,61761⟩]⟩]

theorem match42 : passed cols frame42 groups42 = true := by decide +kernel

theorem cover42 : Covers (List.range' 59 1) :=
  (batch columns_checked frame42_checked match42).transport (by decide +kernel)

def groups189 : List Group :=
  [⟨.face 35,[⟨815,4988,6,false,false,61770⟩]⟩,
   ⟨.face 43,[⟨816,4992,3,true,true,436308⟩]⟩]

theorem match189 : passed cols frame42 groups189 = true := by decide +kernel

theorem cover189 : Covers (List.range' 815 2) :=
  (batch columns_checked frame42_checked match189).transport (by decide +kernel)

def frame43 : Frame :=
  ⟨![2,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61762,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61774,![0,1,2,3,4,5]⟩]
        else ![⟨62233,![1,2,3,4,5,0]⟩,⟨62355,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61583,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62485,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61761,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61773,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame43_checked : validFrame frame43 = true := by decide +kernel

def groups43 : List Group :=
  [⟨.column 2,[⟨60,2967,6,true,true,61761⟩]⟩]

theorem match43 : passed cols frame43 groups43 = true := by decide +kernel

theorem cover43 : Covers (List.range' 60 1) :=
  (batch columns_checked frame43_checked match43).transport (by decide +kernel)

def groups191 : List Group :=
  [⟨.face 42,[⟨818,4998,6,false,false,61774⟩]⟩,
   ⟨.face 58,[⟨819,5001,4,true,true,257⟩]⟩]

theorem match191 : passed cols frame43 groups191 = true := by decide +kernel

theorem cover191 : Covers (List.range' 818 2) :=
  (batch columns_checked frame43_checked match191).transport (by decide +kernel)

def frame44 : Frame :=
  ⟨![2,6,8,9,11],
   fun i b => (if b then ![⟨60855,![1,2,3,4,5,0]⟩,⟨61257,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61720,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61761,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61777,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61782,![0,1,2,3,4,5]⟩]
        else ![⟨60856,![1,2,3,4,5,0]⟩,⟨61258,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62452,![0,2,3,4,5,1]⟩,⟨62478,![0,2,3,4,5,1]⟩,⟨61719,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61762,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61778,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61781,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame44_checked : validFrame frame44 = true := by decide +kernel

def groups44 : List Group :=
  [⟨.column 1,[⟨61,2970,1,false,false,61258⟩]⟩]

theorem match44 : passed cols frame44 groups44 = true := by decide +kernel

theorem cover44 : Covers (List.range' 61 1) :=
  (batch columns_checked frame44_checked match44).transport (by decide +kernel)

def frame45 : Frame :=
  ⟨![2,6,9,10,11],
   fun i b => (if b then ![⟨60865,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨61598,![0,2,3,4,5,1]⟩,⟨62480,![0,2,3,4,5,1]⟩,⟨61730,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨61777,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61786,![0,1,2,3,4,5]⟩]
        else ![⟨60866,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61597,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61729,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61778,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61785,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame45_checked : validFrame frame45 = true := by decide +kernel

def groups45 : List Group :=
  [⟨.column 2,[⟨62,2975,6,true,true,61778⟩]⟩]

theorem match45 : passed cols frame45 groups45 = true := by decide +kernel

theorem cover45 : Covers (List.range' 62 1) :=
  (batch columns_checked frame45_checked match45).transport (by decide +kernel)

def frame46 : Frame :=
  ⟨![2,8,9,11,12],
   fun i b => (if b then ![⟨60893,![1,2,3,4,5,0]⟩,⟨61293,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61626,![0,2,3,4,5,1]⟩,⟨61702,![0,2,3,4,5,1]⟩,⟨61756,![0,2,3,4,5,1]⟩,⟨61782,![0,2,3,4,5,1]⟩,⟨61792,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61798,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨60894,![1,2,3,4,5,0]⟩,⟨61294,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61625,![0,2,3,4,5,1]⟩,⟨61701,![0,2,3,4,5,1]⟩,⟨61755,![0,2,3,4,5,1]⟩,⟨61781,![0,2,3,4,5,1]⟩,⟨61791,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61797,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame46_checked : validFrame frame46 = true := by decide +kernel

def groups46 : List Group :=
  [⟨.column 1,[⟨63,2978,6,true,true,61791⟩]⟩]

theorem match46 : passed cols frame46 groups46 = true := by decide +kernel

theorem cover46 : Covers (List.range' 63 1) :=
  (batch columns_checked frame46_checked match46).transport (by decide +kernel)

def frame47 : Frame :=
  ⟨![3,4,5,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61800,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,2,3,4,5]⟩,⟨61799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame47_checked : validFrame frame47 = true := by decide +kernel

def groups47 : List Group :=
  [⟨.column 5,[⟨64,2979,2,false,true,62118⟩]⟩]

theorem match47 : passed cols frame47 groups47 = true := by decide +kernel

theorem cover47 : Covers (List.range' 64 1) :=
  (batch columns_checked frame47_checked match47).transport (by decide +kernel)

def frame48 : Frame :=
  ⟨![4,6,7,11,12],
   fun i b => (if b then ![⟨61033,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61667,![1,2,3,4,5,0]⟩,⟨61833,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61958,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61996,![0,1,2,4,5,3]⟩,⟨62000,![0,1,2,4,5,3]⟩,⟨62002,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61034,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61668,![1,2,3,4,5,0]⟩,⟨61834,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61957,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61995,![0,1,2,4,5,3]⟩,⟨61999,![0,1,2,4,5,3]⟩,⟨62001,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame48_checked : validFrame frame48 = true := by decide +kernel

def groups48 : List Group :=
  [⟨.column 3,[⟨65,2982,3,false,false,61834⟩]⟩]

theorem match48 : passed cols frame48 groups48 = true := by decide +kernel

theorem cover48 : Covers (List.range' 65 1) :=
  (batch columns_checked frame48_checked match48).transport (by decide +kernel)

def frame49 : Frame :=
  ⟨![8,9,10,11,12],
   fun i b => (if b then ![⟨61119,![1,2,3,4,5,0]⟩,⟨61511,![1,2,3,4,5,0]⟩,⟨61797,![1,2,3,4,5,0]⟩,⟨61951,![1,2,3,4,5,0]⟩,⟨62021,![1,2,3,4,5,0]⟩,⟨62053,![1,2,3,4,5,0]⟩,⟨62063,![1,2,3,4,5,0]⟩,⟨62065,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩]
        else ![⟨61120,![1,2,3,4,5,0]⟩,⟨61512,![1,2,3,4,5,0]⟩,⟨61798,![1,2,3,4,5,0]⟩,⟨61952,![1,2,3,4,5,0]⟩,⟨62022,![1,2,3,4,5,0]⟩,⟨62054,![1,2,3,4,5,0]⟩,⟨62064,![1,2,3,4,5,0]⟩,⟨62066,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame49_checked : validFrame frame49 = true := by decide +kernel

def groups49 : List Group :=
  [⟨.column 1,[⟨66,2985,6,true,true,62066⟩]⟩]

theorem match49 : passed cols frame49 groups49 = true := by decide +kernel

theorem cover49 : Covers (List.range' 66 1) :=
  (batch columns_checked frame49_checked match49).transport (by decide +kernel)

def frame51 : Frame :=
  ⟨![0,1,2,3,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62070,![0,1,2,3,4,5]⟩,⟨62071,![0,1,2,3,4,5]⟩,⟨62072,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62073,![0,1,2,3,4,5]⟩,⟨60504,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60503,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame51_checked : validFrame frame51 = true := by decide +kernel

def groups51 : List Group :=
  [⟨.face 1,[⟨82,3019,6,false,false,60504⟩]⟩,
   ⟨.face 32,[⟨83,3022,6,false,false,60504⟩]⟩,
   ⟨.face 33,[⟨84,3026,4,false,true,587⟩,⟨85,3027,6,false,false,60504⟩]⟩,
   ⟨.face 48,[⟨86,3030,6,false,false,60504⟩]⟩,
   ⟨.face 63,[⟨87,3039,4,true,true,287⟩]⟩]

theorem match51 : passed cols frame51 groups51 = true := by decide +kernel

theorem cover51 : Covers (List.range' 82 6) :=
  (batch columns_checked frame51_checked match51).transport (by decide +kernel)

def frame52 : Frame :=
  ⟨![0,1,2,3,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62077,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60516,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62069,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨62080,![0,1,2,3,5,4]⟩,⟨62083,![0,1,2,3,5,4]⟩,⟨62085,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60515,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame52_checked : validFrame frame52 = true := by decide +kernel

def groups52 : List Group :=
  [⟨.face 50,[⟨88,3044,6,false,false,60516⟩,⟨89,3045,6,true,true,60515⟩]⟩,
   ⟨.face 54,[⟨90,3050,5,false,false,138⟩]⟩]

theorem match52 : passed cols frame52 groups52 = true := by decide +kernel

theorem cover52 : Covers (List.range' 88 3) :=
  (batch columns_checked frame52_checked match52).transport (by decide +kernel)

def frame53 : Frame :=
  ⟨![0,1,2,3,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62078,![0,1,2,3,5,4]⟩,⟨62081,![0,1,2,3,5,4]⟩,⟨62084,![0,1,2,3,5,4]⟩,⟨60511,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60518,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60512,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60517,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame53_checked : validFrame frame53 = true := by decide +kernel

def groups53 : List Group :=
  [⟨.face 34,[⟨91,3053,4,false,true,593⟩]⟩,
   ⟨.face 40,[⟨92,3055,3,false,false,97402⟩]⟩,
   ⟨.face 49,[⟨93,3060,4,true,true,203⟩,⟨94,3061,6,false,false,60518⟩]⟩,
   ⟨.face 52,[⟨95,3064,6,true,true,60517⟩]⟩,
   ⟨.face 54,[⟨96,3069,4,true,true,233⟩]⟩]

theorem match53 : passed cols frame53 groups53 = true := by decide +kernel

theorem cover53 : Covers (List.range' 91 6) :=
  (batch columns_checked frame53_checked match53).transport (by decide +kernel)

def frame54 : Frame :=
  ⟨![0,1,2,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62086,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,4,5]⟩,⟨60520,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60519,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame54_checked : validFrame frame54 = true := by decide +kernel

def groups54 : List Group :=
  [⟨.face 1,[⟨97,3070,3,false,false,10⟩,⟨98,3071,6,true,true,60519⟩]⟩,
   ⟨.face 2,[⟨99,3072,3,false,false,16⟩,⟨100,3073,3,true,false,400⟩,⟨101,3074,6,true,true,60519⟩]⟩,
   ⟨.face 3,[⟨102,3075,3,false,false,22⟩,⟨103,3076,6,true,true,60519⟩]⟩,
   ⟨.face 4,[⟨104,3079,6,true,true,60519⟩]⟩,
   ⟨.face 5,[⟨105,3082,6,true,true,60519⟩]⟩,
   ⟨.face 6,[⟨106,3085,6,true,true,60519⟩]⟩,
   ⟨.face 7,[⟨107,3088,6,true,true,60519⟩]⟩,
   ⟨.face 16,[⟨108,3089,3,false,false,100⟩,⟨109,3090,6,true,true,60519⟩]⟩,
   ⟨.face 17,[⟨110,3091,3,false,false,106⟩,⟨111,3092,6,true,true,60519⟩]⟩,
   ⟨.face 18,[⟨112,3093,3,false,false,112⟩,⟨113,3094,6,true,true,60519⟩]⟩,
   ⟨.face 19,[⟨114,3095,3,false,false,118⟩,⟨115,3096,6,true,true,60519⟩]⟩,
   ⟨.face 20,[⟨116,3101,3,false,false,124⟩,⟨117,3102,6,true,true,60519⟩]⟩,
   ⟨.face 22,[⟨118,3105,6,true,true,60519⟩]⟩,
   ⟨.face 23,[⟨119,3108,6,true,true,60519⟩]⟩,
   ⟨.face 32,[⟨120,3111,6,true,true,60519⟩]⟩,
   ⟨.face 33,[⟨121,3116,3,false,false,202⟩,⟨122,3117,6,true,true,60519⟩]⟩,
   ⟨.face 34,[⟨123,3120,6,true,true,60519⟩]⟩,
   ⟨.face 35,[⟨124,3125,3,false,false,214⟩,⟨125,3126,6,true,true,60519⟩]⟩,
   ⟨.face 42,[⟨126,3129,3,false,false,208⟩]⟩,
   ⟨.face 48,[⟨127,3132,6,true,true,60519⟩]⟩,
   ⟨.face 49,[⟨128,3137,3,false,false,298⟩,⟨129,3138,6,true,true,60519⟩]⟩,
   ⟨.face 50,[⟨130,3144,3,false,false,304⟩,⟨131,3145,6,true,true,60519⟩]⟩,
   ⟨.face 51,[⟨132,3148,6,true,true,60519⟩]⟩,
   ⟨.face 54,[⟨133,3153,6,true,true,60519⟩]⟩,
   ⟨.face 56,[⟨134,3158,3,false,false,292⟩,⟨135,3159,6,true,true,60519⟩]⟩]

theorem match54 : passed cols frame54 groups54 = true := by decide +kernel

theorem cover54 : Covers (List.range' 97 39) :=
  (batch columns_checked frame54_checked match54).transport (by decide +kernel)

def frame55 : Frame :=
  ⟨![0,1,2,4,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60526,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62068,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62089,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60525,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame55_checked : validFrame frame55 = true := by decide +kernel

def groups55 : List Group :=
  [⟨.face 2,[⟨136,3164,5,true,true,18⟩,⟨137,3165,6,false,false,60526⟩]⟩,
   ⟨.face 9,[⟨138,3170,5,true,true,60⟩,⟨139,3171,6,false,false,60526⟩]⟩,
   ⟨.face 10,[⟨140,3172,5,true,true,66⟩,⟨141,3173,6,false,false,60526⟩]⟩,
   ⟨.face 11,[⟨142,3176,6,false,false,60526⟩]⟩,
   ⟨.face 18,[⟨143,3181,6,false,false,60526⟩]⟩,
   ⟨.face 24,[⟨144,3184,6,false,false,60526⟩]⟩,
   ⟨.face 26,[⟨145,3187,6,false,false,60526⟩]⟩,
   ⟨.face 32,[⟨146,3190,5,true,true,6⟩]⟩,
   ⟨.face 34,[⟨147,3193,5,true,true,18⟩]⟩,
   ⟨.face 46,[⟨148,3196,5,true,true,90⟩]⟩]

theorem match55 : passed cols frame55 groups55 = true := by decide +kernel

theorem cover55 : Covers (List.range' 136 13) :=
  (batch columns_checked frame55_checked match55).transport (by decide +kernel)

def frame56 : Frame :=
  ⟨![0,1,2,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62090,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62093,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62095,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62087,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame56_checked : validFrame frame56 = true := by decide +kernel

def groups56 : List Group :=
  [⟨.face 0,[⟨149,3201,3,false,false,4⟩,⟨150,3202,6,true,true,60529⟩]⟩,
   ⟨.face 2,[⟨151,3205,6,true,true,60529⟩]⟩,
   ⟨.face 8,[⟨152,3208,3,false,false,4⟩]⟩,
   ⟨.face 10,[⟨153,3211,3,false,false,16⟩]⟩,
   ⟨.face 33,[⟨154,3214,3,false,false,202⟩]⟩,
   ⟨.face 34,[⟨155,3215,3,false,false,208⟩,⟨156,3216,6,false,false,60530⟩,⟨157,3217,6,true,true,60529⟩]⟩,
   ⟨.face 35,[⟨158,3222,3,false,false,214⟩,⟨159,3223,6,true,true,60529⟩]⟩,
   ⟨.face 36,[⟨160,3228,3,false,false,220⟩,⟨161,3229,6,true,true,60529⟩]⟩,
   ⟨.face 38,[⟨162,3234,3,false,false,232⟩,⟨163,3235,6,true,true,60529⟩]⟩,
   ⟨.face 44,[⟨164,3238,3,false,false,220⟩]⟩,
   ⟨.face 46,[⟨165,3243,3,false,false,232⟩,⟨166,3244,6,true,true,60529⟩]⟩,
   ⟨.face 48,[⟨167,3247,6,true,true,60529⟩]⟩,
   ⟨.face 56,[⟨168,3250,6,true,true,60529⟩]⟩,
   ⟨.face 58,[⟨169,3253,6,true,true,60529⟩]⟩,
   ⟨.face 60,[⟨170,3259,2,true,true,100516⟩,⟨171,3260,6,true,true,60529⟩]⟩,
   ⟨.face 62,[⟨172,3265,6,true,true,60529⟩]⟩]

theorem match56 : passed cols frame56 groups56 = true := by decide +kernel

theorem cover56 : Covers (List.range' 149 24) :=
  (batch columns_checked frame56_checked match56).transport (by decide +kernel)

def frame57 : Frame :=
  ⟨![0,1,2,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62072,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60538,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62097,![0,1,2,3,5,4]⟩,⟨62099,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62101,![0,1,2,3,4,5]⟩,⟨60537,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame57_checked : validFrame frame57 = true := by decide +kernel

def groups57 : List Group :=
  [⟨.face 9,[⟨173,3266,4,true,false,443⟩,⟨174,3267,6,true,true,60537⟩]⟩,
   ⟨.face 40,[⟨175,3270,4,true,false,629⟩]⟩,
   ⟨.face 41,[⟨176,3273,6,true,true,60537⟩]⟩,
   ⟨.face 63,[⟨177,3280,4,false,false,287⟩]⟩]

theorem match57 : passed cols frame57 groups57 = true := by decide +kernel

theorem cover57 : Covers (List.range' 173 5) :=
  (batch columns_checked frame57_checked match57).transport (by decide +kernel)

def frame58 : Frame :=
  ⟨![0,1,2,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62085,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62108,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60574,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62094,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62114,![0,1,2,4,5,3]⟩,⟨62117,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60573,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame58_checked : validFrame frame58 = true := by decide +kernel

def groups58 : List Group :=
  [⟨.face 26,[⟨178,3283,6,true,true,60573⟩]⟩,
   ⟨.face 28,[⟨179,3286,6,true,true,60573⟩]⟩,
   ⟨.face 58,[⟨180,3289,6,true,true,60573⟩]⟩]

theorem match58 : passed cols frame58 groups58 = true := by decide +kernel

theorem cover58 : Covers (List.range' 178 3) :=
  (batch columns_checked frame58_checked match58).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover32, ``cover33, ``cover34, ``cover158, ``cover35, ``cover36, ``cover37, ``cover38, ``cover39, ``cover170, ``cover40, ``cover41, ``cover42, ``cover189, ``cover43, ``cover191, ``cover44, ``cover45, ``cover46, ``cover47, ``cover48, ``cover49, ``cover51, ``cover52, ``cover53, ``cover54, ``cover55, ``cover56, ``cover57, ``cover58] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame59 : Frame :=
  ⟨![0,1,2,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62110,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60568,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60578,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62095,![0,1,2,4,5,3]⟩,⟨62102,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62116,![0,1,2,4,5,3]⟩,⟨60567,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60577,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame59_checked : validFrame frame59 = true := by decide +kernel

def groups60 : List Group :=
  [⟨.face 49,[⟨183,3298,6,true,true,60577⟩]⟩,
   ⟨.face 50,[⟨184,3301,3,false,false,304⟩]⟩,
   ⟨.face 58,[⟨185,3304,6,true,true,60577⟩]⟩]

theorem match60 : passed cols frame59 groups60 = true := by decide +kernel

theorem cover60 : Covers (List.range' 183 3) :=
  (batch columns_checked frame59_checked match60).transport (by decide +kernel)

def frame61 : Frame :=
  ⟨![0,1,3,4,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62119,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60584,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62121,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60583,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame61_checked : validFrame frame61 = true := by decide +kernel

def groups62 : List Group :=
  [⟨.face 2,[⟨232,3384,6,true,true,60583⟩]⟩,
   ⟨.face 6,[⟨233,3385,6,true,true,60583⟩]⟩,
   ⟨.face 16,[⟨234,3388,6,true,true,60583⟩]⟩,
   ⟨.face 18,[⟨235,3391,6,true,true,60583⟩]⟩,
   ⟨.face 22,[⟨236,3394,6,true,true,60583⟩]⟩]

theorem match62 : passed cols frame61 groups62 = true := by decide +kernel

theorem cover62 : Covers (List.range' 232 5) :=
  (batch columns_checked frame61_checked match62).transport (by decide +kernel)

def frame62 : Frame :=
  ⟨![0,1,3,4,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62123,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60590,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62120,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62124,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame62_checked : validFrame frame62 = true := by decide +kernel

def groups63 : List Group :=
  [⟨.face 34,[⟨237,3395,2,false,true,591⟩,⟨238,3396,2,true,true,207⟩,⟨239,3397,6,false,false,60590⟩]⟩,
   ⟨.face 35,[⟨240,3400,6,false,false,60590⟩]⟩,
   ⟨.face 42,[⟨241,3405,2,true,true,255⟩,⟨242,3406,6,false,false,60590⟩]⟩,
   ⟨.face 44,[⟨243,3409,2,true,true,243⟩]⟩,
   ⟨.face 50,[⟨244,3412,6,false,false,60590⟩]⟩,
   ⟨.face 52,[⟨245,3415,2,true,true,291⟩]⟩,
   ⟨.face 54,[⟨246,3420,2,true,true,303⟩,⟨247,3421,6,false,false,60590⟩]⟩]

theorem match63 : passed cols frame62 groups63 = true := by decide +kernel

theorem cover63 : Covers (List.range' 237 11) :=
  (batch columns_checked frame62_checked match63).transport (by decide +kernel)

def frame63 : Frame :=
  ⟨![0,1,3,5,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62125,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62127,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62128,![0,1,2,3,4,5]⟩,⟨60594,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62071,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60593,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame63_checked : validFrame frame63 = true := by decide +kernel

def groups64 : List Group :=
  [⟨.face 5,[⟨248,3422,4,false,true,419⟩,⟨249,3423,6,false,false,60594⟩]⟩,
   ⟨.face 36,[⟨250,3426,4,false,true,605⟩,⟨251,3427,6,false,false,60594⟩]⟩,
   ⟨.face 52,[⟨252,3430,6,false,false,60594⟩]⟩,
   ⟨.face 63,[⟨253,3437,4,true,true,287⟩]⟩]

theorem match64 : passed cols frame63 groups64 = true := by decide +kernel

theorem cover64 : Covers (List.range' 248 6) :=
  (batch columns_checked frame63_checked match64).transport (by decide +kernel)

def frame64 : Frame :=
  ⟨![0,1,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60600,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62073,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62118,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,3,5,4]⟩,⟨62128,![0,1,2,3,5,4]⟩,⟨62129,![0,1,2,3,5,4]⟩,⟨62130,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60599,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame64_checked : validFrame frame64 = true := by decide +kernel

def groups66 : List Group :=
  [⟨.face 32,[⟨255,3446,4,true,false,117967⟩,⟨256,3447,6,true,true,60599⟩]⟩,
   ⟨.face 36,[⟨257,3452,6,true,true,60599⟩]⟩,
   ⟨.face 52,[⟨258,3457,6,true,true,60599⟩]⟩,
   ⟨.face 61,[⟨259,3463,4,false,false,118310⟩]⟩,
   ⟨.face 63,[⟨260,3472,6,false,false,60600⟩]⟩]

theorem match66 : passed cols frame64 groups66 = true := by decide +kernel

theorem cover66 : Covers (List.range' 255 6) :=
  (batch columns_checked frame64_checked match66).transport (by decide +kernel)

def frame65 : Frame :=
  ⟨![0,1,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62081,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62126,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62140,![0,1,2,3,5,4]⟩,⟨62141,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60618,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62132,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62142,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60617,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame65_checked : validFrame frame65 = true := by decide +kernel

def groups67 : List Group :=
  [⟨.face 34,[⟨261,3475,6,true,true,60617⟩]⟩]

theorem match67 : passed cols frame65 groups67 = true := by decide +kernel

theorem cover67 : Covers (List.range' 261 1) :=
  (batch columns_checked frame65_checked match67).transport (by decide +kernel)

def frame66 : Frame :=
  ⟨![0,1,3,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62122,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62139,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62143,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60624,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62083,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62134,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60623,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame66_checked : validFrame frame66 = true := by decide +kernel

def groups68 : List Group :=
  [⟨.face 48,[⟨262,3478,5,false,true,486⟩]⟩]

theorem match68 : passed cols frame66 groups68 = true := by decide +kernel

theorem cover68 : Covers (List.range' 262 1) :=
  (batch columns_checked frame66_checked match68).transport (by decide +kernel)

def frame67 : Frame :=
  ⟨![0,1,3,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62084,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62128,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60619,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60626,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62135,![0,1,2,4,5,3]⟩,⟨62140,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨60620,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60625,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame67_checked : validFrame frame67 = true := by decide +kernel

def groups69 : List Group :=
  [⟨.face 0,[⟨263,3483,4,false,false,5⟩]⟩,
   ⟨.face 16,[⟨264,3488,4,false,false,5⟩]⟩,
   ⟨.face 32,[⟨265,3491,6,true,true,60625⟩]⟩,
   ⟨.face 37,[⟨266,3494,6,true,true,60625⟩]⟩,
   ⟨.face 38,[⟨267,3497,4,false,false,233⟩]⟩,
   ⟨.face 44,[⟨268,3501,3,false,true,125229⟩,⟨269,3502,4,false,false,269⟩]⟩,
   ⟨.face 48,[⟨270,3505,4,true,false,581⟩,⟨271,3506,6,true,true,60625⟩]⟩,
   ⟨.face 50,[⟨272,3511,4,false,false,209⟩]⟩,
   ⟨.face 53,[⟨273,3514,6,true,true,60625⟩]⟩,
   ⟨.face 63,[⟨274,3522,3,false,false,125382⟩,⟨275,3523,4,false,false,287⟩]⟩]

theorem match69 : passed cols frame67 groups69 = true := by decide +kernel

theorem cover69 : Covers (List.range' 263 13) :=
  (batch columns_checked frame67_checked match69).transport (by decide +kernel)

def frame68 : Frame :=
  ⟨![0,1,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62124,![0,1,2,4,5,3]⟩,⟨62130,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62142,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62144,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60632,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62137,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60631,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame68_checked : validFrame frame68 = true := by decide +kernel

def groups70 : List Group :=
  [⟨.face 16,[⟨276,3526,6,false,false,60632⟩]⟩,
   ⟨.face 36,[⟨277,3529,6,false,false,60632⟩]⟩,
   ⟨.face 49,[⟨278,3532,2,true,true,297⟩]⟩,
   ⟨.face 50,[⟨279,3535,2,true,true,303⟩]⟩,
   ⟨.face 54,[⟨280,3541,1,false,true,127233⟩,⟨281,3542,2,true,true,303⟩,⟨282,3543,6,false,false,60632⟩]⟩,
   ⟨.face 56,[⟨283,3546,6,false,false,60632⟩]⟩,
   ⟨.face 60,[⟨284,3551,2,true,true,339⟩,⟨285,3552,6,false,false,60632⟩]⟩,
   ⟨.face 61,[⟨286,3557,2,true,true,345⟩]⟩]

theorem match70 : passed cols frame68 groups70 = true := by decide +kernel

theorem cover70 : Covers (List.range' 276 11) :=
  (batch columns_checked frame68_checked match70).transport (by decide +kernel)

def frame69 : Frame :=
  ⟨![0,1,4,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62118,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60638,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62087,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62145,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60637,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame69_checked : validFrame frame69 = true := by decide +kernel

def groups73 : List Group :=
  [⟨.face 32,[⟨314,3612,3,true,true,127952⟩]⟩,
   ⟨.face 40,[⟨315,3616,3,true,true,128016⟩]⟩,
   ⟨.face 42,[⟨316,3620,3,true,true,128032⟩]⟩,
   ⟨.face 43,[⟨317,3624,3,true,true,128040⟩]⟩,
   ⟨.face 45,[⟨318,3628,3,true,true,128056⟩]⟩,
   ⟨.face 46,[⟨319,3635,2,false,false,128058⟩,⟨320,3636,3,true,true,128064⟩]⟩,
   ⟨.face 47,[⟨321,3641,6,true,true,60637⟩]⟩,
   ⟨.face 48,[⟨322,3649,3,true,true,128080⟩,⟨323,3650,6,false,false,60638⟩]⟩,
   ⟨.face 49,[⟨324,3656,2,false,false,128082⟩,⟨325,3657,6,false,false,60638⟩]⟩,
   ⟨.face 50,[⟨326,3661,3,true,true,128096⟩]⟩,
   ⟨.face 51,[⟨327,3667,2,false,false,128098⟩,⟨328,3668,6,false,false,60638⟩]⟩,
   ⟨.face 52,[⟨329,3672,2,false,false,128106⟩]⟩,
   ⟨.face 54,[⟨330,3679,2,false,false,128122⟩,⟨331,3680,3,true,true,128128⟩]⟩,
   ⟨.face 56,[⟨332,3684,3,true,true,128144⟩]⟩,
   ⟨.face 58,[⟨333,3692,3,true,true,128160⟩,⟨334,3693,6,false,false,60638⟩]⟩,
   ⟨.face 62,[⟨335,3703,2,false,false,128186⟩,⟨336,3704,3,false,true,128193⟩,⟨337,3705,3,true,true,128192⟩,⟨338,3706,6,false,false,60638⟩]⟩]

theorem match73 : passed cols frame69 groups73 = true := by decide +kernel

theorem cover73 : Covers (List.range' 314 25) :=
  (batch columns_checked frame69_checked match73).transport (by decide +kernel)

def frame70 : Frame :=
  ⟨![0,1,4,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62091,![0,1,3,4,5,2]⟩,⟨62121,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62147,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62150,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60646,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60645,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame70_checked : validFrame frame70 = true := by decide +kernel

def groups74 : List Group :=
  [⟨.face 8,[⟨339,3709,5,false,false,54⟩]⟩,
   ⟨.face 14,[⟨340,3710,6,true,true,60645⟩]⟩,
   ⟨.face 30,[⟨341,3713,6,true,true,60645⟩]⟩,
   ⟨.face 36,[⟨342,3716,5,false,false,30⟩]⟩,
   ⟨.face 38,[⟨343,3719,5,false,false,42⟩]⟩,
   ⟨.face 40,[⟨344,3722,5,false,false,54⟩]⟩,
   ⟨.face 42,[⟨345,3725,5,false,false,66⟩]⟩]

theorem match74 : passed cols frame70 groups74 = true := by decide +kernel

theorem cover74 : Covers (List.range' 339 7) :=
  (batch columns_checked frame70_checked match74).transport (by decide +kernel)

def frame71 : Frame :=
  ⟨![0,1,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62093,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62145,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60650,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62148,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62151,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60649,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame71_checked : validFrame frame71 = true := by decide +kernel

def groups75 : List Group :=
  [⟨.face 0,[⟨346,3730,6,false,false,60650⟩]⟩,
   ⟨.face 37,[⟨347,3735,3,true,true,226⟩,⟨348,3736,6,false,false,60650⟩]⟩,
   ⟨.face 38,[⟨349,3737,3,false,true,616⟩,⟨350,3738,3,true,true,232⟩,⟨351,3739,6,false,false,60650⟩]⟩,
   ⟨.face 42,[⟨352,3742,6,false,false,60650⟩]⟩,
   ⟨.face 47,[⟨353,3745,6,false,false,60650⟩]⟩,
   ⟨.face 60,[⟨354,3748,6,false,false,60650⟩]⟩,
   ⟨.face 62,[⟨355,3751,6,false,false,60650⟩]⟩]

theorem match75 : passed cols frame71 groups75 = true := by decide +kernel

theorem cover75 : Covers (List.range' 346 10) :=
  (batch columns_checked frame71_checked match75).transport (by decide +kernel)

def frame72 : Frame :=
  ⟨![0,1,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62123,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62149,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62152,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60654,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62146,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60653,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame72_checked : validFrame frame72 = true := by decide +kernel

def groups76 : List Group :=
  [⟨.face 8,[⟨356,3754,6,true,true,60653⟩]⟩,
   ⟨.face 10,[⟨357,3757,6,true,true,60653⟩]⟩,
   ⟨.face 32,[⟨358,3760,2,false,false,195⟩]⟩,
   ⟨.face 34,[⟨359,3763,2,false,false,207⟩]⟩,
   ⟨.face 36,[⟨360,3766,2,false,false,195⟩]⟩,
   ⟨.face 38,[⟨361,3769,2,false,false,207⟩]⟩,
   ⟨.face 42,[⟨362,3770,2,false,false,255⟩,⟨363,3771,6,true,true,60653⟩]⟩,
   ⟨.face 43,[⟨364,3774,6,true,true,60653⟩]⟩,
   ⟨.face 47,[⟨365,3777,6,true,true,60653⟩]⟩,
   ⟨.face 56,[⟨366,3780,2,false,false,339⟩]⟩,
   ⟨.face 60,[⟨367,3783,6,true,true,60653⟩]⟩,
   ⟨.face 62,[⟨368,3786,6,true,true,60653⟩]⟩]

theorem match76 : passed cols frame72 groups76 = true := by decide +kernel

theorem cover76 : Covers (List.range' 356 13) :=
  (batch columns_checked frame72_checked match76).transport (by decide +kernel)

def frame73 : Frame :=
  ⟨![0,1,5,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62153,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62156,![0,1,2,3,4,5]⟩,⟨60664,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62099,![0,1,3,4,5,2]⟩,⟨62127,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60663,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame73_checked : validFrame frame73 = true := by decide +kernel

def groups77 : List Group :=
  [⟨.face 13,[⟨369,3787,6,false,false,60664⟩]⟩,
   ⟨.face 63,[⟨370,3792,4,true,true,287⟩]⟩]

theorem match77 : passed cols frame73 groups77 = true := by decide +kernel

theorem cover77 : Covers (List.range' 369 2) :=
  (batch columns_checked frame73_checked match77).transport (by decide +kernel)

def frame74 : Frame :=
  ⟨![0,1,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62157,![0,1,2,3,4,5]⟩,⟨60666,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62100,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60665,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame74_checked : validFrame frame74 = true := by decide +kernel

def groups78 : List Group :=
  [⟨.face 21,[⟨371,3793,6,true,true,60665⟩]⟩,
   ⟨.face 22,[⟨372,3794,6,true,true,60665⟩]⟩,
   ⟨.face 23,[⟨373,3795,6,true,true,60665⟩]⟩]

theorem match78 : passed cols frame74 groups78 = true := by decide +kernel

theorem cover78 : Covers (List.range' 371 3) :=
  (batch columns_checked frame74_checked match78).transport (by decide +kernel)

def frame75 : Frame :=
  ⟨![0,1,5,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62101,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62146,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62155,![0,1,2,4,5,3]⟩,⟨62156,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62158,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60672,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62129,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60671,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame75_checked : validFrame frame75 = true := by decide +kernel

def groups79 : List Group :=
  [⟨.face 40,[⟨374,3801,4,false,true,136129⟩,⟨375,3802,6,false,false,60672⟩]⟩,
   ⟨.face 61,[⟨376,3806,4,true,true,136368⟩]⟩,
   ⟨.face 63,[⟨377,3813,6,true,true,60671⟩]⟩]

theorem match79 : passed cols frame75 groups79 = true := by decide +kernel

theorem cover79 : Covers (List.range' 374 4) :=
  (batch columns_checked frame75_checked match79).transport (by decide +kernel)

def frame76 : Frame :=
  ⟨![0,1,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62117,![0,1,3,4,5,2]⟩,⟨62143,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62162,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60706,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62150,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62166,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60705,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame76_checked : validFrame frame76 = true := by decide +kernel

def groups80 : List Group :=
  [⟨.face 52,[⟨378,3816,5,false,false,126⟩]⟩]

theorem match80 : passed cols frame76 groups80 = true := by decide +kernel

theorem cover80 : Covers (List.range' 378 1) :=
  (batch columns_checked frame76_checked match80).transport (by decide +kernel)

def frame77 : Frame :=
  ⟨![0,1,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60567,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62164,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60710,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60568,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨62151,![0,1,3,4,5,2]⟩,⟨62157,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62168,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60709,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame77_checked : validFrame frame77 = true := by decide +kernel

def groups82 : List Group :=
  [⟨.face 36,[⟨381,3827,6,true,true,60709⟩]⟩,
   ⟨.face 53,[⟨382,3830,3,false,false,322⟩]⟩,
   ⟨.face 54,[⟨383,3833,6,true,true,60709⟩]⟩,
   ⟨.face 62,[⟨384,3838,3,false,false,328⟩,⟨385,3839,3,true,false,712⟩,⟨386,3840,6,true,true,60709⟩]⟩]

theorem match82 : passed cols frame77 groups82 = true := by decide +kernel

theorem cover82 : Covers (List.range' 381 6) :=
  (batch columns_checked frame77_checked match82).transport (by decide +kernel)

def frame78 : Frame :=
  ⟨![0,1,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62152,![0,1,3,4,5,2]⟩,⟨62158,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62169,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60712,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62144,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62165,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60711,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame78_checked : validFrame frame78 = true := by decide +kernel

def groups83 : List Group :=
  [⟨.face 48,[⟨387,3844,3,false,false,148202⟩,⟨388,3845,6,false,false,60712⟩]⟩,
   ⟨.face 50,[⟨389,3850,2,true,true,303⟩]⟩,
   ⟨.face 52,[⟨390,3853,2,false,true,675⟩,⟨391,3854,6,false,false,60712⟩]⟩,
   ⟨.face 57,[⟨392,3857,2,true,true,345⟩]⟩,
   ⟨.face 58,[⟨393,3860,6,false,false,60712⟩]⟩,
   ⟨.face 62,[⟨394,3863,6,false,false,60712⟩]⟩]

theorem match83 : passed cols frame78 groups83 = true := by decide +kernel

theorem cover83 : Covers (List.range' 387 8) :=
  (batch columns_checked frame78_checked match83).transport (by decide +kernel)

def frame79 : Frame :=
  ⟨![0,2,3,4,5],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62170,![0,1,2,3,4,5]⟩,⟨62171,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60714,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60713,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame79_checked : validFrame frame79 = true := by decide +kernel

def groups84 : List Group :=
  [⟨.face 1,[⟨395,3864,1,false,false,8⟩]⟩,
   ⟨.face 4,[⟨396,3865,1,false,false,26⟩]⟩,
   ⟨.face 5,[⟨397,3866,1,false,false,32⟩]⟩,
   ⟨.face 32,[⟨398,3867,1,false,false,194⟩]⟩,
   ⟨.face 33,[⟨399,3868,1,false,false,200⟩]⟩,
   ⟨.face 36,[⟨400,3869,1,false,false,218⟩,⟨401,3870,1,true,false,602⟩]⟩,
   ⟨.face 37,[⟨402,3871,1,false,false,224⟩,⟨403,3872,6,true,true,60713⟩]⟩,
   ⟨.face 42,[⟨404,3875,6,true,true,60713⟩]⟩,
   ⟨.face 45,[⟨405,3878,6,true,true,60713⟩]⟩,
   ⟨.face 47,[⟨406,3881,6,true,true,60713⟩]⟩,
   ⟨.face 48,[⟨407,3884,6,true,true,60713⟩]⟩,
   ⟨.face 49,[⟨408,3887,6,true,true,60713⟩]⟩,
   ⟨.face 52,[⟨409,3890,6,true,true,60713⟩]⟩,
   ⟨.face 58,[⟨410,3895,6,true,true,60713⟩]⟩,
   ⟨.face 62,[⟨411,3900,6,true,true,60713⟩]⟩]

theorem match84 : passed cols frame79 groups84 = true := by decide +kernel

theorem cover84 : Covers (List.range' 395 17) :=
  (batch columns_checked frame79_checked match84).transport (by decide +kernel)

def frame80 : Frame :=
  ⟨![0,2,3,4,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60718,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62172,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60717,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame80_checked : validFrame frame80 = true := by decide +kernel

def groups85 : List Group :=
  [⟨.face 18,[⟨412,3903,6,false,false,60718⟩]⟩,
   ⟨.face 52,[⟨413,3906,5,true,true,126⟩]⟩]

theorem match85 : passed cols frame80 groups85 = true := by decide +kernel

theorem cover85 : Covers (List.range' 412 2) :=
  (batch columns_checked frame80_checked match85).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover60, ``cover62, ``cover63, ``cover64, ``cover66, ``cover67, ``cover68, ``cover69, ``cover70, ``cover73, ``cover74, ``cover75, ``cover76, ``cover77, ``cover78, ``cover79, ``cover80, ``cover82, ``cover83, ``cover84, ``cover85] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame81 : Frame :=
  ⟨![0,2,3,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨62070,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60726,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62180,![0,1,2,3,4,5]⟩,⟨62181,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62182,![0,1,2,3,4,5]⟩,⟨60725,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame81_checked : validFrame frame81 = true := by decide +kernel

def groups86 : List Group :=
  [⟨.face 3,[⟨414,3907,6,true,true,60725⟩]⟩,
   ⟨.face 50,[⟨415,3910,6,true,true,60725⟩]⟩,
   ⟨.face 63,[⟨416,3917,4,false,false,287⟩]⟩]

theorem match86 : passed cols frame81 groups86 = true := by decide +kernel

theorem cover86 : Covers (List.range' 414 3) :=
  (batch columns_checked frame81_checked match86).transport (by decide +kernel)

def frame82 : Frame :=
  ⟨![0,2,3,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62080,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62189,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60756,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62196,![0,1,2,3,5,4]⟩,⟨62198,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60755,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame82_checked : validFrame frame82 = true := by decide +kernel

def groups87 : List Group :=
  [⟨.face 26,[⟨417,3920,6,true,true,60755⟩]⟩,
   ⟨.face 48,[⟨418,3923,6,true,true,60755⟩]⟩,
   ⟨.face 55,[⟨419,3928,5,false,false,144⟩]⟩]

theorem match87 : passed cols frame82 groups87 = true := by decide +kernel

theorem cover87 : Covers (List.range' 417 3) :=
  (batch columns_checked frame82_checked match87).transport (by decide +kernel)

def frame83 : Frame :=
  ⟨![0,2,3,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62190,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62197,![0,1,2,3,5,4]⟩,⟨60751,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60758,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62081,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62182,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60752,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60757,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame83_checked : validFrame frame83 = true := by decide +kernel

def groups88 : List Group :=
  [⟨.face 32,[⟨420,3931,4,true,true,197⟩]⟩,
   ⟨.face 42,[⟨421,3933,3,false,false,160014⟩]⟩,
   ⟨.face 48,[⟨422,3936,4,false,true,581⟩,⟨423,3937,6,false,false,60758⟩]⟩,
   ⟨.face 51,[⟨424,3940,6,false,false,60758⟩]⟩,
   ⟨.face 54,[⟨425,3943,6,false,false,60758⟩]⟩]

theorem match88 : passed cols frame83 groups88 = true := by decide +kernel

theorem cover88 : Covers (List.range' 420 6) :=
  (batch columns_checked frame83_checked match88).transport (by decide +kernel)

def frame84 : Frame :=
  ⟨![0,2,3,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62186,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60766,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60772,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62179,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62194,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62201,![0,1,2,4,5,3]⟩,⟨60765,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame84_checked : validFrame frame84 = true := by decide +kernel

def groups89 : List Group :=
  [⟨.face 16,[⟨426,3946,6,true,true,60771⟩]⟩,
   ⟨.face 49,[⟨427,3949,6,true,true,60771⟩]⟩,
   ⟨.face 52,[⟨428,3952,1,false,false,314⟩]⟩,
   ⟨.face 54,[⟨429,3955,1,true,false,698⟩]⟩]

theorem match89 : passed cols frame84 groups89 = true := by decide +kernel

theorem cover89 : Covers (List.range' 426 4) :=
  (batch columns_checked frame84_checked match89).transport (by decide +kernel)

def frame85 : Frame :=
  ⟨![0,2,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60774,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62202,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨0,id⟩,⟨62203,![0,1,2,3,4,5]⟩,⟨60773,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame85_checked : validFrame frame85 = true := by decide +kernel

def groups90 : List Group :=
  [⟨.face 42,[⟨430,3958,6,false,false,60774⟩]⟩]

theorem match90 : passed cols frame85 groups90 = true := by decide +kernel

theorem cover90 : Covers (List.range' 430 1) :=
  (batch columns_checked frame85_checked match90).transport (by decide +kernel)

def frame86 : Frame :=
  ⟨![0,2,4,5,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62204,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62206,![0,1,2,3,4,5]⟩,⟨62207,![0,1,2,3,4,5]⟩,⟨60778,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62170,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60777,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame86_checked : validFrame frame86 = true := by decide +kernel

def groups91 : List Group :=
  [⟨.face 9,[⟨431,3959,6,true,true,60777⟩]⟩,
   ⟨.face 24,[⟨432,3962,6,true,true,60777⟩]⟩,
   ⟨.face 25,[⟨433,3965,6,true,true,60777⟩]⟩]

theorem match91 : passed cols frame86 groups91 = true := by decide +kernel

theorem cover91 : Covers (List.range' 431 3) :=
  (batch columns_checked frame86_checked match91).transport (by decide +kernel)

def frame87 : Frame :=
  ⟨![0,2,4,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62217,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60796,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62175,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62210,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60795,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame87_checked : validFrame frame87 = true := by decide +kernel

def groups92 : List Group :=
  [⟨.face 8,[⟨434,3966,6,false,false,60796⟩]⟩,
   ⟨.face 26,[⟨435,3969,6,false,false,60796⟩]⟩]

theorem match92 : passed cols frame87 groups92 = true := by decide +kernel

theorem cover92 : Covers (List.range' 434 2) :=
  (batch columns_checked frame87_checked match92).transport (by decide +kernel)

def frame88 : Frame :=
  ⟨![0,2,4,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62176,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60798,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62218,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62221,![0,1,2,3,4,5]⟩,⟨60797,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame88_checked : validFrame frame88 = true := by decide +kernel

def groups93 : List Group :=
  [⟨.face 0,[⟨436,3972,6,false,false,60798⟩]⟩]

theorem match93 : passed cols frame88 groups93 = true := by decide +kernel

theorem cover93 : Covers (List.range' 436 1) :=
  (batch columns_checked frame88_checked match93).transport (by decide +kernel)

def frame89 : Frame :=
  ⟨![0,2,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62211,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62219,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62221,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60800,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62203,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60799,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame89_checked : validFrame frame89 = true := by decide +kernel

def groups94 : List Group :=
  [⟨.face 32,[⟨437,3973,3,false,false,196⟩,⟨438,3974,6,true,true,60799⟩]⟩]

theorem match94 : passed cols frame89 groups94 = true := by decide +kernel

theorem cover94 : Covers (List.range' 437 2) :=
  (batch columns_checked frame89_checked match94).transport (by decide +kernel)

def frame90 : Frame :=
  ⟨![0,2,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62097,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62181,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60818,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62226,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨62228,![0,1,2,3,4,5]⟩,⟨60817,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame90_checked : validFrame frame90 = true := by decide +kernel

def groups95 : List Group :=
  [⟨.face 11,[⟨439,3975,6,true,true,60817⟩]⟩,
   ⟨.face 42,[⟨440,3979,6,true,true,60817⟩]⟩,
   ⟨.face 58,[⟨441,3982,6,true,true,60817⟩]⟩,
   ⟨.face 63,[⟨442,3987,4,false,false,287⟩]⟩]

theorem match95 : passed cols frame90 groups95 = true := by decide +kernel

theorem cover95 : Covers (List.range' 439 4) :=
  (batch columns_checked frame90_checked match95).transport (by decide +kernel)

def frame91 : Frame :=
  ⟨![0,2,5,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60820,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62227,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨62229,![0,1,2,3,4,5]⟩,⟨60819,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame91_checked : validFrame frame91 = true := by decide +kernel

def groups96 : List Group :=
  [⟨.face 0,[⟨443,3988,3,true,true,4⟩,⟨444,3989,6,false,false,60820⟩]⟩,
   ⟨.face 2,[⟨445,3990,3,true,true,16⟩]⟩,
   ⟨.face 52,[⟨446,3995,6,false,false,60820⟩]⟩]

theorem match96 : passed cols frame91 groups96 = true := by decide +kernel

theorem cover96 : Covers (List.range' 443 4) :=
  (batch columns_checked frame91_checked match96).transport (by decide +kernel)

def frame92 : Frame :=
  ⟨![0,2,5,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60729,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60824,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60836,![0,1,2,3,4,5]⟩,⟨60838,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60730,![0,1,3,4,5,2]⟩,⟨62206,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60823,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60835,![0,1,2,3,4,5]⟩,⟨60837,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame92_checked : validFrame frame92 = true := by decide +kernel

def groups97 : List Group :=
  [⟨.face 25,[⟨447,3996,6,true,true,60837⟩]⟩]

theorem match97 : passed cols frame92 groups97 = true := by decide +kernel

theorem cover97 : Covers (List.range' 447 1) :=
  (batch columns_checked frame92_checked match97).transport (by decide +kernel)

def frame93 : Frame :=
  ⟨![0,2,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62220,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62235,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨60884,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62114,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62198,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62232,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60883,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame93_checked : validFrame frame93 = true := by decide +kernel

def groups98 : List Group :=
  [⟨.face 30,[⟨448,3999,6,false,false,60884⟩]⟩,
   ⟨.face 56,[⟨449,4002,6,false,false,60884⟩]⟩]

theorem match98 : passed cols frame93 groups98 = true := by decide +kernel

theorem cover98 : Covers (List.range' 448 2) :=
  (batch columns_checked frame93_checked match98).transport (by decide +kernel)

def frame94 : Frame :=
  ⟨![0,2,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62221,![0,1,3,4,5,2]⟩,⟨62229,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60878,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60888,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62116,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62234,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨60877,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60887,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame94_checked : validFrame frame94 = true := by decide +kernel

def groups100 : List Group :=
  [⟨.face 32,[⟨452,4015,3,true,true,196⟩]⟩,
   ⟨.face 34,[⟨453,4018,3,true,true,208⟩]⟩,
   ⟨.face 35,[⟨454,4023,6,false,false,60888⟩]⟩,
   ⟨.face 51,[⟨455,4026,3,true,true,310⟩]⟩,
   ⟨.face 56,[⟨456,4031,3,true,true,292⟩,⟨457,4032,6,false,false,60888⟩]⟩]

theorem match100 : passed cols frame94 groups100 = true := by decide +kernel

theorem cover100 : Covers (List.range' 452 6) :=
  (batch columns_checked frame94_checked match100).transport (by decide +kernel)

def frame95 : Frame :=
  ⟨![0,3,4,5,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,3,4,5]⟩,⟨60900,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60899,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame95_checked : validFrame frame95 = true := by decide +kernel

def groups101 : List Group :=
  [⟨.face 19,[⟨458,4033,6,true,true,60899⟩]⟩]

theorem match101 : passed cols frame95 groups101 = true := by decide +kernel

theorem cover101 : Covers (List.range' 458 1) :=
  (batch columns_checked frame95_checked match101).transport (by decide +kernel)

def frame96 : Frame :=
  ⟨![0,3,4,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62241,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨60920,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62247,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨60919,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame96_checked : validFrame frame96 = true := by decide +kernel

def groups102 : List Group :=
  [⟨.face 0,[⟨459,4034,5,false,false,6⟩,⟨460,4035,6,true,true,60919⟩]⟩,
   ⟨.face 1,[⟨461,4038,6,true,true,60919⟩]⟩,
   ⟨.face 2,[⟨462,4039,6,true,true,60919⟩]⟩,
   ⟨.face 3,[⟨463,4042,6,true,true,60919⟩]⟩,
   ⟨.face 4,[⟨464,4043,6,true,true,60919⟩]⟩,
   ⟨.face 12,[⟨465,4046,6,true,true,60919⟩]⟩,
   ⟨.face 16,[⟨466,4049,6,true,true,60919⟩]⟩,
   ⟨.face 18,[⟨467,4052,6,true,true,60919⟩]⟩,
   ⟨.face 20,[⟨468,4055,6,true,true,60919⟩]⟩,
   ⟨.face 40,[⟨469,4058,5,false,false,54⟩]⟩,
   ⟨.face 52,[⟨470,4061,5,false,false,126⟩]⟩]

theorem match102 : passed cols frame96 groups102 = true := by decide +kernel

theorem cover102 : Covers (List.range' 459 12) :=
  (batch columns_checked frame96_checked match102).transport (by decide +kernel)

def frame97 : Frame :=
  ⟨![0,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62249,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60926,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62242,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62250,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60925,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame97_checked : validFrame frame97 = true := by decide +kernel

def groups103 : List Group :=
  [⟨.face 16,[⟨471,4066,6,false,false,60926⟩]⟩,
   ⟨.face 18,[⟨472,4071,6,false,false,60926⟩]⟩,
   ⟨.face 32,[⟨473,4072,2,false,true,579⟩,⟨474,4073,2,true,true,195⟩,⟨475,4074,6,false,false,60926⟩]⟩,
   ⟨.face 35,[⟨476,4077,6,false,false,60926⟩]⟩]

theorem match103 : passed cols frame97 groups103 = true := by decide +kernel

theorem cover103 : Covers (List.range' 471 6) :=
  (batch columns_checked frame97_checked match103).transport (by decide +kernel)

def frame98 : Frame :=
  ⟨![0,3,4,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62252,![0,1,2,3,5,4]⟩,⟨62253,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60932,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60931,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame98_checked : validFrame frame98 = true := by decide +kernel

def groups104 : List Group :=
  [⟨.face 0,[⟨477,4078,6,true,true,60931⟩]⟩,
   ⟨.face 1,[⟨478,4079,1,false,false,8⟩]⟩,
   ⟨.face 37,[⟨479,4080,6,true,true,60931⟩]⟩]

theorem match104 : passed cols frame98 groups104 = true := by decide +kernel

theorem cover104 : Covers (List.range' 477 3) :=
  (batch columns_checked frame98_checked match104).transport (by decide +kernel)

def frame99 : Frame :=
  ⟨![0,3,5,7,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62255,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62256,![0,1,2,3,4,5]⟩,⟨60940,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62125,![0,2,3,4,5,1]⟩,⟨62180,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60939,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame99_checked : validFrame frame99 = true := by decide +kernel

def groups105 : List Group :=
  [⟨.face 7,[⟨480,4081,6,false,false,60940⟩]⟩,
   ⟨.face 38,[⟨481,4084,6,false,false,60940⟩]⟩,
   ⟨.face 54,[⟨482,4087,6,false,false,60940⟩]⟩,
   ⟨.face 63,[⟨483,4092,4,true,true,287⟩]⟩]

theorem match105 : passed cols frame99 groups105 = true := by decide +kernel

theorem cover105 : Covers (List.range' 480 4) :=
  (batch columns_checked frame99_checked match105).transport (by decide +kernel)

def frame100 : Frame :=
  ⟨![0,3,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62126,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60946,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62182,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62236,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,2,3,5,4]⟩,⟨62257,![0,1,2,3,5,4]⟩,⟨62258,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨60945,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame100_checked : validFrame frame100 = true := by decide +kernel

def groups106 : List Group :=
  [⟨.face 34,[⟨484,4097,6,true,true,60945⟩]⟩,
   ⟨.face 63,[⟨485,4105,4,false,false,209222⟩,⟨486,4106,6,false,false,60946⟩]⟩]

theorem match106 : passed cols frame100 groups106 = true := by decide +kernel

theorem cover106 : Covers (List.range' 484 3) :=
  (batch columns_checked frame100_checked match106).transport (by decide +kernel)

def frame101 : Frame :=
  ⟨![0,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62238,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨60947,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62260,![0,1,2,3,4,5]⟩,⟨60952,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62184,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60948,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60951,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame101_checked : validFrame frame101 = true := by decide +kernel

def groups107 : List Group :=
  [⟨.face 21,[⟨487,4107,6,false,false,60952⟩]⟩,
   ⟨.face 52,[⟨488,4110,1,true,true,314⟩]⟩,
   ⟨.face 54,[⟨489,4113,6,false,false,60952⟩]⟩]

theorem match107 : passed cols frame101 groups107 = true := by decide +kernel

theorem cover107 : Covers (List.range' 487 3) :=
  (batch columns_checked frame101_checked match107).transport (by decide +kernel)

def frame102 : Frame :=
  ⟨![0,3,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62139,![0,2,3,4,5,1]⟩,⟨62196,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62262,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60992,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62248,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62268,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨60991,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame102_checked : validFrame frame102 = true := by decide +kernel

def groups108 : List Group :=
  [⟨.face 52,[⟨490,4116,6,true,true,60991⟩]⟩]

theorem match108 : passed cols frame102 groups108 = true := by decide +kernel

theorem cover108 : Covers (List.range' 490 1) :=
  (batch columns_checked frame102_checked match108).transport (by decide +kernel)

def frame103 : Frame :=
  ⟨![0,3,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62263,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨60987,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨60994,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62140,![0,2,3,4,5,1]⟩,⟨62197,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62256,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨60988,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨60993,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame103_checked : validFrame frame103 = true := by decide +kernel

def groups109 : List Group :=
  [⟨.face 2,[⟨491,4121,4,true,true,17⟩]⟩,
   ⟨.face 46,[⟨492,4124,4,true,true,281⟩]⟩,
   ⟨.face 50,[⟨493,4127,6,false,false,60994⟩]⟩,
   ⟨.face 52,[⟨494,4130,6,false,false,60994⟩]⟩,
   ⟨.face 55,[⟨495,4133,6,false,false,60994⟩]⟩,
   ⟨.face 63,[⟨496,4137,3,true,true,221384⟩]⟩]

theorem match109 : passed cols frame103 groups109 = true := by decide +kernel

theorem cover109 : Covers (List.range' 491 6) :=
  (batch columns_checked frame103_checked match109).transport (by decide +kernel)

def frame104 : Frame :=
  ⟨![0,3,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62142,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62265,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61000,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62250,![0,1,3,4,5,2]⟩,⟨62258,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62269,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨60999,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame104_checked : validFrame frame104 = true := by decide +kernel

def groups110 : List Group :=
  [⟨.face 18,[⟨497,4140,6,true,true,60999⟩]⟩,
   ⟨.face 39,[⟨498,4145,6,true,true,60999⟩]⟩,
   ⟨.face 46,[⟨499,4150,2,false,false,255⟩]⟩,
   ⟨.face 48,[⟨500,4155,2,false,false,291⟩,⟨501,4156,6,true,true,60999⟩]⟩,
   ⟨.face 51,[⟨502,4160,0,false,true,223225⟩,⟨503,4161,2,false,false,309⟩]⟩,
   ⟨.face 52,[⟨504,4166,2,false,false,291⟩,⟨505,4167,6,true,true,60999⟩]⟩,
   ⟨.face 58,[⟨506,4170,6,true,true,60999⟩]⟩,
   ⟨.face 62,[⟨507,4175,2,false,false,351⟩,⟨508,4176,6,true,true,60999⟩]⟩]

theorem match110 : passed cols frame104 groups110 = true := by decide +kernel

theorem cover110 : Covers (List.range' 497 12) :=
  (batch columns_checked frame104_checked match110).transport (by decide +kernel)

def frame105 : Frame :=
  ⟨![0,3,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62253,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62267,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨61002,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61008,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62201,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62260,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61001,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61007,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame105_checked : validFrame frame105 = true := by decide +kernel

def groups111 : List Group :=
  [⟨.face 20,[⟨509,4179,6,false,false,61008⟩]⟩]

theorem match111 : passed cols frame105 groups111 = true := by decide +kernel

theorem cover111 : Covers (List.range' 509 1) :=
  (batch columns_checked frame105_checked match111).transport (by decide +kernel)

def frame106 : Frame :=
  ⟨![0,4,5,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62236,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61016,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62203,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62270,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame106_checked : validFrame frame106 = true := by decide +kernel

def groups112 : List Group :=
  [⟨.face 33,[⟨510,4184,6,false,false,61016⟩]⟩,
   ⟨.face 35,[⟨511,4189,6,false,false,61016⟩]⟩]

theorem match112 : passed cols frame106 groups112 = true := by decide +kernel

theorem cover112 : Covers (List.range' 510 2) :=
  (batch columns_checked frame106_checked match112).transport (by decide +kernel)

def frame107 : Frame :=
  ⟨![0,4,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62277,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62284,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61052,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62219,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62270,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61051,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame107_checked : validFrame frame107 = true := by decide +kernel

def groups113 : List Group :=
  [⟨.face 32,[⟨512,4194,3,false,false,196⟩,⟨513,4195,6,true,true,61051⟩]⟩,
   ⟨.face 36,[⟨514,4196,3,false,false,220⟩,⟨515,4197,6,true,true,61051⟩]⟩,
   ⟨.face 60,[⟨516,4200,6,true,true,61051⟩]⟩,
   ⟨.face 62,[⟨517,4203,6,true,true,61051⟩]⟩]

theorem match113 : passed cols frame107 groups113 = true := by decide +kernel

theorem cover113 : Covers (List.range' 512 6) :=
  (batch columns_checked frame107_checked match113).transport (by decide +kernel)

def frame108 : Frame :=
  ⟨![0,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62271,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61056,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62249,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62278,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62285,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61055,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame108_checked : validFrame frame108 = true := by decide +kernel

def groups114 : List Group :=
  [⟨.face 36,[⟨518,4206,6,false,false,61056⟩]⟩,
   ⟨.face 40,[⟨519,4207,2,true,true,243⟩,⟨520,4208,6,false,false,61056⟩]⟩,
   ⟨.face 60,[⟨521,4211,6,false,false,61056⟩]⟩,
   ⟨.face 62,[⟨522,4214,6,false,false,61056⟩]⟩]

theorem match114 : passed cols frame108 groups114 = true := by decide +kernel

theorem cover114 : Covers (List.range' 518 5) :=
  (batch columns_checked frame108_checked match114).transport (by decide +kernel)

def frame109 : Frame :=
  ⟨![0,5,7,8,9],
   fun i b => (if b then ![⟨0,id⟩,⟨62153,![0,2,3,4,5,1]⟩,⟨62226,![0,2,3,4,5,1]⟩,⟨62255,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61068,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62287,![0,1,2,3,4,5]⟩,⟨61067,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame109_checked : validFrame frame109 = true := by decide +kernel

def groups115 : List Group :=
  [⟨.face 15,[⟨523,4215,6,true,true,61067⟩]⟩,
   ⟨.face 63,[⟨524,4218,4,false,false,287⟩]⟩]

theorem match115 : passed cols frame109 groups115 = true := by decide +kernel

theorem cover115 : Covers (List.range' 523 2) :=
  (batch columns_checked frame109_checked match115).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover86, ``cover87, ``cover88, ``cover89, ``cover90, ``cover91, ``cover92, ``cover93, ``cover94, ``cover95, ``cover96, ``cover97, ``cover98, ``cover100, ``cover101, ``cover102, ``cover103, ``cover104, ``cover105, ``cover106, ``cover107, ``cover108, ``cover109, ``cover110, ``cover111, ``cover112, ``cover113, ``cover114, ``cover115] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumPacked890_01
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumColumns890

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame110 : Frame :=
  ⟨![0,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62227,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61070,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62288,![0,1,2,3,4,5]⟩,⟨61069,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame110_checked : validFrame frame110 = true := by decide +kernel

def groups116 : List Group :=
  [⟨.face 4,[⟨525,4219,6,false,false,61070⟩]⟩,
   ⟨.face 5,[⟨526,4220,6,false,false,61070⟩]⟩,
   ⟨.face 6,[⟨527,4221,6,false,false,61070⟩]⟩,
   ⟨.face 7,[⟨528,4222,6,false,false,61070⟩]⟩,
   ⟨.face 20,[⟨529,4223,6,false,false,61070⟩]⟩,
   ⟨.face 21,[⟨530,4224,6,false,false,61070⟩]⟩,
   ⟨.face 23,[⟨531,4225,6,false,false,61070⟩]⟩,
   ⟨.face 55,[⟨532,4228,3,true,true,334⟩]⟩]

theorem match116 : passed cols frame110 groups116 = true := by decide +kernel

theorem cover116 : Covers (List.range' 525 8) :=
  (batch columns_checked frame110_checked match116).transport (by decide +kernel)

def frame111 : Frame :=
  ⟨![0,5,7,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60814,![0,2,3,4,5,1]⟩,⟨62256,![0,2,3,4,5,1]⟩,⟨62270,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,3,5,4]⟩,⟨62288,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61072,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62154,![0,2,3,4,5,1]⟩,⟨60813,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61071,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame111_checked : validFrame frame111 = true := by decide +kernel

def groups117 : List Group :=
  [⟨.face 38,[⟨533,4233,6,false,false,61072⟩]⟩,
   ⟨.face 63,[⟨534,4237,4,true,true,243400⟩]⟩]

theorem match117 : passed cols frame111 groups117 = true := by decide +kernel

theorem cover117 : Covers (List.range' 533 2) :=
  (batch columns_checked frame111_checked match117).transport (by decide +kernel)

def frame112 : Frame :=
  ⟨![0,5,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62155,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62257,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61076,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62228,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62271,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62287,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62289,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61075,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame112_checked : validFrame frame112 = true := by decide +kernel

def groups119 : List Group :=
  [⟨.face 42,[⟨568,4294,2,true,false,244051⟩,⟨569,4295,6,true,true,61075⟩]⟩,
   ⟨.face 58,[⟨570,4300,6,true,true,61075⟩]⟩,
   ⟨.face 63,[⟨571,4306,4,false,false,244294⟩,⟨572,4307,6,false,false,61076⟩]⟩]

theorem match119 : passed cols frame112 groups119 = true := by decide +kernel

theorem cover119 : Covers (List.range' 568 5) :=
  (batch columns_checked frame112_checked match119).transport (by decide +kernel)

def frame113 : Frame :=
  ⟨![0,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨60824,![0,2,3,4,5,1]⟩,⟨60948,![0,2,3,4,5,1]⟩,⟨62272,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61080,![0,1,2,3,4,5]⟩,⟨61082,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60823,![0,2,3,4,5,1]⟩,⟨60947,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61079,![0,1,2,3,4,5]⟩,⟨61081,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame113_checked : validFrame frame113 = true := by decide +kernel

def groups120 : List Group :=
  [⟨.face 29,[⟨573,4308,6,false,false,61082⟩]⟩]

theorem match120 : passed cols frame113 groups120 = true := by decide +kernel

theorem cover120 : Covers (List.range' 573 1) :=
  (batch columns_checked frame113_checked match120).transport (by decide +kernel)

def frame114 : Frame :=
  ⟨![0,7,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62166,![0,2,3,4,5,1]⟩,⟨62235,![0,2,3,4,5,1]⟩,⟨62268,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62290,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61112,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62283,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61111,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame114_checked : validFrame frame114 = true := by decide +kernel

def groups121 : List Group :=
  [⟨.face 14,[⟨574,4311,5,false,false,90⟩]⟩,
   ⟨.face 54,[⟨575,4314,5,false,false,138⟩]⟩,
   ⟨.face 58,[⟨576,4317,6,true,true,61111⟩]⟩,
   ⟨.face 60,[⟨577,4320,5,false,false,174⟩]⟩]

theorem match121 : passed cols frame114 groups121 = true := by decide +kernel

theorem cover121 : Covers (List.range' 574 4) :=
  (batch columns_checked frame114_checked match121).transport (by decide +kernel)

def frame115 : Frame :=
  ⟨![0,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60874,![0,2,3,4,5,1]⟩,⟨60988,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62291,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61114,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62167,![0,2,3,4,5,1]⟩,⟨60873,![0,2,3,4,5,1]⟩,⟨60987,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62287,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61113,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame115_checked : validFrame frame115 = true := by decide +kernel

def groups122 : List Group :=
  [⟨.face 63,[⟨578,4323,4,true,true,287⟩]⟩]

theorem match122 : passed cols frame115 groups122 = true := by decide +kernel

theorem cover122 : Covers (List.range' 578 1) :=
  (batch columns_checked frame115_checked match122).transport (by decide +kernel)

def frame116 : Frame :=
  ⟨![0,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62168,![0,2,3,4,5,1]⟩,⟨60878,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62292,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61116,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨60877,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62284,![0,2,3,4,5,1]⟩,⟨62288,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61115,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame116_checked : validFrame frame116 = true := by decide +kernel

def groups123 : List Group :=
  [⟨.face 52,[⟨579,4326,6,true,true,61115⟩]⟩]

theorem match123 : passed cols frame116 groups123 = true := by decide +kernel

theorem cover123 : Covers (List.range' 579 1) :=
  (batch columns_checked frame116_checked match123).transport (by decide +kernel)

def frame117 : Frame :=
  ⟨![0,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62285,![0,2,3,4,5,1]⟩,⟨62289,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61118,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62169,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62269,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62293,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61117,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame117_checked : validFrame frame117 = true := by decide +kernel

def groups124 : List Group :=
  [⟨.face 26,[⟨580,4329,6,false,false,61118⟩]⟩,
   ⟨.face 46,[⟨581,4332,2,true,true,255⟩]⟩,
   ⟨.face 50,[⟨582,4335,2,true,true,303⟩]⟩,
   ⟨.face 54,[⟨583,4338,6,false,false,61118⟩]⟩,
   ⟨.face 56,[⟨584,4343,2,true,true,339⟩,⟨585,4344,6,false,false,61118⟩]⟩,
   ⟨.face 60,[⟨586,4347,2,true,true,339⟩]⟩]

theorem match124 : passed cols frame117 groups124 = true := by decide +kernel

theorem cover124 : Covers (List.range' 580 7) :=
  (batch columns_checked frame117_checked match124).transport (by decide +kernel)

def frame118 : Frame :=
  ⟨![0,8,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨60890,![0,2,3,4,5,1]⟩,⟨61002,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61080,![0,2,3,4,5,1]⟩,⟨61102,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61120,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨60889,![0,2,3,4,5,1]⟩,⟨61001,![0,2,3,4,5,1]⟩,⟨62286,![0,2,3,4,5,1]⟩,⟨61079,![0,2,3,4,5,1]⟩,⟨61101,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61119,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame118_checked : validFrame frame118 = true := by decide +kernel

def groups125 : List Group :=
  [⟨.face 56,[⟨587,4350,1,false,false,338⟩]⟩]

theorem match125 : passed cols frame118 groups125 = true := by decide +kernel

theorem cover125 : Covers (List.range' 587 1) :=
  (batch columns_checked frame118_checked match125).transport (by decide +kernel)

def frame119 : Frame :=
  ⟨![1,2,3,4,5],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,3,4,5]⟩,⟨61122,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61121,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame119_checked : validFrame frame119 = true := by decide +kernel

def groups126 : List Group :=
  [⟨.face 2,[⟨588,4351,6,false,false,61122⟩]⟩,
   ⟨.face 4,[⟨589,4352,0,true,true,25⟩,⟨590,4353,6,false,false,61122⟩]⟩,
   ⟨.face 6,[⟨591,4354,0,true,true,37⟩,⟨592,4355,6,false,false,61122⟩]⟩,
   ⟨.face 8,[⟨593,4356,0,true,true,49⟩,⟨594,4357,6,false,false,61122⟩]⟩,
   ⟨.face 10,[⟨595,4358,6,false,false,61122⟩]⟩,
   ⟨.face 12,[⟨596,4359,6,false,false,61122⟩]⟩,
   ⟨.face 14,[⟨597,4360,0,true,true,85⟩,⟨598,4361,6,false,false,61122⟩]⟩,
   ⟨.face 34,[⟨599,4364,0,true,true,205⟩]⟩,
   ⟨.face 38,[⟨600,4367,0,true,true,229⟩]⟩,
   ⟨.face 39,[⟨601,4370,0,true,true,229⟩]⟩,
   ⟨.face 41,[⟨602,4373,0,true,true,241⟩]⟩,
   ⟨.face 43,[⟨603,4376,0,true,true,253⟩]⟩,
   ⟨.face 55,[⟨604,4381,0,true,true,325⟩]⟩]

theorem match126 : passed cols frame119 groups126 = true := by decide +kernel

theorem cover126 : Covers (List.range' 588 17) :=
  (batch columns_checked frame119_checked match126).transport (by decide +kernel)

def frame120 : Frame :=
  ⟨![1,2,3,4,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62297,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61124,![0,1,2,3,4,5]⟩]
        else ![⟨62067,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61123,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame120_checked : validFrame frame120 = true := by decide +kernel

def groups127 : List Group :=
  [⟨.face 3,[⟨605,4382,6,true,true,61123⟩]⟩,
   ⟨.face 5,[⟨606,4383,6,true,true,61123⟩]⟩,
   ⟨.face 7,[⟨607,4384,5,false,false,48⟩,⟨608,4385,6,true,true,61123⟩]⟩,
   ⟨.face 38,[⟨609,4388,5,false,false,42⟩]⟩,
   ⟨.face 41,[⟨610,4391,5,false,false,60⟩]⟩,
   ⟨.face 43,[⟨611,4394,5,false,false,72⟩]⟩,
   ⟨.face 53,[⟨612,4397,5,false,false,132⟩]⟩]

theorem match127 : passed cols frame120 groups127 = true := by decide +kernel

theorem cover127 : Covers (List.range' 605 8) :=
  (batch columns_checked frame120_checked match127).transport (by decide +kernel)

def frame121 : Frame :=
  ⟨![1,2,3,4,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61127,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61132,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,2,3,5,4]⟩,⟨61128,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61131,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame121_checked : validFrame frame121 = true := by decide +kernel

def groups128 : List Group :=
  [⟨.face 34,[⟨613,4398,0,true,true,205⟩]⟩,
   ⟨.face 36,[⟨614,4399,0,true,true,217⟩]⟩,
   ⟨.face 38,[⟨615,4400,0,true,true,229⟩]⟩,
   ⟨.face 41,[⟨616,4403,6,false,false,61132⟩]⟩,
   ⟨.face 43,[⟨617,4406,6,false,false,61132⟩]⟩,
   ⟨.face 45,[⟨618,4409,6,false,false,61132⟩]⟩,
   ⟨.face 46,[⟨619,4412,6,false,false,61132⟩]⟩,
   ⟨.face 47,[⟨620,4415,6,false,false,61132⟩]⟩,
   ⟨.face 49,[⟨621,4418,6,false,false,61132⟩]⟩,
   ⟨.face 56,[⟨622,4422,4,false,false,259726⟩]⟩]

theorem match128 : passed cols frame121 groups128 = true := by decide +kernel

theorem cover128 : Covers (List.range' 613 10) :=
  (batch columns_checked frame121_checked match128).transport (by decide +kernel)

def frame122 : Frame :=
  ⟨![1,2,3,5,6],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62300,![0,1,2,3,4,5]⟩,⟨62301,![0,1,2,3,4,5]⟩,⟨62302,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62303,![0,1,2,3,4,5]⟩,⟨61134,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61133,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame122_checked : validFrame frame122 = true := by decide +kernel

def groups129 : List Group :=
  [⟨.face 33,[⟨623,4425,4,false,true,587⟩,⟨624,4426,6,false,false,61134⟩]⟩]

theorem match129 : passed cols frame122 groups129 = true := by decide +kernel

theorem cover129 : Covers (List.range' 623 2) :=
  (batch columns_checked frame122_checked match129).transport (by decide +kernel)

def frame123 : Frame :=
  ⟨![1,2,3,5,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61142,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62294,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨1,id⟩,⟨62304,![0,1,2,3,5,4]⟩,⟨62306,![0,1,2,3,5,4]⟩,⟨62308,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62310,![0,1,2,3,4,5]⟩,⟨61141,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame123_checked : validFrame frame123 = true := by decide +kernel

def groups130 : List Group :=
  [⟨.face 63,[⟨625,4435,0,false,false,373⟩]⟩]

theorem match130 : passed cols frame123 groups130 = true := by decide +kernel

theorem cover130 : Covers (List.range' 625 1) :=
  (batch columns_checked frame123_checked match130).transport (by decide +kernel)

def frame124 : Frame :=
  ⟨![1,2,3,5,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62295,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,3,5,4]⟩,⟨62307,![0,1,2,3,5,4]⟩,⟨62309,![0,1,2,3,5,4]⟩,⟨62310,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61144,![0,1,2,3,4,5]⟩]
        else ![⟨62073,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61143,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame124_checked : validFrame frame124 = true := by decide +kernel

def groups131 : List Group :=
  [⟨.face 33,[⟨626,4439,0,false,false,262930⟩]⟩,
   ⟨.face 61,[⟨627,4448,6,true,true,61143⟩]⟩]

theorem match131 : passed cols frame124 groups131 = true := by decide +kernel

theorem cover131 : Covers (List.range' 626 2) :=
  (batch columns_checked frame124_checked match131).transport (by decide +kernel)

def frame125 : Frame :=
  ⟨![1,2,3,6,10],
   fun i b => (if b then ![⟨62077,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62297,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨62312,![0,1,2,3,5,4]⟩,⟨62315,![0,1,2,3,5,4]⟩,⟨62317,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61154,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61153,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame125_checked : validFrame frame125 = true := by decide +kernel

def groups132 : List Group :=
  [⟨.face 63,[⟨628,4455,5,true,true,192⟩]⟩]

theorem match132 : passed cols frame125 groups132 = true := by decide +kernel

theorem cover132 : Covers (List.range' 628 1) :=
  (batch columns_checked frame125_checked match132).transport (by decide +kernel)

def frame126 : Frame :=
  ⟨![1,2,3,6,11],
   fun i b => (if b then ![⟨62078,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62303,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61149,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61156,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,3,5,4]⟩,⟨62316,![0,1,2,3,5,4]⟩,⟨61150,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61155,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame126_checked : validFrame frame126 = true := by decide +kernel

def groups133 : List Group :=
  [⟨.face 32,[⟨629,4458,6,true,true,61155⟩]⟩,
   ⟨.face 35,[⟨630,4463,4,false,false,215⟩,⟨631,4464,4,true,false,599⟩]⟩,
   ⟨.face 41,[⟨632,4466,3,true,true,266628⟩]⟩,
   ⟨.face 48,[⟨633,4469,6,false,false,61156⟩]⟩,
   ⟨.face 51,[⟨634,4472,6,false,false,61156⟩]⟩,
   ⟨.face 53,[⟨635,4475,4,false,false,227⟩,⟨636,4476,6,false,false,61156⟩]⟩,
   ⟨.face 63,[⟨637,4482,3,false,false,266822⟩]⟩]

theorem match133 : passed cols frame126 groups133 = true := by decide +kernel

theorem cover133 : Covers (List.range' 629 9) :=
  (batch columns_checked frame126_checked match133).transport (by decide +kernel)

def frame127 : Frame :=
  ⟨![1,2,3,7,11],
   fun i b => (if b then ![⟨62081,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62313,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61159,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61164,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62305,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,2,3,5,4]⟩,⟨61160,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61163,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame127_checked : validFrame frame127 = true := by decide +kernel

def groups134 : List Group :=
  [⟨.face 38,[⟨638,4485,6,false,false,61164⟩]⟩,
   ⟨.face 50,[⟨639,4489,4,true,true,268480⟩]⟩]

theorem match134 : passed cols frame127 groups134 = true := by decide +kernel

theorem cover134 : Covers (List.range' 638 2) :=
  (batch columns_checked frame127_checked match134).transport (by decide +kernel)

def frame128 : Frame :=
  ⟨![1,2,4,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62296,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61194,![0,1,2,3,4,5]⟩]
        else ![⟨62089,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62329,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61193,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame128_checked : validFrame frame128 = true := by decide +kernel

def groups137 : List Group :=
  [⟨.face 11,[⟨645,4508,6,true,true,61193⟩]⟩,
   ⟨.face 57,[⟨646,4511,5,false,false,156⟩]⟩,
   ⟨.face 59,[⟨647,4514,5,false,false,168⟩]⟩]

theorem match137 : passed cols frame128 groups137 = true := by decide +kernel

theorem cover137 : Covers (List.range' 645 3) :=
  (batch columns_checked frame128_checked match137).transport (by decide +kernel)

def frame129 : Frame :=
  ⟨![1,2,4,6,11],
   fun i b => (if b then ![⟨62090,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62323,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61198,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62331,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62333,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61197,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame129_checked : validFrame frame129 = true := by decide +kernel

def groups138 : List Group :=
  [⟨.face 34,[⟨648,4519,3,true,true,208⟩,⟨649,4520,6,false,false,61198⟩]⟩,
   ⟨.face 35,[⟨650,4521,3,true,true,214⟩,⟨651,4522,6,false,false,61198⟩]⟩,
   ⟨.face 37,[⟨652,4525,6,false,false,61198⟩]⟩,
   ⟨.face 42,[⟨653,4528,6,false,false,61198⟩]⟩,
   ⟨.face 45,[⟨654,4533,3,true,true,226⟩,⟨655,4534,6,false,false,61198⟩]⟩,
   ⟨.face 47,[⟨656,4537,6,false,false,61198⟩]⟩,
   ⟨.face 51,[⟨657,4540,6,false,false,61198⟩]⟩]

theorem match138 : passed cols frame129 groups138 = true := by decide +kernel

theorem cover138 : Covers (List.range' 648 10) :=
  (batch columns_checked frame129_checked match138).transport (by decide +kernel)

def frame130 : Frame :=
  ⟨![1,2,4,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62327,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62335,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61207,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61212,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62299,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61208,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61211,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame130_checked : validFrame frame130 = true := by decide +kernel

def groups139 : List Group :=
  [⟨.face 8,[⟨658,4543,0,false,false,49⟩]⟩,
   ⟨.face 11,[⟨659,4546,0,false,false,61⟩]⟩,
   ⟨.face 33,[⟨660,4549,6,true,true,61211⟩]⟩,
   ⟨.face 34,[⟨661,4552,6,true,true,61211⟩]⟩,
   ⟨.face 42,[⟨662,4553,0,false,false,253⟩,⟨663,4554,6,false,false,61212⟩,⟨664,4555,6,true,true,61211⟩]⟩,
   ⟨.face 45,[⟨665,4558,6,true,true,61211⟩]⟩,
   ⟨.face 46,[⟨666,4561,0,false,false,277⟩]⟩,
   ⟨.face 47,[⟨667,4564,6,true,true,61211⟩]⟩,
   ⟨.face 56,[⟨668,4566,4,true,true,280348⟩]⟩]

theorem match139 : passed cols frame130 groups139 = true := by decide +kernel

theorem cover139 : Covers (List.range' 658 11) :=
  (batch columns_checked frame130_checked match139).transport (by decide +kernel)

def frame131 : Frame :=
  ⟨![1,2,5,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62326,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62345,![0,1,2,4,5,3]⟩,⟨62348,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62350,![0,1,2,3,4,5]⟩,⟨61244,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62308,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61243,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame131_checked : validFrame frame131 = true := by decide +kernel

def groups141 : List Group :=
  [⟨.face 56,[⟨671,4578,6,false,false,61244⟩]⟩,
   ⟨.face 63,[⟨672,4585,0,true,true,373⟩]⟩]

theorem match141 : passed cols frame131 groups141 = true := by decide +kernel

theorem cover141 : Covers (List.range' 671 2) :=
  (batch columns_checked frame131_checked match141).transport (by decide +kernel)

def frame132 : Frame :=
  ⟨![1,2,5,9,11],
   fun i b => (if b then ![⟨62101,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62309,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62341,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61246,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62327,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62346,![0,1,2,4,5,3]⟩,⟨62349,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62350,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61245,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame132_checked : validFrame frame132 = true := by decide +kernel

def groups142 : List Group :=
  [⟨.face 56,[⟨673,4590,6,false,false,61246⟩]⟩]

theorem match142 : passed cols frame132 groups142 = true := by decide +kernel

theorem cover142 : Covers (List.range' 673 1) :=
  (batch columns_checked frame132_checked match142).transport (by decide +kernel)

def frame133 : Frame :=
  ⟨![1,2,6,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62317,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61268,![0,1,2,3,4,5]⟩]
        else ![⟨62108,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62332,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62354,![0,1,2,4,5,3]⟩,⟨62357,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61267,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame133_checked : validFrame frame133 = true := by decide +kernel

def groups143 : List Group :=
  [⟨.face 63,[⟨674,4595,5,false,false,192⟩]⟩]

theorem match143 : passed cols frame133 groups143 = true := by decide +kernel

theorem cover143 : Covers (List.range' 674 1) :=
  (batch columns_checked frame133_checked match143).transport (by decide +kernel)

def frame134 : Frame :=
  ⟨![1,2,6,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61262,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61272,![0,1,2,3,4,5]⟩]
        else ![⟨62110,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62333,![0,1,3,4,5,2]⟩,⟨62342,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62356,![0,1,2,4,5,3]⟩,⟨61261,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61271,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame134_checked : validFrame frame134 = true := by decide +kernel

def groups145 : List Group :=
  [⟨.face 41,[⟨680,4615,6,true,true,61271⟩]⟩,
   ⟨.face 48,[⟨681,4618,3,false,false,292⟩]⟩,
   ⟨.face 56,[⟨682,4621,3,false,false,292⟩]⟩]

theorem match145 : passed cols frame134 groups145 = true := by decide +kernel

theorem cover145 : Covers (List.range' 680 3) :=
  (batch columns_checked frame134_checked match145).transport (by decide +kernel)

def frame135 : Frame :=
  ⟨![1,2,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62346,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62359,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61281,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61286,![0,1,2,3,4,5]⟩]
        else ![⟨62115,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62319,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62355,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61282,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61285,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame135_checked : validFrame frame135 = true := by decide +kernel

def groups146 : List Group :=
  [⟨.face 33,[⟨683,4626,6,true,true,61285⟩]⟩,
   ⟨.face 40,[⟨684,4629,6,true,true,61285⟩]⟩,
   ⟨.face 62,[⟨685,4635,4,false,false,301626⟩]⟩]

theorem match146 : passed cols frame135 groups146 = true := by decide +kernel

theorem cover146 : Covers (List.range' 683 3) :=
  (batch columns_checked frame135_checked match146).transport (by decide +kernel)

def frame136 : Frame :=
  ⟨![1,3,4,6,8],
   fun i b => (if b then ![⟨62119,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62364,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61308,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61307,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame136_checked : validFrame frame136 = true := by decide +kernel

def groups148 : List Group :=
  [⟨.face 3,[⟨687,4639,6,false,false,61308⟩]⟩]

theorem match148 : passed cols frame136 groups148 = true := by decide +kernel

theorem cover148 : Covers (List.range' 687 1) :=
  (batch columns_checked frame136_checked match148).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover116, ``cover117, ``cover119, ``cover120, ``cover121, ``cover122, ``cover123, ``cover124, ``cover125, ``cover126, ``cover127, ``cover128, ``cover129, ``cover130, ``cover131, ``cover132, ``cover133, ``cover134, ``cover137, ``cover138, ``cover139, ``cover141, ``cover142, ``cover143, ``cover145, ``cover146, ``cover148] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame137 : Frame :=
  ⟨![1,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62367,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61314,![0,1,2,3,4,5]⟩]
        else ![⟨62120,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62360,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62366,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61313,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame137_checked : validFrame frame137 = true := by decide +kernel

def groups149 : List Group :=
  [⟨.face 35,[⟨688,4640,2,false,false,213⟩,⟨689,4641,2,true,false,597⟩,⟨690,4642,6,true,true,61313⟩]⟩,
   ⟨.face 43,[⟨691,4645,2,false,false,261⟩]⟩,
   ⟨.face 47,[⟨692,4648,2,false,false,261⟩]⟩,
   ⟨.face 53,[⟨693,4651,2,false,false,297⟩]⟩]

theorem match149 : passed cols frame137 groups149 = true := by decide +kernel

theorem cover149 : Covers (List.range' 688 6) :=
  (batch columns_checked frame137_checked match149).transport (by decide +kernel)

def frame138 : Frame :=
  ⟨![1,3,4,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61317,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61322,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62362,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62369,![0,1,2,3,5,4]⟩,⟨61318,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61321,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame138_checked : validFrame frame138 = true := by decide +kernel

def groups150 : List Group :=
  [⟨.face 32,[⟨694,4652,0,true,true,193⟩,⟨695,4653,6,false,false,61322⟩]⟩,
   ⟨.face 38,[⟨696,4654,0,true,true,229⟩,⟨697,4655,6,false,false,61322⟩]⟩,
   ⟨.face 46,[⟨698,4658,6,false,false,61322⟩]⟩]

theorem match150 : passed cols frame138 groups150 = true := by decide +kernel

theorem cover150 : Covers (List.range' 694 5) :=
  (batch columns_checked frame138_checked match150).transport (by decide +kernel)

def frame139 : Frame :=
  ⟨![1,3,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62301,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61332,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62371,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62373,![0,1,2,3,4,5]⟩,⟨1,id⟩,⟨62374,![0,1,2,3,4,5]⟩,⟨61331,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame139_checked : validFrame frame139 = true := by decide +kernel

def groups151 : List Group :=
  [⟨.face 37,[⟨699,4661,6,true,true,61331⟩]⟩]

theorem match151 : passed cols frame139 groups151 = true := by decide +kernel

theorem cover151 : Covers (List.range' 699 1) :=
  (batch columns_checked frame139_checked match151).transport (by decide +kernel)

def frame140 : Frame :=
  ⟨![1,3,5,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62306,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61348,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62361,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨62377,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62380,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62382,![0,1,2,3,4,5]⟩,⟨61347,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame140_checked : validFrame frame140 = true := by decide +kernel

def groups152 : List Group :=
  [⟨.face 52,[⟨700,4664,6,true,true,61347⟩]⟩,
   ⟨.face 63,[⟨701,4671,0,false,false,373⟩]⟩]

theorem match152 : passed cols frame140 groups152 = true := by decide +kernel

theorem cover152 : Covers (List.range' 700 2) :=
  (batch columns_checked frame140_checked match152).transport (by decide +kernel)

def frame141 : Frame :=
  ⟨![1,3,5,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62362,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62381,![0,1,2,3,5,4]⟩,⟨62382,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61350,![0,1,2,3,4,5]⟩]
        else ![⟨62128,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62307,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61349,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame141_checked : validFrame frame141 = true := by decide +kernel

def groups153 : List Group :=
  [⟨.face 37,[⟨702,4675,0,false,false,317514⟩]⟩,
   ⟨.face 54,[⟨703,4682,6,true,true,61349⟩]⟩,
   ⟨.face 61,[⟨704,4689,6,true,true,61349⟩]⟩]

theorem match153 : passed cols frame141 groups153 = true := by decide +kernel

theorem cover153 : Covers (List.range' 702 3) :=
  (batch columns_checked frame141_checked match153).transport (by decide +kernel)

def frame142 : Frame :=
  ⟨![1,3,6,8,10],
   fun i b => (if b then ![⟨62134,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62365,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨62385,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62389,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61370,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62315,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61369,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame142_checked : validFrame frame142 = true := by decide +kernel

def groups154 : List Group :=
  [⟨.face 37,[⟨705,4692,5,false,true,420⟩]⟩,
   ⟨.face 63,[⟨706,4697,5,true,true,192⟩]⟩]

theorem match154 : passed cols frame142 groups154 = true := by decide +kernel

theorem cover154 : Covers (List.range' 705 2) :=
  (batch columns_checked frame142_checked match154).transport (by decide +kernel)

def frame143 : Frame :=
  ⟨![1,3,6,8,11],
   fun i b => (if b then ![⟨62135,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62316,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62374,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61365,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61372,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61366,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61371,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame143_checked : validFrame frame143 = true := by decide +kernel

def groups155 : List Group :=
  [⟨.face 1,[⟨707,4702,4,false,false,11⟩]⟩,
   ⟨.face 4,[⟨708,4707,4,false,false,29⟩]⟩,
   ⟨.face 35,[⟨709,4712,4,true,false,599⟩]⟩,
   ⟨.face 36,[⟨710,4715,6,true,true,61371⟩]⟩,
   ⟨.face 39,[⟨711,4718,6,true,true,61371⟩]⟩,
   ⟨.face 49,[⟨712,4721,4,true,false,587⟩,⟨713,4722,6,true,true,61371⟩]⟩,
   ⟨.face 52,[⟨714,4725,4,false,false,221⟩]⟩]

theorem match155 : passed cols frame143 groups155 = true := by decide +kernel

theorem cover155 : Covers (List.range' 707 8) :=
  (batch columns_checked frame143_checked match155).transport (by decide +kernel)

def frame144 : Frame :=
  ⟨![1,3,6,10,11],
   fun i b => (if b then ![⟨62137,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62367,![0,1,3,4,5,2]⟩,⟨62376,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62388,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨62390,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61378,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61377,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame144_checked : validFrame frame144 = true := by decide +kernel

def groups156 : List Group :=
  [⟨.face 33,[⟨715,4728,6,false,false,61378⟩]⟩,
   ⟨.face 48,[⟨716,4731,2,false,true,675⟩,⟨717,4732,6,false,false,61378⟩]⟩,
   ⟨.face 63,[⟨718,4737,2,true,true,357⟩]⟩]

theorem match156 : passed cols frame144 groups156 = true := by decide +kernel

theorem cover156 : Covers (List.range' 715 4) :=
  (batch columns_checked frame144_checked match156).transport (by decide +kernel)

def frame145 : Frame :=
  ⟨![1,3,7,8,11],
   fun i b => (if b then ![⟨62140,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62386,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61381,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61386,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62378,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62392,![0,1,2,3,5,4]⟩,⟨61382,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61385,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame145_checked : validFrame frame145 = true := by decide +kernel

def groups157 : List Group :=
  [⟨.face 18,[⟨719,4743,4,true,true,327432⟩]⟩,
   ⟨.face 38,[⟨720,4746,6,false,false,61386⟩]⟩,
   ⟨.face 48,[⟨721,4750,4,true,true,327728⟩]⟩]

theorem match157 : passed cols frame145 groups157 = true := by decide +kernel

theorem cover157 : Covers (List.range' 719 3) :=
  (batch columns_checked frame145_checked match157).transport (by decide +kernel)

def frame146 : Frame :=
  ⟨![1,4,5,6,8],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62322,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61404,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62394,![0,1,2,3,4,5]⟩,⟨61403,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame146_checked : validFrame frame146 = true := by decide +kernel

def groups159 : List Group :=
  [⟨.face 21,[⟨724,4757,6,false,false,61404⟩]⟩]

theorem match159 : passed cols frame146 groups159 = true := by decide +kernel

theorem cover159 : Covers (List.range' 724 1) :=
  (batch columns_checked frame146_checked match159).transport (by decide +kernel)

def frame147 : Frame :=
  ⟨![1,4,5,6,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,2,3,4,5]⟩,⟨61406,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61405,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame147_checked : validFrame frame147 = true := by decide +kernel

def groups160 : List Group :=
  [⟨.face 19,[⟨725,4758,6,true,true,61405⟩]⟩]

theorem match160 : passed cols frame147 groups160 = true := by decide +kernel

theorem cover160 : Covers (List.range' 725 1) :=
  (batch columns_checked frame147_checked match160).transport (by decide +kernel)

def frame148 : Frame :=
  ⟨![1,4,6,8,11],
   fun i b => (if b then ![⟨62148,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62331,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62394,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61426,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62401,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61425,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame148_checked : validFrame frame148 = true := by decide +kernel

def groups161 : List Group :=
  [⟨.face 38,[⟨726,4761,6,false,false,61426⟩]⟩,
   ⟨.face 39,[⟨727,4762,3,true,true,238⟩,⟨728,4763,6,false,false,61426⟩]⟩,
   ⟨.face 53,[⟨729,4766,3,true,true,322⟩]⟩,
   ⟨.face 55,[⟨730,4769,3,true,true,334⟩]⟩]

theorem match161 : passed cols frame148 groups161 = true := by decide +kernel

theorem cover161 : Covers (List.range' 726 5) :=
  (batch columns_checked frame148_checked match161).transport (by decide +kernel)

def frame149 : Frame :=
  ⟨![1,4,6,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62366,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62402,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61430,![0,1,2,3,4,5]⟩]
        else ![⟨62149,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62395,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61429,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame149_checked : validFrame frame149 = true := by decide +kernel

def groups162 : List Group :=
  [⟨.face 11,[⟨731,4772,6,true,true,61429⟩]⟩,
   ⟨.face 37,[⟨732,4775,2,false,false,201⟩]⟩,
   ⟨.face 39,[⟨733,4778,2,false,false,213⟩]⟩,
   ⟨.face 40,[⟨734,4781,2,false,false,243⟩]⟩,
   ⟨.face 42,[⟨735,4786,2,false,false,255⟩,⟨736,4787,6,true,true,61429⟩]⟩,
   ⟨.face 43,[⟨737,4788,2,false,false,261⟩,⟨738,4789,2,true,false,645⟩,⟨739,4790,6,true,true,61429⟩]⟩,
   ⟨.face 57,[⟨740,4793,2,false,false,345⟩,⟨741,4794,6,false,false,61430⟩]⟩,
   ⟨.face 59,[⟨742,4797,2,false,false,357⟩,⟨743,4798,6,false,false,61430⟩]⟩]

theorem match162 : passed cols frame149 groups162 = true := by decide +kernel

theorem cover162 : Covers (List.range' 731 13) :=
  (batch columns_checked frame149_checked match162).transport (by decide +kernel)

def frame150 : Frame :=
  ⟨![1,4,8,9,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨62335,![0,2,3,4,5,1]⟩,⟨62369,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61433,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61438,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62397,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61434,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61437,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame150_checked : validFrame frame150 = true := by decide +kernel

def groups163 : List Group :=
  [⟨.face 14,[⟨744,4801,6,false,false,61438⟩]⟩,
   ⟨.face 36,[⟨745,4804,6,false,false,61438⟩]⟩,
   ⟨.face 37,[⟨746,4807,0,true,true,217⟩]⟩,
   ⟨.face 38,[⟨747,4810,0,true,true,229⟩]⟩,
   ⟨.face 39,[⟨748,4813,0,true,true,229⟩]⟩,
   ⟨.face 46,[⟨749,4814,0,true,true,277⟩,⟨750,4815,6,false,false,61438⟩]⟩]

theorem match163 : passed cols frame150 groups163 = true := by decide +kernel

theorem cover163 : Covers (List.range' 744 7) :=
  (batch columns_checked frame150_checked match163).transport (by decide +kernel)

def frame151 : Frame :=
  ⟨![1,5,8,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62348,![0,2,3,4,5,1]⟩,⟨62380,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61474,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62396,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨62409,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62413,![0,1,2,3,4,5]⟩,⟨61473,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame151_checked : validFrame frame151 = true := by decide +kernel

def groups164 : List Group :=
  [⟨.face 63,[⟨751,4820,0,false,false,373⟩]⟩]

theorem match164 : passed cols frame151 groups164 = true := by decide +kernel

theorem cover164 : Covers (List.range' 751 1) :=
  (batch columns_checked frame151_checked match164).transport (by decide +kernel)

def frame152 : Frame :=
  ⟨![1,6,8,9,10],
   fun i b => (if b then ![⟨62162,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62400,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨62414,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61494,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62357,![0,2,3,4,5,1]⟩,⟨62389,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61493,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame152_checked : validFrame frame152 = true := by decide +kernel

def groups165 : List Group :=
  [⟨.face 63,[⟨752,4823,5,true,true,192⟩]⟩]

theorem match165 : passed cols frame152 groups165 = true := by decide +kernel

theorem cover165 : Covers (List.range' 752 1) :=
  (batch columns_checked frame152_checked match165).transport (by decide +kernel)

def frame153 : Frame :=
  ⟨![1,6,8,9,11],
   fun i b => (if b then ![⟨62163,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61258,![0,2,3,4,5,1]⟩,⟨61366,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62406,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61496,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61257,![0,2,3,4,5,1]⟩,⟨61365,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62415,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61495,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame153_checked : validFrame frame153 = true := by decide +kernel

def groups166 : List Group :=
  [⟨.face 57,[⟨753,4826,6,true,true,61495⟩]⟩,
   ⟨.face 63,[⟨754,4829,4,false,false,287⟩]⟩]

theorem match166 : passed cols frame153 groups166 = true := by decide +kernel

theorem cover166 : Covers (List.range' 753 2) :=
  (batch columns_checked frame153_checked match166).transport (by decide +kernel)

def frame154 : Frame :=
  ⟨![1,6,8,10,11],
   fun i b => (if b then ![⟨62164,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61262,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨62401,![0,2,3,4,5,1]⟩,⟨62407,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62416,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61498,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨61261,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61497,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame154_checked : validFrame frame154 = true := by decide +kernel

def groups167 : List Group :=
  [⟨.face 36,[⟨755,4834,6,false,false,61498⟩]⟩,
   ⟨.face 37,[⟨756,4837,3,false,true,610⟩,⟨757,4838,6,false,false,61498⟩]⟩,
   ⟨.face 52,[⟨758,4841,6,false,false,61498⟩]⟩,
   ⟨.face 63,[⟨759,4844,3,true,true,334⟩]⟩]

theorem match167 : passed cols frame154 groups167 = true := by decide +kernel

theorem cover167 : Covers (List.range' 755 5) :=
  (batch columns_checked frame154_checked match167).transport (by decide +kernel)

def frame155 : Frame :=
  ⟨![1,6,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62390,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61500,![0,1,2,3,4,5]⟩]
        else ![⟨62165,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62402,![0,2,3,4,5,1]⟩,⟨62408,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62417,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61499,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame155_checked : validFrame frame155 = true := by decide +kernel

def groups168 : List Group :=
  [⟨.face 41,[⟨760,4847,2,true,false,633⟩,⟨761,4848,6,true,true,61499⟩]⟩,
   ⟨.face 56,[⟨762,4851,6,true,true,61499⟩]⟩,
   ⟨.face 63,[⟨763,4854,2,false,false,357⟩]⟩]

theorem match168 : passed cols frame155 groups168 = true := by decide +kernel

theorem cover168 : Covers (List.range' 760 4) :=
  (batch columns_checked frame155_checked match168).transport (by decide +kernel)

def frame156 : Frame :=
  ⟨![1,7,8,9,11],
   fun i b => (if b then ![⟨62167,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62359,![0,2,3,4,5,1]⟩,⟨62392,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨62415,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61501,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61506,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62410,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61502,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61505,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame156_checked : validFrame frame156 = true := by decide +kernel

def groups169 : List Group :=
  [⟨.face 46,[⟨764,4857,6,false,false,61506⟩]⟩,
   ⟨.face 62,[⟨765,4861,4,true,true,361536⟩]⟩]

theorem match169 : passed cols frame156 groups169 = true := by decide +kernel

theorem cover169 : Covers (List.range' 764 2) :=
  (batch columns_checked frame156_checked match169).transport (by decide +kernel)

def frame157 : Frame :=
  ⟨![2,3,4,6,7],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61524,![0,1,2,3,4,5]⟩]
        else ![⟨62172,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨1,id⟩,⟨61523,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame157_checked : validFrame frame157 = true := by decide +kernel

def groups171 : List Group :=
  [⟨.face 1,[⟨767,4865,6,true,true,61523⟩]⟩,
   ⟨.face 5,[⟨768,4866,5,false,false,36⟩]⟩]

theorem match171 : passed cols frame157 groups171 = true := by decide +kernel

theorem cover171 : Covers (List.range' 767 2) :=
  (batch columns_checked frame157_checked match171).transport (by decide +kernel)

def frame158 : Frame :=
  ⟨![2,3,4,6,11],
   fun i b => (if b then ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61530,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,3,5,4]⟩,⟨62429,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61529,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame158_checked : validFrame frame158 = true := by decide +kernel

def groups172 : List Group :=
  [⟨.face 0,[⟨769,4867,1,true,true,2⟩]⟩,
   ⟨.face 32,[⟨770,4868,1,true,true,194⟩]⟩,
   ⟨.face 36,[⟨771,4869,6,false,false,61530⟩]⟩,
   ⟨.face 37,[⟨772,4870,1,true,true,224⟩]⟩]

theorem match172 : passed cols frame158 groups172 = true := by decide +kernel

theorem cover172 : Covers (List.range' 769 4) :=
  (batch columns_checked frame158_checked match172).transport (by decide +kernel)

def frame159 : Frame :=
  ⟨![2,3,4,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62421,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,2,3,5,4]⟩,⟨61533,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61538,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61534,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61537,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame159_checked : validFrame frame159 = true := by decide +kernel

def groups173 : List Group :=
  [⟨.face 32,[⟨773,4871,6,true,true,61537⟩]⟩,
   ⟨.face 36,[⟨774,4872,0,false,false,217⟩]⟩,
   ⟨.face 38,[⟨775,4873,0,false,false,229⟩,⟨776,4874,6,true,true,61537⟩]⟩]

theorem match173 : passed cols frame159 groups173 = true := by decide +kernel

theorem cover173 : Covers (List.range' 773 4) :=
  (batch columns_checked frame159_checked match173).transport (by decide +kernel)

def frame160 : Frame :=
  ⟨![2,3,4,9,11],
   fun i b => (if b then ![⟨62178,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62428,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61539,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61544,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62299,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62423,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62431,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61540,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61543,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame160_checked : validFrame frame160 = true := by decide +kernel

def groups174 : List Group :=
  [⟨.face 8,[⟨777,4881,6,true,true,61543⟩]⟩]

theorem match174 : passed cols frame160 groups174 = true := by decide +kernel

theorem cover174 : Covers (List.range' 777 1) :=
  (batch columns_checked frame160_checked match174).transport (by decide +kernel)

def frame161 : Frame :=
  ⟨![2,3,5,6,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61551,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61556,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62419,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62436,![0,1,2,3,5,4]⟩,⟨61552,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62438,![0,1,2,3,4,5]⟩,⟨61555,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame161_checked : validFrame frame161 = true := by decide +kernel

def groups175 : List Group :=
  [⟨.face 16,[⟨778,4882,1,false,false,98⟩]⟩]

theorem match175 : passed cols frame161 groups175 = true := by decide +kernel

theorem cover175 : Covers (List.range' 778 1) :=
  (batch columns_checked frame161_checked match175).transport (by decide +kernel)

def frame162 : Frame :=
  ⟨![2,3,5,7,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62420,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62439,![0,1,2,3,5,4]⟩,⟨62441,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62443,![0,1,2,3,4,5]⟩,⟨61564,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62304,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61563,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame162_checked : validFrame frame162 = true := by decide +kernel

def groups176 : List Group :=
  [⟨.face 50,[⟨779,4885,0,false,true,685⟩]⟩,
   ⟨.face 63,[⟨780,4892,0,true,true,373⟩]⟩]

theorem match176 : passed cols frame162 groups176 = true := by decide +kernel

theorem cover176 : Covers (List.range' 779 2) :=
  (batch columns_checked frame162_checked match176).transport (by decide +kernel)

def frame163 : Frame :=
  ⟨![2,3,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62312,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61588,![0,1,2,3,4,5]⟩]
        else ![⟨62189,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62426,![0,1,3,4,5,2]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62448,![0,1,2,3,5,4]⟩,⟨62450,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61587,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame163_checked : validFrame frame163 = true := by decide +kernel

def groups177 : List Group :=
  [⟨.face 63,[⟨781,4897,5,false,false,192⟩]⟩]

theorem match177 : passed cols frame163 groups177 = true := by decide +kernel

theorem cover177 : Covers (List.range' 781 1) :=
  (batch columns_checked frame163_checked match177).transport (by decide +kernel)

def frame164 : Frame :=
  ⟨![2,3,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62449,![0,1,2,3,5,4]⟩,⟨61583,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61590,![0,1,2,3,4,5]⟩]
        else ![⟨62190,![1,2,3,4,5,0]⟩,⟨62313,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62434,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61584,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61589,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame164_checked : validFrame frame164 = true := by decide +kernel

def groups178 : List Group :=
  [⟨.face 33,[⟨782,4900,6,true,true,61589⟩]⟩,
   ⟨.face 49,[⟨783,4903,6,false,false,61590⟩]⟩,
   ⟨.face 50,[⟨784,4906,4,false,true,593⟩,⟨785,4907,6,false,false,61590⟩]⟩,
   ⟨.face 55,[⟨786,4910,4,true,true,239⟩]⟩,
   ⟨.face 59,[⟨787,4912,3,false,false,384662⟩]⟩]

theorem match178 : passed cols frame164 groups178 = true := by decide +kernel

theorem cover178 : Covers (List.range' 782 6) :=
  (batch columns_checked frame164_checked match178).transport (by decide +kernel)

def frame165 : Frame :=
  ⟨![2,3,6,10,11],
   fun i b => (if b then ![⟨62194,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62438,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61598,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61604,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62429,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62453,![0,1,2,4,5,3]⟩,⟨61597,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61603,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame165_checked : validFrame frame165 = true := by decide +kernel

def groups179 : List Group :=
  [⟨.face 17,[⟨788,4915,6,true,true,61603⟩]⟩,
   ⟨.face 48,[⟨789,4918,1,false,false,290⟩]⟩,
   ⟨.face 50,[⟨790,4923,1,false,false,290⟩,⟨791,4924,1,true,false,674⟩,⟨792,4925,6,true,true,61603⟩]⟩,
   ⟨.face 52,[⟨793,4930,1,false,false,314⟩]⟩,
   ⟨.face 59,[⟨794,4932,3,true,true,389152⟩]⟩]

theorem match179 : passed cols frame165 groups179 = true := by decide +kernel

theorem cover179 : Covers (List.range' 788 7) :=
  (batch columns_checked frame165_checked match179).transport (by decide +kernel)

def frame166 : Frame :=
  ⟨![2,3,7,9,11],
   fun i b => (if b then ![⟨60751,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨61583,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62455,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61613,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61618,![0,1,2,3,4,5]⟩]
        else ![⟨60752,![1,2,3,4,5,0]⟩,⟨62319,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62442,![0,1,3,4,5,2]⟩,⟨61584,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61614,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61617,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame166_checked : validFrame frame166 = true := by decide +kernel

def groups180 : List Group :=
  [⟨.face 43,[⟨795,4936,0,false,false,392522⟩]⟩]

theorem match180 : passed cols frame166 groups180 = true := by decide +kernel

theorem cover180 : Covers (List.range' 795 1) :=
  (batch columns_checked frame166_checked match180).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover149, ``cover150, ``cover151, ``cover152, ``cover153, ``cover154, ``cover155, ``cover156, ``cover157, ``cover159, ``cover160, ``cover161, ``cover162, ``cover163, ``cover164, ``cover165, ``cover166, ``cover167, ``cover168, ``cover169, ``cover171, ``cover172, ``cover173, ``cover174, ``cover175, ``cover176, ``cover177, ``cover178, ``cover179, ``cover180] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame167 : Frame :=
  ⟨![2,3,7,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61159,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61533,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61608,![0,1,2,4,5,3]⟩,⟨61614,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61620,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61160,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨61534,![0,1,3,4,5,2]⟩,⟨62443,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61607,![0,1,2,4,5,3]⟩,⟨61613,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61619,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame167_checked : validFrame frame167 = true := by decide +kernel

def groups181 : List Group :=
  [⟨.face 48,[⟨796,4939,6,false,false,61620⟩]⟩]

theorem match181 : passed cols frame167 groups181 = true := by decide +kernel

theorem cover181 : Covers (List.range' 796 1) :=
  (batch columns_checked frame167_checked match181).transport (by decide +kernel)

def frame168 : Frame :=
  ⟨![2,4,5,7,9],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61644,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62466,![0,1,2,3,4,5]⟩,⟨61643,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame168_checked : validFrame frame168 = true := by decide +kernel

def groups182 : List Group :=
  [⟨.face 0,[⟨797,4940,6,true,true,61643⟩]⟩,
   ⟨.face 2,[⟨798,4941,0,false,false,13⟩]⟩,
   ⟨.face 8,[⟨799,4942,0,false,false,49⟩,⟨800,4943,6,true,true,61643⟩]⟩]

theorem match182 : passed cols frame168 groups182 = true := by decide +kernel

theorem cover182 : Covers (List.range' 797 4) :=
  (batch columns_checked frame168_checked match182).transport (by decide +kernel)

def frame169 : Frame :=
  ⟨![2,4,6,7,9],
   fun i b => (if b then ![⟨62210,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62472,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61664,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62425,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61663,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame169_checked : validFrame frame169 = true := by decide +kernel

def groups183 : List Group :=
  [⟨.face 9,[⟨801,4944,6,false,false,61664⟩]⟩,
   ⟨.face 57,[⟨802,4947,5,true,true,156⟩]⟩]

theorem match183 : passed cols frame169 groups183 = true := by decide +kernel

theorem cover183 : Covers (List.range' 801 2) :=
  (batch columns_checked frame169_checked match183).transport (by decide +kernel)

def frame170 : Frame :=
  ⟨![2,4,6,7,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62474,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62476,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61668,![0,1,2,3,4,5]⟩]
        else ![⟨62211,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62457,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61667,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame170_checked : validFrame frame170 = true := by decide +kernel

def groups184 : List Group :=
  [⟨.face 33,[⟨803,4948,3,false,false,202⟩,⟨804,4949,6,true,true,61667⟩]⟩,
   ⟨.face 34,[⟨805,4952,3,false,false,208⟩]⟩,
   ⟨.face 39,[⟨806,4955,6,true,true,61667⟩]⟩,
   ⟨.face 48,[⟨807,4960,6,true,true,61667⟩]⟩]

theorem match184 : passed cols frame170 groups184 = true := by decide +kernel

theorem cover184 : Covers (List.range' 803 5) :=
  (batch columns_checked frame170_checked match184).transport (by decide +kernel)

def frame171 : Frame :=
  ⟨![2,4,6,9,11],
   fun i b => (if b then ![⟨62215,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62428,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨62461,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61678,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨62480,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61677,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame171_checked : validFrame frame171 = true := by decide +kernel

def groups185 : List Group :=
  [⟨.face 45,[⟨808,4963,6,false,false,61678⟩]⟩,
   ⟨.face 47,[⟨809,4966,6,false,false,61678⟩]⟩,
   ⟨.face 56,[⟨810,4971,6,false,false,61678⟩]⟩]

theorem match185 : passed cols frame171 groups185 = true := by decide +kernel

theorem cover185 : Covers (List.range' 808 3) :=
  (batch columns_checked frame171_checked match185).transport (by decide +kernel)

def frame172 : Frame :=
  ⟨![2,4,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62466,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨62482,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨61689,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61694,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62431,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61690,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61693,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame172_checked : validFrame frame172 = true := by decide +kernel

def groups186 : List Group :=
  [⟨.face 40,[⟨811,4972,0,true,false,625⟩,⟨812,4973,6,true,true,61693⟩]⟩]

theorem match186 : passed cols frame172 groups186 = true := by decide +kernel

theorem cover186 : Covers (List.range' 811 2) :=
  (batch columns_checked frame172_checked match186).transport (by decide +kernel)

def frame173 : Frame :=
  ⟨![2,4,8,9,11],
   fun i b => (if b then ![⟨62223,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62478,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61697,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61702,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62335,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62469,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨62482,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨61698,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61701,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame173_checked : validFrame frame173 = true := by decide +kernel

def groups187 : List Group :=
  [⟨.face 40,[⟨813,4978,6,true,true,61701⟩]⟩]

theorem match187 : passed cols frame173 groups187 = true := by decide +kernel

theorem cover187 : Covers (List.range' 813 1) :=
  (batch columns_checked frame173_checked match187).transport (by decide +kernel)

def frame174 : Frame :=
  ⟨![2,5,7,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62465,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62487,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62489,![0,1,2,3,4,5]⟩,⟨61746,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62345,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62441,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61745,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame174_checked : validFrame frame174 = true := by decide +kernel

def groups188 : List Group :=
  [⟨.face 63,[⟨814,4983,0,true,true,373⟩]⟩]

theorem match188 : passed cols frame174 groups188 = true := by decide +kernel

theorem cover188 : Covers (List.range' 814 1) :=
  (batch columns_checked frame174_checked match188).transport (by decide +kernel)

def frame175 : Frame :=
  ⟨![2,6,7,9,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62354,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62450,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61772,![0,1,2,3,4,5]⟩]
        else ![⟨62232,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62475,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62490,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨61771,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame175_checked : validFrame frame175 = true := by decide +kernel

def groups190 : List Group :=
  [⟨.face 63,[⟨817,4995,5,false,false,192⟩]⟩]

theorem match190 : passed cols frame175 groups190 = true := by decide +kernel

theorem cover190 : Covers (List.range' 817 1) :=
  (batch columns_checked frame175_checked match190).transport (by decide +kernel)

def frame176 : Frame :=
  ⟨![2,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62356,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61766,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61776,![0,1,2,3,4,5]⟩]
        else ![⟨62234,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62476,![0,2,3,4,5,1]⟩,⟨62486,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61765,![0,1,2,4,5,3]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61775,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame176_checked : validFrame frame176 = true := by decide +kernel

def groups192 : List Group :=
  [⟨.face 35,[⟨820,5004,3,false,false,214⟩]⟩,
   ⟨.face 50,[⟨821,5009,3,false,false,304⟩,⟨822,5010,6,true,true,61775⟩]⟩]

theorem match192 : passed cols frame176 groups192 = true := by decide +kernel

theorem cover192 : Covers (List.range' 820 3) :=
  (batch columns_checked frame176_checked match192).transport (by decide +kernel)

def frame177 : Frame :=
  ⟨![2,7,8,9,11],
   fun i b => (if b then ![⟨60873,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62455,![0,2,3,4,5,1]⟩,⟨62482,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨61762,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61787,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61792,![0,1,2,3,4,5]⟩]
        else ![⟨60874,![1,2,3,4,5,0]⟩,⟨62359,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62488,![0,2,3,4,5,1]⟩,⟨61761,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61788,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61791,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame177_checked : validFrame frame177 = true := by decide +kernel

def groups193 : List Group :=
  [⟨.face 43,[⟨823,5014,0,false,false,443354⟩]⟩]

theorem match193 : passed cols frame177 groups193 = true := by decide +kernel

theorem cover193 : Covers (List.range' 823 1) :=
  (batch columns_checked frame177_checked match193).transport (by decide +kernel)

def frame178 : Frame :=
  ⟨![2,7,9,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨61281,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61614,![0,2,3,4,5,1]⟩,⟨61690,![0,2,3,4,5,1]⟩,⟨62489,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨61787,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61796,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨61282,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61613,![0,2,3,4,5,1]⟩,⟨61689,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61788,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61795,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame178_checked : validFrame frame178 = true := by decide +kernel

def groups194 : List Group :=
  [⟨.face 56,[⟨824,5017,6,true,true,61795⟩]⟩]

theorem match194 : passed cols frame178 groups194 = true := by decide +kernel

theorem cover194 : Covers (List.range' 824 1) :=
  (batch columns_checked frame178_checked match194).transport (by decide +kernel)

def frame179 : Frame :=
  ⟨![3,4,6,7,11],
   fun i b => (if b then ![⟨62242,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62491,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62505,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61834,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62506,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61833,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame179_checked : validFrame frame179 = true := by decide +kernel

def groups195 : List Group :=
  [⟨.face 1,[⟨825,5020,6,false,false,61834⟩]⟩,
   ⟨.face 32,[⟨826,5022,0,true,true,454156⟩]⟩,
   ⟨.face 33,[⟨827,5023,2,true,true,201⟩,⟨828,5024,6,false,false,61834⟩]⟩,
   ⟨.face 36,[⟨829,5027,2,true,true,195⟩]⟩,
   ⟨.face 41,[⟨830,5030,2,true,true,249⟩]⟩,
   ⟨.face 48,[⟨831,5035,6,false,false,61834⟩]⟩]

theorem match195 : passed cols frame179 groups195 = true := by decide +kernel

theorem cover195 : Covers (List.range' 825 7) :=
  (batch columns_checked frame179_checked match195).transport (by decide +kernel)

def frame180 : Frame :=
  ⟨![3,4,6,8,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62508,![0,1,2,3,5,4]⟩,⟨62509,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61840,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61839,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame180_checked : validFrame frame180 = true := by decide +kernel

def groups196 : List Group :=
  [⟨.face 0,[⟨832,5036,1,false,false,2⟩,⟨833,5037,6,true,true,61839⟩]⟩,
   ⟨.face 1,[⟨834,5038,1,false,false,8⟩,⟨835,5039,6,true,true,61839⟩]⟩,
   ⟨.face 4,[⟨836,5040,1,false,false,26⟩,⟨837,5041,6,true,true,61839⟩]⟩,
   ⟨.face 5,[⟨838,5042,1,false,false,32⟩,⟨839,5043,6,true,true,61839⟩]⟩,
   ⟨.face 20,[⟨840,5046,6,true,true,61839⟩]⟩,
   ⟨.face 21,[⟨841,5049,6,true,true,61839⟩]⟩,
   ⟨.face 32,[⟨842,5050,1,false,false,194⟩,⟨843,5051,6,true,true,61839⟩]⟩,
   ⟨.face 33,[⟨844,5052,1,false,false,200⟩,⟨845,5053,6,true,true,61839⟩]⟩,
   ⟨.face 36,[⟨846,5054,1,false,false,218⟩,⟨847,5055,6,true,true,61839⟩]⟩,
   ⟨.face 48,[⟨848,5058,1,false,false,290⟩]⟩,
   ⟨.face 52,[⟨849,5061,6,true,true,61839⟩]⟩]

theorem match196 : passed cols frame180 groups196 = true := by decide +kernel

theorem cover196 : Covers (List.range' 832 18) :=
  (batch columns_checked frame180_checked match196).transport (by decide +kernel)

def frame181 : Frame :=
  ⟨![3,4,7,8,11],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61849,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61854,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62497,![0,1,3,4,5,2]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62512,![0,1,2,3,5,4]⟩,⟨61850,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61853,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame181_checked : validFrame frame181 = true := by decide +kernel

def groups197 : List Group :=
  [⟨.face 1,[⟨850,5064,0,true,true,1⟩]⟩,
   ⟨.face 5,[⟨851,5067,0,true,true,25⟩]⟩,
   ⟨.face 7,[⟨852,5070,0,true,true,37⟩]⟩,
   ⟨.face 32,[⟨853,5071,0,false,true,577⟩,⟨854,5072,0,true,true,193⟩,⟨855,5073,6,false,false,61854⟩]⟩,
   ⟨.face 34,[⟨856,5074,0,true,true,205⟩,⟨857,5075,6,false,false,61854⟩]⟩,
   ⟨.face 36,[⟨858,5076,0,true,true,217⟩,⟨859,5077,6,false,false,61854⟩]⟩]

theorem match197 : passed cols frame181 groups197 = true := by decide +kernel

theorem cover197 : Covers (List.range' 850 10) :=
  (batch columns_checked frame181_checked match197).transport (by decide +kernel)

def frame182 : Frame :=
  ⟨![3,5,6,7,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![0,1,2,3,4,5]⟩,⟨61876,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61875,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame182_checked : validFrame frame182 = true := by decide +kernel

def groups198 : List Group :=
  [⟨.face 0,[⟨860,5078,2,false,false,3⟩,⟨861,5079,6,true,true,61875⟩]⟩,
   ⟨.face 16,[⟨862,5080,2,false,false,99⟩]⟩,
   ⟨.face 49,[⟨863,5083,2,false,false,297⟩]⟩]

theorem match198 : passed cols frame182 groups198 = true := by decide +kernel

theorem cover198 : Covers (List.range' 860 4) :=
  (batch columns_checked frame182_checked match198).transport (by decide +kernel)

def frame183 : Frame :=
  ⟨![3,5,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨62377,![1,2,3,4,5,0]⟩,⟨62439,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61898,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62496,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62520,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62522,![0,1,2,3,4,5]⟩,⟨61897,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame183_checked : validFrame frame183 = true := by decide +kernel

def groups199 : List Group :=
  [⟨.face 63,[⟨864,5088,0,false,false,373⟩]⟩]

theorem match199 : passed cols frame183 groups199 = true := by decide +kernel

theorem cover199 : Covers (List.range' 864 1) :=
  (batch columns_checked frame183_checked match199).transport (by decide +kernel)

def frame184 : Frame :=
  ⟨![3,6,7,8,10],
   fun i b => (if b then ![⟨62262,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62504,![0,2,3,4,5,1]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62524,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨1,id⟩,⟨61922,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62385,![1,2,3,4,5,0]⟩,⟨62448,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61921,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame184_checked : validFrame frame184 = true := by decide +kernel

def groups200 : List Group :=
  [⟨.face 63,[⟨865,5091,5,true,true,192⟩]⟩]

theorem match200 : passed cols frame184 groups200 = true := by decide +kernel

theorem cover200 : Covers (List.range' 865 1) :=
  (batch columns_checked frame184_checked match200).transport (by decide +kernel)

def frame185 : Frame :=
  ⟨![3,6,7,8,11],
   fun i b => (if b then ![⟨62263,![1,2,3,4,5,0]⟩,⟨62386,![1,2,3,4,5,0]⟩,⟨62449,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62515,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61917,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨0,id⟩,⟨61924,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61918,![0,1,2,3,5,4]⟩,⟨1,id⟩,⟨0,id⟩,⟨61923,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame185_checked : validFrame frame185 = true := by decide +kernel

def groups201 : List Group :=
  [⟨.face 51,[⟨866,5094,6,true,true,61923⟩]⟩,
   ⟨.face 54,[⟨867,5097,4,false,false,233⟩]⟩]

theorem match201 : passed cols frame185 groups201 = true := by decide +kernel

theorem cover201 : Covers (List.range' 866 2) :=
  (batch columns_checked frame185_checked match201).transport (by decide +kernel)

def frame186 : Frame :=
  ⟨![3,6,7,10,11],
   fun i b => (if b then ![⟨62265,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62506,![0,2,3,4,5,1]⟩,⟨62517,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨62525,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61930,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62388,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61929,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame186_checked : validFrame frame186 = true := by decide +kernel

def groups202 : List Group :=
  [⟨.face 35,[⟨868,5100,6,false,false,61930⟩]⟩,
   ⟨.face 50,[⟨869,5104,6,false,false,61930⟩]⟩,
   ⟨.face 54,[⟨870,5107,6,false,false,61930⟩]⟩,
   ⟨.face 63,[⟨871,5110,2,true,true,357⟩]⟩]

theorem match202 : passed cols frame186 groups202 = true := by decide +kernel

theorem cover202 : Covers (List.range' 868 4) :=
  (batch columns_checked frame186_checked match202).transport (by decide +kernel)

def frame187 : Frame :=
  ⟨![3,6,8,10,11],
   fun i b => (if b then ![⟨62267,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62453,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨62519,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61932,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61938,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62509,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨61931,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61937,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame187_checked : validFrame frame187 = true := by decide +kernel

def groups203 : List Group :=
  [⟨.face 37,[⟨872,5113,6,true,true,61937⟩]⟩,
   ⟨.face 49,[⟨873,5116,6,true,true,61937⟩]⟩,
   ⟨.face 52,[⟨874,5119,1,false,false,314⟩]⟩,
   ⟨.face 54,[⟨875,5122,1,false,false,314⟩]⟩]

theorem match203 : passed cols frame187 groups203 = true := by decide +kernel

theorem cover203 : Covers (List.range' 872 4) :=
  (batch columns_checked frame187_checked match203).transport (by decide +kernel)

def frame188 : Frame :=
  ⟨![3,7,8,10,11],
   fun i b => (if b then ![⟨1,id⟩,⟨61381,![1,2,3,4,5,0]⟩,⟨61607,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61850,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61942,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61948,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨61382,![1,2,3,4,5,0]⟩,⟨61608,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61849,![0,2,3,4,5,1]⟩,⟨62522,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61941,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨61947,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame188_checked : validFrame frame188 = true := by decide +kernel

def groups204 : List Group :=
  [⟨.face 52,[⟨876,5126,6,false,false,61948⟩]⟩]

theorem match204 : passed cols frame188 groups204 = true := by decide +kernel

theorem cover204 : Covers (List.range' 876 1) :=
  (batch columns_checked frame188_checked match204).transport (by decide +kernel)

def frame189 : Frame :=
  ⟨![4,5,7,8,9],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,1,2,3,4,5]⟩,⟨61972,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![0,1,2,3,4,5]⟩,⟨0,id⟩,⟨61971,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame189_checked : validFrame frame189 = true := by decide +kernel

def groups205 : List Group :=
  [⟨.face 0,[⟨877,5127,0,true,true,1⟩,⟨878,5128,6,false,false,61972⟩]⟩,
   ⟨.face 2,[⟨879,5129,6,false,false,61972⟩]⟩,
   ⟨.face 4,[⟨880,5130,6,false,false,61972⟩]⟩,
   ⟨.face 6,[⟨881,5131,6,false,false,61972⟩]⟩,
   ⟨.face 8,[⟨882,5132,0,true,true,49⟩,⟨883,5133,6,false,false,61972⟩]⟩,
   ⟨.face 10,[⟨884,5134,6,false,false,61972⟩]⟩,
   ⟨.face 12,[⟨885,5135,6,false,false,61972⟩]⟩,
   ⟨.face 37,[⟨886,5138,0,true,true,217⟩]⟩,
   ⟨.face 41,[⟨887,5141,6,false,false,61972⟩]⟩,
   ⟨.face 42,[⟨888,5144,6,false,false,61972⟩]⟩,
   ⟨.face 43,[⟨889,5147,0,true,true,253⟩]⟩]

theorem match205 : passed cols frame189 groups205 = true := by decide +kernel

theorem cover205 : Covers (List.range' 877 13) :=
  (batch columns_checked frame189_checked match205).transport (by decide +kernel)

def frame190 : Frame :=
  ⟨![4,6,7,8,11],
   fun i b => (if b then ![⟨62277,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62474,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨62526,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61996,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62538,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨61995,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame190_checked : validFrame frame190 = true := by decide +kernel

def groups206 : List Group :=
  [⟨.face 37,[⟨890,5148,6,false,false,61996⟩]⟩,
   ⟨.face 53,[⟨891,5151,3,true,true,322⟩]⟩]

theorem match206 : passed cols frame190 groups206 = true := by decide +kernel

theorem cover206 : Covers (List.range' 890 2) :=
  (batch columns_checked frame190_checked match206).transport (by decide +kernel)

def frame191 : Frame :=
  ⟨![4,6,7,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62505,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62539,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62000,![0,1,2,3,4,5]⟩]
        else ![⟨62278,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62527,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨61999,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame191_checked : validFrame frame191 = true := by decide +kernel

def groups207 : List Group :=
  [⟨.face 41,[⟨892,5152,6,true,true,61999⟩]⟩]

theorem match207 : passed cols frame191 groups207 = true := by decide +kernel

theorem cover207 : Covers (List.range' 892 1) :=
  (batch columns_checked frame191_checked match207).transport (by decide +kernel)

def frame192 : Frame :=
  ⟨![4,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62533,![0,2,3,4,5,1]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62011,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62016,![0,1,2,3,4,5]⟩]
        else ![⟨1,id⟩,⟨0,id⟩,⟨62482,![1,2,3,4,5,0]⟩,⟨62512,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62012,![0,1,2,3,5,4]⟩,⟨0,id⟩,⟨62015,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame192_checked : validFrame frame192 = true := by decide +kernel

def groups208 : List Group :=
  [⟨.face 42,[⟨893,5155,0,false,false,253⟩]⟩]

theorem match208 : passed cols frame192 groups208 = true := by decide +kernel

theorem cover208 : Covers (List.range' 893 1) :=
  (batch columns_checked frame192_checked match208).transport (by decide +kernel)

def frame193 : Frame :=
  ⟨![5,6,7,8,10],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62542,![0,1,2,3,4,5]⟩,⟨62026,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨62484,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62025,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame193_checked : validFrame frame193 = true := by decide +kernel

def groups209 : List Group :=
  [⟨.face 7,[⟨894,5156,3,false,false,46⟩]⟩]

theorem match209 : passed cols frame193 groups209 = true := by decide +kernel

theorem cover209 : Covers (List.range' 894 1) :=
  (batch columns_checked frame193_checked match209).transport (by decide +kernel)

def frame194 : Frame :=
  ⟨![5,6,7,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨62486,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62542,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62034,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62517,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62543,![0,1,2,4,5,3]⟩,⟨0,id⟩,⟨0,id⟩,⟨62033,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame194_checked : validFrame frame194 = true := by decide +kernel

def groups210 : List Group :=
  [⟨.face 3,[⟨895,5160,3,false,false,512742⟩]⟩,
   ⟨.face 54,[⟨896,5165,6,true,true,62033⟩]⟩]

theorem match210 : passed cols frame194 groups210 = true := by decide +kernel

theorem cover210 : Covers (List.range' 895 2) :=
  (batch columns_checked frame194_checked match210).transport (by decide +kernel)

def frame195 : Frame :=
  ⟨![5,7,8,9,10],
   fun i b => (if b then ![⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62532,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62544,![0,1,2,3,4,5]⟩,⟨62046,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62409,![1,2,3,4,5,0]⟩,⟨62487,![1,2,3,4,5,0]⟩,⟨62520,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62045,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame195_checked : validFrame frame195 = true := by decide +kernel

def groups211 : List Group :=
  [⟨.face 63,[⟨897,5168,0,true,true,373⟩]⟩]

theorem match211 : passed cols frame195 groups211 = true := by decide +kernel

theorem cover211 : Covers (List.range' 897 1) :=
  (batch columns_checked frame195_checked match211).transport (by decide +kernel)

def frame196 : Frame :=
  ⟨![6,7,8,9,11],
   fun i b => (if b then ![⟨0,id⟩,⟨0,id⟩,⟨61761,![1,2,3,4,5,0]⟩,⟨61917,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62058,![0,1,2,3,4,5]⟩]
        else ![⟨62291,![1,2,3,4,5,0]⟩,⟨62415,![1,2,3,4,5,0]⟩,⟨61762,![1,2,3,4,5,0]⟩,⟨61918,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62541,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62057,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame196_checked : validFrame frame196 = true := by decide +kernel

def groups212 : List Group :=
  [⟨.face 43,[⟨898,5170,2,false,false,521398⟩]⟩,
   ⟨.face 59,[⟨899,5173,6,false,false,62058⟩]⟩]

theorem match212 : passed cols frame196 groups212 = true := by decide +kernel

theorem cover212 : Covers (List.range' 898 2) :=
  (batch columns_checked frame196_checked match212).transport (by decide +kernel)

def frame197 : Frame :=
  ⟨![6,7,8,10,11],
   fun i b => (if b then ![⟨0,id⟩,⟨62416,![1,2,3,4,5,0]⟩,⟨61765,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62060,![0,1,2,3,4,5]⟩]
        else ![⟨62292,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61766,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨62538,![1,2,3,4,5,0]⟩,⟨62542,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62059,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame197_checked : validFrame frame197 = true := by decide +kernel

def groups213 : List Group :=
  [⟨.face 38,[⟨900,5178,6,true,true,62059⟩]⟩,
   ⟨.face 39,[⟨901,5181,3,true,false,622⟩,⟨902,5182,6,true,true,62059⟩]⟩,
   ⟨.face 54,[⟨903,5185,6,true,true,62059⟩]⟩]

theorem match213 : passed cols frame197 groups213 = true := by decide +kernel

theorem cover213 : Covers (List.range' 900 4) :=
  (batch columns_checked frame197_checked match213).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover181, ``cover182, ``cover183, ``cover184, ``cover185, ``cover186, ``cover187, ``cover188, ``cover190, ``cover192, ``cover193, ``cover194, ``cover195, ``cover196, ``cover197, ``cover198, ``cover199, ``cover200, ``cover201, ``cover202, ``cover203, ``cover204, ``cover205, ``cover206, ``cover207, ``cover208, ``cover209, ``cover210, ``cover211, ``cover212, ``cover213] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890
namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

def frame198 : Frame :=
  ⟨![6,7,9,10,11],
   fun i b => (if b then ![⟨62293,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨62539,![1,2,3,4,5,0]⟩,⟨62543,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62062,![0,1,2,3,4,5]⟩]
        else ![⟨0,id⟩,⟨62417,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62525,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62061,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame198_checked : validFrame frame198 = true := by decide +kernel

def groups214 : List Group :=
  [⟨.face 43,[⟨904,5188,2,false,true,645⟩,⟨905,5189,6,false,false,62062⟩]⟩,
   ⟨.face 58,[⟨906,5193,6,false,false,62062⟩]⟩]

theorem match214 : passed cols frame198 groups214 = true := by decide +kernel

theorem cover214 : Covers (List.range' 904 3) :=
  (batch columns_checked frame198_checked match214).transport (by decide +kernel)

def frame199 : Frame :=
  ⟨![6,8,9,10,11],
   fun i b => (if b then ![⟨61101,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨61777,![1,2,3,4,5,0]⟩,⟨61931,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨62035,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62064,![0,1,2,3,4,5]⟩]
        else ![⟨61102,![1,2,3,4,5,0]⟩,⟨1,id⟩,⟨61778,![1,2,3,4,5,0]⟩,⟨61932,![1,2,3,4,5,0]⟩,⟨62540,![1,2,3,4,5,0]⟩,⟨62036,![1,2,3,4,5,0]⟩,⟨0,id⟩,⟨1,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨0,id⟩,⟨62063,![0,1,2,3,4,5]⟩] : Fin 13 → MinorLinks.Link) i⟩

theorem frame199_checked : validFrame frame199 = true := by decide +kernel

def groups215 : List Group :=
  [⟨.face 57,[⟨907,5196,6,true,true,62063⟩]⟩]

theorem match215 : passed cols frame199 groups215 = true := by decide +kernel

theorem cover215 : Covers (List.range' 907 1) :=
  (batch columns_checked frame199_checked match215).transport (by decide +kernel)

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``cover214, ``cover215] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section SumComplete890
-- Generated by generate.py. Indices are zero-based. Core positions are one-based.
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumOrder890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPilot890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumStress890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked890_00
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumPacked890_01

namespace Maths.SixSpeciesClassification.Hybrid.SumBatch890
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
  cover216

theorem ordered_covered : Covers ordered :=
  (Covers.append (Covers.append (Covers.append packet0_covered packet1_covered) (Covers.append packet2_covered (Covers.append packet3_covered packet4_covered))) (Covers.append (Covers.append packet5_covered packet6_covered) (Covers.append packet7_covered (Covers.append packet8_covered packet9_covered))))

theorem complete : Covers (List.range 910) :=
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
end Maths.SixSpeciesClassification.Hybrid.SumBatch890

-- cert36 section MultiArith890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.LastThreeArithmetic
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.WallGroups890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.SumComplete890

/-! Interpret the four determinant blocks of the point 890 multi-face portfolio core.
The graph and later auxiliary variables remain separate obligations.
The product suffix here ends at the last incidence row. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
open Maths.Counterexample TraceBlocks LastThree.Masks
open MinorDictionary890 (key table)
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walls_equal : walls = WallGroup890.rows.map WallClauses.Row.clause := by
  decide +kernel

theorem wall_block {B : Interaction} {r : State} {v : Nat → Prop}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits key B)
    (bound : MinorLinks.Binds table v B r) (active : WallClauses.Active v B r) :
    All v walls := by
  rw [walls_equal]
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact WallGroup890.rows_sound diag fit bound active w hw

theorem products_equal : columns ++ incidence = ProductTrace890.suffix := by decide +kernel

theorem arithmetic_sound : Core.Arithmetic key table
    (cramer ++ (walls ++ (columns ++ incidence))) := by
  intro B r a w diag fit pp _ e
  let base := Core.primary B r a w
  have low : Trace414.Low base B r := Core.primary_low
  have active : WallClauses.Active base B r := Core.primary_allowed e
  obtain ⟨prod,bound⟩ := MinorProducts890.bindings base B r
  have low' : Trace414.Low (MinorProducts890.truth base B r) B r := by
    intro n lo hi
    exact (MinorProducts890.lower base B r n (by omega)).trans (low n lo hi)
  refine ⟨MinorProducts890.truth base B r,MinorProducts890.lower base B r,bound,
    Core.all_append (cramer_sound bound low')
      (Core.all_append (wall_block diag fit bound (MinorProducts890.active active)) ?_)⟩
  rw [products_equal]
  exact ProductTrace890.sound prod
    (SumBatch890.all SumBatch890.complete diag fit pp low)

open Lean Elab Command in
run_cmd do
  for decl in #[``walls_equal,``wall_block,``products_equal,``arithmetic_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section MultiEnd890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiTrace890
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiArith890

/-! Supply the simultaneous arithmetic interpretation. -/
namespace Maths.SixSpeciesClassification.Hybrid.MultiTrace890
open TraceBlocks (Clauses All join)
open LastThree.Masks
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem required : WallInput.Required (0x763c98420,0x440c10400) :=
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
end Maths.SixSpeciesClassification.Hybrid.MultiTrace890

-- cert36 section Point890Section
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.Portfolio890Keys
-- cert36 dependency Maths.SixSpeciesClassification.Hybrid.MultiEnd890

/-! Qualitative permanence for all 16 signed applications of point 890.
No hypothesis about any other classification case is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Point890Section
open Maths.Counterexample CondensedFacetTransport
open Points (Key)
open Portfolio890Keys
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

theorem resolved : Extra.Resolves keys :=
  resolved_of_required MultiTrace890.required

theorem end_to_end (A : Interaction)
    (member : ∃ k ∈ keys, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,h⟩ := member
  exact (HKS.common_relabel_iff σ A).mp (resolved k hk _ h)

theorem sixteen :
    keys.length = 16 ∧ keys.Nodup ∧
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
      (fun _ _ => Or.inr rfl) cycles MultiTrace890.required _ h)

open Lean Elab Command in
run_cmd do
  for decl in #[``resolved, ``end_to_end, ``sixteen, ``cohort_resolved, ``cohort_end_to_end, ``host_end_to_end] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Point890Section

import Maths.SixSpeciesClassification.Hybrid.CBSelection

/-! Occupied rows can be used by more than one comparison. Each
predicate asks only for the coordinates read in its scalar proof.
In particular no sign information on unoccupied masks is required. -/

namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Joint60Support (Species)
open Joint60Support.Species
open ExtraBE (Parameters rate Fits)
open CondensedReturns (Record)
open ProfileAUVWMixtures (Mask resident)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false

variable {c : Chart} {p : Parameters} {t : ℝ} {w : Mask → ℝ}
  {x : Mask → Pop} {P : Mask → Fin 6 → Prop} {s : Mask}

namespace Reads

theorem res (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (hi : i ≠ B) (a : c.lives s i = true) : Fits (x s i) (rate p (x s) i) .resident :=
  ⟨(h.live hs i a).1,(unchanged p t (x s) hi).symm.trans (h.live hs i a).2⟩

theorem low (h : Reads c p t w x P) (hs : s ∈ c.rows) (i : Species)
    (hi : i ≠ B) (a : c.weak s i = true) : rate p (x s) i ≤ 0 := by
  rw [← unchanged p t _ hi]
  exact h.weak hs i a

theorem resB (h : Reads c p t w x P) (hs : s ∈ c.rows)
    (a : c.lives s B = true) (z : c.lives s C = false) :
    Fits (x s B) (rate p (x s) B) .resident :=
  ⟨(h.live hs B a).1,(withoutC p t (h.zero hs C z)).symm.trans (h.live hs B a).2⟩

theorem weakB (h : Reads c p t w x P) (hs : s ∈ c.rows)
    (a : c.lives s B = false) (l : c.weak s B = true) (z : c.lives s C = false) :
    Fits (x s B) (rate p (x s) B) .weak := by
  refine ⟨h.zero hs B a,?_⟩
  rw [← withoutC p t (h.zero hs C z)]
  exact h.weak hs B l

end Reads

namespace Chart

def xRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s A = true ∧ c.lives s B = false ∧ c.lives s C = true ∧
   c.lives s D = false ∧ c.weak s D = true ∧ c.lives s E = true ∧ c.lives s F = true)

def zRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s A = false ∧ c.lives s B = false ∧ c.lives s C = true ∧
   c.lives s D = true ∧ c.lives s E = true ∧ c.lives s F = true)

def tRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s B = true ∧ c.up s D = true ∧ c.weak s A = true ∧ c.weak s C = true ∧
   c.weak s E = true ∧ (c.lives s C = false ∨ c.lives s A = false))

def testX (c : Chart) : Bool :=
  (c.rows.any c.xRow) && (c.rows.any fun s => c.zRow s && c.weak s B) && c.rows.any c.tRow

def pRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s B = true ∧ c.lives s C = false ∧ c.weak s C = true)

def lRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s B = false ∧ c.lives s C = true ∧ c.lives s E = false ∧
   c.weak s E = true ∧ c.lives s F = true)

def kRow (c : Chart) (l s : Mask) : Bool := decide
  (c.lives s B = false ∧ c.weak s B = true ∧ c.lives s C = false ∧
   c.lives s E = true ∧ c.lives s F = true ∧
     (c.lives s A = false ∨ (c.lives s A = true ∧ c.weak l A = true)))

def testDF (c : Chart) : Bool :=
  (c.rows.any c.pRow) && c.rows.any (fun l => c.lRow l && c.rows.any (c.kRow l))

def yRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s A = false ∧ c.lives s B = true ∧ c.lives s C = false ∧
   c.weak s C = true ∧ c.weak s D = true ∧ c.weak s E = true ∧ c.lives s F = true)

def wRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s A = true ∧ c.lives s C = false ∧ c.weak s D = true ∧ c.lives s F = true ∧
   ((c.lives s B = false ∧ c.weak s B = true) ∨ (c.lives s B = true ∧ c.lives s D = false)))

def aceRow (c : Chart) (s : Mask) : Bool := decide
  (c.lives s A = true ∧ c.lives s B = false ∧ c.lives s C = true ∧
   c.lives s D = false ∧ c.lives s F = false)

def testPair (c : Chart) : Bool :=
  (c.rows.any fun s => c.zRow s && c.weak s A) &&
    c.rows.any (fun s => c.yRow s &&
      ((c.rows.any c.wRow) || (!c.lives s D && c.rows.any c.aceRow)))

end Chart

namespace Reads

theorem excludeX (h : Reads c p t w x P) (ok : c.testX = true) : False := by
  obtain ⟨xz,ty⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨xx,zz⟩ := Bool.and_eq_true_iff.mp xz
  obtain ⟨a,ha,xa⟩ := List.any_eq_true.mp xx
  obtain ⟨b,hb,tb⟩ := List.any_eq_true.mp ty
  obtain ⟨d,hd,zd⟩ := List.any_eq_true.mp zz
  obtain ⟨z,lossB⟩ := Bool.and_eq_true_iff.mp zd
  obtain ⟨aa,ab,ac,ad,ad',ae,af⟩ := of_decide_eq_true xa
  obtain ⟨bb,bd,ba,bc,be,alt⟩ := of_decide_eq_true tb
  obtain ⟨da,db,dc,dd,de,df⟩ := of_decide_eq_true z
  have q : XZ p t (x a) (x d) :=
    ⟨h.res ha A (by decide) aa,h.zero ha B ab,h.res ha C (by decide) ac,
     ⟨h.zero ha D ad,h.low ha D (by decide) ad'⟩,
     (h.res ha E (by decide) ae).2,(h.res ha F (by decide) af).2,
     h.zero hd A da,⟨h.zero hd B db,h.weak hd B lossB⟩,
     h.res hd C (by decide) dc,h.res hd D (by decide) dd,h.res hd E (by decide) de,
     (h.res hd F (by decide) df).2⟩
  have rise := h.up hb D bd
  rw [unchanged p t _ (by decide : D ≠ B)] at rise
  refine xtz q (y := x b) ⟨h.low hb A (by decide) ba,h.live hb B bb,
    h.low hb C (by decide) bc,rise,h.low hb E (by decide) be,?_⟩
    h.law.tn h.law.e_zero h.law.o_zero
  cases cz : c.lives b C with
  | false => exact .inl (h.zero hb C cz)
  | true =>
    refine .inr ⟨(h.res hb C (by decide) cz).2,h.zero hb A (alt.resolve_left (by simp [cz])),?_⟩
    cases ez : c.lives b E with
    | false => exact .inl (h.zero hb E ez)
    | true => exact .inr (h.res hb E (by decide) ez).2

theorem excludeDF (h : Reads c p t w x P) (ok : c.testDF = true) : False := by
  obtain ⟨pa,lb⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,ha,pr⟩ := List.any_eq_true.mp pa
  obtain ⟨b,hb,lr⟩ := List.any_eq_true.mp lb
  obtain ⟨l,k⟩ := Bool.and_eq_true_iff.mp lr
  obtain ⟨d,hd,kr⟩ := List.any_eq_true.mp k
  obtain ⟨ab,ac,ac'⟩ := of_decide_eq_true pr
  obtain ⟨bb,bc,be,be',bf⟩ := of_decide_eq_true l
  obtain ⟨db,db',dc,de,df,alt⟩ := of_decide_eq_true kr
  refine common_df (p := p) (x := x a) (y := x b) (z := x d)
    ⟨h.resB ha ab ac,⟨h.zero ha C ac,h.low ha C (by decide) ac'⟩,h.nn ha E,
     h.nn hb A,h.zero hb B bb,h.res hb C (by decide) bc,
     ⟨h.zero hb E be,h.low hb E (by decide) be'⟩,(h.res hb F (by decide) bf).2,
     h.weakB hd db db' dc,h.zero hd C dc,h.res hd E (by decide) de,
     (h.res hd F (by decide) df).2,?_⟩
  rcases alt with z | ⟨da,ba⟩
  · exact .inl (h.zero hd A z)
  exact .inr ⟨(h.res hd A (by decide) da).2,h.low hb A (by decide) ba⟩

theorem excludePair (h : Reads c p t w x P) (ok : c.testPair = true) : False := by
  obtain ⟨zr,yr⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨d,hd,zd⟩ := List.any_eq_true.mp zr
  obtain ⟨b,hb,yb⟩ := List.any_eq_true.mp yr
  obtain ⟨z,da'⟩ := Bool.and_eq_true_iff.mp zd
  obtain ⟨y,alt⟩ := Bool.and_eq_true_iff.mp yb
  obtain ⟨da,db,dc,dd,de,df⟩ := of_decide_eq_true z
  obtain ⟨ba,bb,bc,bc',bd,be,bf⟩ := of_decide_eq_true y
  have q : ExtraBE.Isolated.Pair p (x b) (x d) :=
    ⟨h.zero hb A ba,h.resB hb bb bc,⟨h.zero hb C bc,h.low hb C (by decide) bc'⟩,
     h.low hb D (by decide) bd,h.low hb E (by decide) be,
     ⟨h.zero hd A da,h.low hd A (by decide) da'⟩,h.zero hd B db,
     h.res hd C (by decide) dc,h.res hd D (by decide) dd,h.res hd E (by decide) de⟩
  rcases Bool.or_eq_true_iff.mp alt with wx | ax
  · obtain ⟨a,ha,wa⟩ := List.any_eq_true.mp wx
    obtain ⟨aa,ac,ad,af,branch⟩ := of_decide_eq_true wa
    refine q.withW (x a) (h.nn hb D) (h.res hb F (by decide) bf)
      (h.res hd F (by decide) df) (h.res ha A (by decide) aa) ?_
      (h.zero ha C ac) (h.low ha D (by decide) ad) (h.res ha F (by decide) af)
    rcases branch with ⟨ab,ab'⟩ | ⟨ab,ad'⟩
    · exact .inl (h.weakB ha ab ab' ac)
    exact .inr ⟨h.resB ha ab ac,h.zero ha D ad'⟩
  obtain ⟨bd',ar⟩ := Bool.and_eq_true_iff.mp ax
  obtain ⟨a,ha,ace⟩ := List.any_eq_true.mp ar
  obtain ⟨aa,ab,ac,ad,af⟩ := of_decide_eq_true ace
  exact q.withACE (x a) (h.res ha A (by decide) aa) (h.zero ha B ab)
    (h.res ha C (by decide) ac) (h.zero ha D ad) (h.zero ha F af)
    (h.nn hb F) (h.nn hd F) (.inr (h.zero hb D (by simpa using bd')))

end Reads

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Reads.res, ``Reads.low, ``Reads.resB, ``Reads.weakB, ``Reads.excludeX, ``Reads.excludeDF, ``Reads.excludePair] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB

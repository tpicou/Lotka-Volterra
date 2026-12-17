import Maths.SixSpeciesClassification.Hybrid.ExtraBEFaces
import Maths.SixSpeciesClassification.Hybrid.ExtraBEIsolated

/-! Read isolated three-support witnesses in original mask coordinates.
Flags can certify any subset of the true positive and nonpositive
growth entries. Only absent entries on occupied masks are consulted. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE.Witness
open Maths.Counterexample CondensedReturns
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open CondensedFacetRules (pattern)
open Joint60Support (Species)
open Joint60Support.Species
open Raw (Point index key)
open ExtraBE.Faces (pop read_normalized)

set_option maxHeartbeats 6000000

abbrev Flags := Mask → Fin 6 → Bool

def present (pt : Point) (s : Mask) (i : Species) : Bool :=
  resident s (index pt i)

/-- Resident growth is zero. An absent cell needs a low flag. -/
def nonpositive (pt : Point) (s : Mask) (i : Species) (low : Flags) : Bool :=
  present pt s i || low s (index pt i)

def pairCheck (pt : Point) (y z : Mask) (low : Flags) : Bool :=
  decide (
    present pt y A = false ∧ present pt y B = true ∧
    present pt y C = false ∧ low y (index pt C) = true ∧
    nonpositive pt y D low = true ∧ nonpositive pt y E low = true ∧
    present pt y F = true ∧
    present pt z A = false ∧ low z (index pt A) = true ∧
    present pt z B = false ∧ present pt z C = true ∧
    present pt z D = true ∧ present pt z E = true ∧ present pt z F = true)

/-- An ACE witness requires no B flags at X or Z. Otherwise the two
B flags give the F comparisons. Either the F-to-E coefficient vanishes
at the given point or D is absent at Y. -/
def xCheck (pt : Point) (y z x : Mask) (high low : Flags) : Bool :=
  decide (
    present pt x A = true ∧ present pt x B = false ∧
    present pt x C = true ∧ present pt x D = false ∧
    (present pt x F = false ∨ (low x (index pt B) = true ∧ high z (index pt B) = true)) ∧
    (pattern (key pt).1 (key pt).2 (index pt E) (index pt F) = 0 ∨ present pt y D = false))

def wCheck (pt : Point) (w : Mask) (low : Flags) : Bool :=
  decide (
    present pt w A = true ∧
    ((present pt w B = false ∧ low w (index pt B) = true) ∨
      (present pt w B = true ∧ present pt w D = false)) ∧
    present pt w C = false ∧ nonpositive pt w D low = true ∧ present pt w F = true)

/-- The third mask is tested as either X or W. No sign or mass is
inferred by this finite test alone. -/
def check (pt : Point) (y z t : Mask) (high low : Mask → Fin 6 → Bool) : Bool :=
  pairCheck pt y z low && (xCheck pt y z t high low || wCheck pt t low)

noncomputable section

variable {pt : Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

abbrev HighSound (v : WeightedFaces σ Q r) (high : Flags) : Prop :=
  ∀ s, 0 < v.w s → ∀ i, resident s i = false → high s i = true → positive σ Q r s i

abbrev LowSound (v : WeightedFaces σ Q r) (low : Flags) : Prop :=
  ∀ s, 0 < v.w s → ∀ i, resident s i = false → low s i = true → ¬ positive σ Q r s i

abbrev EntryFits (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (r : State) (s : Mask) (i : Species) (a : Role) : Prop :=
  Fits (pop pt σ Q r s i) (rate (Raw.params h (r ∘ σ)) (pop pt σ Q r s) i) a

theorem read_resident (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {s : Mask} (hs : 0 < v.w s) (i : Species)
    (mem : present pt s i = true) : EntryFits h r s i .resident :=
  read_normalized h v s hs i .resident mem True.intro

theorem read_zero (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {s : Mask} (hs : 0 < v.w s) (i : Species)
    (miss : present pt s i = false) : pop pt σ Q r s i = 0 :=
  read_normalized h v s hs i .absent miss True.intro

theorem read_low (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {s : Mask} (hs : 0 < v.w s) (i : Species)
    (miss : present pt s i = false) {low : Flags} (lo : LowSound v low)
    (bit : low s (index pt i) = true) : EntryFits h r s i .weak :=
  read_normalized h v s hs i .weak miss (lo s hs (index pt i) miss bit)

theorem read_nonpositive (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {s : Mask} (hs : 0 < v.w s) (i : Species)
    {low : Flags} (lo : LowSound v low) (ok : nonpositive pt s i low = true) :
    0 ≤ pop pt σ Q r s i ∧ rate (Raw.params h (r ∘ σ)) (pop pt σ Q r s) i ≤ 0 := by
  by_cases mem : present pt s i = true
  · have hit := read_resident h v hs i mem
    exact ⟨hit.1.le, hit.2.le⟩
  · have miss := Bool.eq_false_iff.mpr mem
    have bit : low s (index pt i) = true := by simpa [nonpositive, miss] using ok
    have absent := read_low h v hs i miss lo bit
    exact ⟨absent.1.ge, absent.2⟩

/-- Common facts for Y, Z. The nonnegativity of D at Y and both
resident F equations are retained for the third-mask branches. -/
theorem decode_pair (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {y z : Mask} (hy : 0 < v.w y) (hz : 0 < v.w z)
    {low : Flags} (lo : LowSound v low) (ok : pairCheck pt y z low = true) :
    Isolated.Pair (Raw.params h (r ∘ σ)) (pop pt σ Q r y) (pop pt σ Q r z) ∧
    0 ≤ pop pt σ Q r y D ∧ EntryFits h r y F .resident ∧ EntryFits h r z F .resident ∧
    present pt z B = false := by
  unfold pairCheck at ok
  obtain ⟨ya,yb,yc,lc,yd,ye,yf,za,la,zb,zc,zd,ze,zf⟩ := of_decide_eq_true ok
  have d := read_nonpositive h v hy D lo yd
  refine ⟨?_,d.1,read_resident h v hy F yf,read_resident h v hz F zf,zb⟩
  exact ⟨read_zero h v hy A ya, read_resident h v hy B yb, read_low h v hy C yc lo lc,
    d.2, (read_nonpositive h v hy E lo ye).2, read_low h v hz A za lo la,
    read_zero h v hz B zb, read_resident h v hz C zc,
    read_resident h v hz D zd, read_resident h v hz E ze⟩

theorem with_x (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {y z x : Mask}
    (hy : 0 < v.w y) (hz : 0 < v.w z) (hx : 0 < v.w x)
    {high low : Flags} (hi : HighSound v high) (lo : LowSound v low)
    (pair : pairCheck pt y z low = true) (ok : xCheck pt y z x high low = true) : False := by
  obtain ⟨q,_,yf,zf,zb⟩ := decode_pair h v hy hz lo pair
  unfold xCheck at ok
  obtain ⟨a,b,c,d,compare,halt⟩ := of_decide_eq_true ok
  have xa := read_resident h v hx A a
  have xc := read_resident h v hx C c
  have xd := read_zero h v hx D d
  have stop : (Raw.params h (r ∘ σ)).u = 0 ∨ pop pt σ Q r y D = 0 :=
    Or.imp (Raw.u_zero h (r ∘ σ)) (read_zero h v hy D) halt
  rcases compare with missing | ⟨lowB,highB⟩
  · exact q.withACE (pop pt σ Q r x) xa (read_zero h v hx B b) xc xd
      (read_zero h v hx F missing) yf.1.le zf.1.le stop
  · have rise := read_normalized h v z hz B .up zb (hi z hz (index pt B) zb highB)
    exact q.withX (pop pt σ Q r x) xa (read_low h v hx B b lo lowB) xc xd rise.2 stop

theorem with_w (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) {y z w : Mask}
    (hy : 0 < v.w y) (hz : 0 < v.w z) (hw : 0 < v.w w)
    {low : Flags} (lo : LowSound v low)
    (pair : pairCheck pt y z low = true) (ok : wCheck pt w low = true) : False := by
  obtain ⟨q,yd,yf,zf,_⟩ := decode_pair h v hy hz lo pair
  unfold wCheck at ok
  obtain ⟨a,b,c,d,f⟩ := of_decide_eq_true ok
  refine q.withW (pop pt σ Q r w) yd yf zf (read_resident h v hw A a) ?_
    (read_zero h v hw C c) (read_nonpositive h v hw D lo d).2 (read_resident h v hw F f)
  rcases b with ⟨miss,bit⟩ | ⟨res,absD⟩
  · exact .inl (read_low h v hw B miss lo bit)
  · exact .inr ⟨read_resident h v hw B res, read_zero h v hw D absD⟩

/-- Three positive-weight supports passing the finite test contradict the
actual normalized equations. The flags are one-way implications, so the
caller may supply a low bit proved by compensation instead of a raw flag. -/
theorem excludes (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (y z t : Mask)
    (hy : 0 < v.w y) (hz : 0 < v.w z) (ht : 0 < v.w t)
    (high low : Mask → Fin 6 → Bool) (ok : check pt y z t high low = true)
    (hi : ∀ s, 0 < v.w s → ∀ i, resident s i = false → high s i = true → positive σ Q r s i)
    (lo : ∀ s, 0 < v.w s → ∀ i, resident s i = false → low s i = true → ¬ positive σ Q r s i) :
    False := by
  unfold check at ok
  obtain ⟨pair,third⟩ := Bool.and_eq_true_iff.mp ok
  rcases Bool.or_eq_true_iff.mp third with x | w
  · exact with_x h v hy hz ht hi lo pair x
  · exact with_w h v hy hz ht lo pair w

open Lean Elab Command in
run_cmd do
  for decl in #[``read_resident, ``read_zero, ``read_low, ``read_nonpositive, ``decode_pair, ``with_x, ``with_w, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraBE.Witness

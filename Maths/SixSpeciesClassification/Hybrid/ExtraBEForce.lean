import Maths.SixSpeciesClassification.Hybrid.ExtraBEWitness
import Maths.SixSpeciesClassification.Hybrid.ExtraBERecords

/-! In any compatible selection, either every record separately satisfies
the ten-row test, or one record contains every occupied support. In the
latter case three finite descent orders force the three witnesses. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraBE.Force
open Maths.Counterexample CondensedReturns
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes)
open Raw (Point key)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Six gain flags per support in support-major order. The three lists
are deletion orders, each from its own target outwards. The first list
also supplies the finite set on which the descent tests operate. -/
structure Witnesses where
  scope : Nat
  gains : Nat
  y : Mask
  z : Mask
  t : Mask
  ys : List Mask
  zs : List Mask
  ts : List Mask

def up (c : Witnesses) (s : Mask) : Nat := c.gains >>> (6*s.val)
def high (d : Record) (s : Mask) (i : Fin 6) : Bool := d.high.testBit (64*i.val+s.val)
def low (d : Record) (s : Mask) (i : Fin 6) : Bool := d.low.testBit (64*i.val+s.val)

/-- A record with a compatible neighbour of the same scope is also safe.
No assertion that the full return selection is a singleton is needed. -/
def isolated (d : Record) (rs : List Record) : Bool :=
  rs.all fun e => decide (d.high &&& e.low = 0 → e.high &&& d.low = 0 → d.scope = e.scope)

def labels (d : Record) (c : Witnesses) : Bool :=
  decide (∀ s : Mask, d.scope.testBit s.val = true →
    s ∈ c.ys ∧ ∀ i : Fin 6, resident s i = false →
      (if (up c s).testBit i.val then d.high else d.low).testBit (64*i.val+s.val) = true)

def passes (pt : Point) (d : Record) (c : Witnesses) : Bool :=
  decide (d.scope = c.scope ∧ labels d c = true ∧
    Joint60Cover.descending c.ys (up c) c.y c.ys = true ∧
    Joint60Cover.descending c.ys (up c) c.z c.zs = true ∧
    Joint60Cover.descending c.ys (up c) c.t c.ts = true ∧
    Witness.check pt c.y c.z c.t (high d) (low d) = true)

def checked (pt : Point) (rs : List Record) (cs : List Witnesses) : Bool :=
  (⟨key pt,rs⟩ : Entry).valid && rs.all fun d =>
    Records.check pt d || (isolated d rs && cs.any (passes pt d))

variable {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State} {pt : Point}

/-- The conflict test uses all words, including signs away from the scope.
Only at this step do we restrict back to the scope of a selected record. -/
theorem contained {rs ds : List Record} {d : Record}
    (valid : (⟨key pt,rs⟩ : Entry).valid = true)
    (sub : ds.Sublist rs) (mem : d ∈ ds) (single : isolated d rs = true)
    (agree : (combine ds).agrees (positive σ Q r)) (v : LocalMixture σ Q r (combine ds))
    (s : Mask) (mass : 0 < v.w s) : d.scope.testBit s.val = true := by
  obtain ⟨e,he,inside⟩ := (combine_scope ds s).mp (v.inside s mass)
  have pair := compatible_of_agree valid (sub.subset mem) (sub.subset he)
    (Joint60Cover.agrees_of_mem agree mem) (Joint60Cover.agrees_of_mem agree he)
  unfold isolated at single
  have same := of_decide_eq_true (List.all_eq_true.mp single e (sub.subset he)) pair.1 pair.2
  rw [same]
  exact inside

theorem describes {d : Record} {c : Witnesses}
    (v : WeightedFaces σ Q r) (inside : ∀ s, 0 < v.w s → d.scope.testBit s.val = true)
    (agree : d.agrees (positive σ Q r)) (ok : labels d c = true) :
    Joint60Cover.Describes v c.ys (up c) := by
  intro s hs
  unfold labels at ok
  have info := of_decide_eq_true ok s (inside s hs)
  refine ⟨info.1, ?_⟩
  intro i absent
  have flag := info.2 i absent
  split at flag
  · rename_i hi
    exact ⟨fun _ => hi,fun _ => (agree s i absent).1 flag⟩
  · rename_i lo
    exact ⟨fun gain => ((agree s i absent).2 flag gain).elim,fun bit => (lo bit).elim⟩

theorem short {d : Record} {c : Witnesses}
    (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (inside : ∀ s, 0 < v.w s → d.scope.testBit s.val = true)
    (agree : d.agrees (positive σ Q r)) (ok : passes pt d c = true) : False := by
  unfold passes at ok
  obtain ⟨_,flags,dy,dz,dt,test⟩ := of_decide_eq_true ok
  have law := describes v inside agree flags
  have hy := Joint60Cover.force v law c.y c.ys dy
  have hz := Joint60Cover.force v law c.z c.zs dz
  have ht := Joint60Cover.force v law c.t c.ts dt
  exact Witness.excludes h v c.y c.z c.t hy hz ht (high d) (low d) test
    (fun s _ i absent => (agree s i absent).1)
    (fun s _ i absent => (agree s i absent).2)

theorem excludes (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    {rs ds : List Record} {cs : List Witnesses} (ok : checked pt rs cs = true)
    (sub : ds.Sublist rs) (agree : (combine ds).agrees (positive σ Q r))
    (v : LocalMixture σ Q r (combine ds)) : False := by
  classical
  unfold checked at ok
  by_cases someBad : ∃ d ∈ ds, Records.check pt d ≠ true
  · obtain ⟨d,mem,bad⟩ := someBad
    obtain ⟨valid,all⟩ := Bool.and_eq_true_iff.mp ok
    have row := Bool.or_eq_true_iff.mp (List.all_eq_true.mp all d (sub.subset mem))
    obtain ⟨single,hit⟩ := Bool.and_eq_true_iff.mp (row.resolve_left bad)
    obtain ⟨c,_,test⟩ := List.any_eq_true.mp hit
    exact short h v.toWeightedFaces (contained (pt := pt) valid sub mem single agree v)
      (Joint60Cover.agrees_of_mem agree mem) test
  · refine Records.excludes (pt := pt) h ?_ agree v
    exact List.all_eq_true.mpr fun d mem => by
      by_contra bad
      exact someBad ⟨d,mem,bad⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``contained, ``describes, ``short, ``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.ExtraBE.Force

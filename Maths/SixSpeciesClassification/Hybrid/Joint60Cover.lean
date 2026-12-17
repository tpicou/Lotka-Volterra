import Maths.SixSpeciesClassification.Hybrid.Joint60XNZ
import Maths.SixSpeciesClassification.JointCriterion

/-! At each key, two raw literals select one of three tables. We do not
require maximal or closed lists. In the two small tables a descent argument
forces positive mass at X, N, Z separately. In the long table we use
Joint60Faces.excludes directly on the original weighted formal faces. -/
namespace Maths.SixSpeciesClassification.Hybrid.Joint60Cover
open Maths.Counterexample CondensedReturns
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes signed)
open Joint60Support (Species Row)
open Joint60Support.Species Joint60Support.Row
open Joint60Raw (key invaders)
open Joint60Faces (mask)
open Joint60XNZ (pop read_cell scalar)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

/-- Packed with species zero in the low 64 bits, in original record order. -/
def records (swap : Bool) : List Record :=
  if swap then
    [ ⟨0x1208000040400000,0xff0fffff0000bfcc0000ffcc00f300ff00ff00ff0d0c00000c0c000023032333333333335505555500000000,0xffffffff00400000ffff0000ffff0000ff0cff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
      ⟨0x1248000000000000,0xffffffff0000ffcc0000330000f300ff00ff00ff0d0c00000000000023333333000000005505555500000000,0xffffffff00000000ffff0000ffff0000ff0cff00ff00ff00f2f2f0faf3f3ffffdcccccccccccccccaaeaaaaaffffffff⟩,
      ⟨0x208120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
      ⟨0x8120010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
      ⟨0x8180010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
      ⟨0x81a0010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩,
      ⟨0x8580010400000,0xff3fffff0000efcc0000ffcc00f300ff00ff00ff0f0c05000f0c000033333333003333335515555500000000,0xffffffff00400000ffff1033ffff0033ff0cff00ff00ff00f0f2fafaf0f3ffffccccccccfcccccccaaeaaaaaffffffff⟩ ]
  else
    [ ⟨0x1408000020200000,0xff0fffff0000dfaa0000ffaa00f500ff00ff00ff0b0a00000202000033033333000000004505455515555555,0xffffffff00200000ffff0000ffff0000ff0aff00ff00ff00f4f4f0fcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
      ⟨0x1428000000000000,0xffffffff0000ffaa0000550000f500ff00ff00ff0b0a00000000000033033333000000004555555500000000,0xffffffff00000000ffff0000ffff0000ff0aff00ff00ff00f4f4f0fcf5f5ffffccecccccffffffffbaaaaaaaaaaaaaaa⟩,
      ⟨0x408140010200000,0xff5fffff0000efaa0000ffaa00f500ff00ff00ff0f0a03000302000033133333000000005555555500555555,0xffffffff00200000ffff1055ffff0055ff0aff00ff00ff00f0f4fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
      ⟨0x8140010200000,0xff5fffff0000efaa0000ffaa00f500ff00ff00ff0f0a03000302000033133333000000005555555500555555,0xffffffff00200000ffff1055ffff0055ff0aff00ff00ff00f0f4fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
      ⟨0x8180010200000,0xff5fffff0000efaa0000ffaa00f500ff00ff00ff0f0a03000302000033133333000000005555555500555555,0xffffffff00200000ffff1055ffff0055ff0aff00ff00ff00f0f4fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
      ⟨0x81c0010200000,0xff5fffff0000efaa0000ffaa00f500ff00ff00ff0f0a03000302000033133333000000005555555500555555,0xffffffff00200000ffff1055ffff0055ff0aff00ff00ff00f0f4fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩,
      ⟨0x8380010200000,0xff5fffff0000efaa0000ffaa00f500ff00ff00ff0f0a03000302000033133333000000005555555500555555,0xffffffff00200000ffff1055ffff0055ff0aff00ff00ff00f0f4fcfcf0f5ffffccecccccffffffffaaaaaaaabaaaaaaa⟩ ]

def entry (swap : Bool) : Entry := ⟨key swap, records swap⟩

theorem valid (swap : Bool) : (entry swap).valid = true := by
  cases swap <;> decide +kernel

def x (swap present : Bool) : Mask :=
  if present then (if swap then 54 else 53) else mask swap U

def y (swap : Bool) : Mask := if swap then 30 else 29

def supports (swap joint present : Bool) : List Mask :=
  if joint then
    [mask swap U, mask swap V, mask swap R, mask swap S, mask swap L,
      mask swap M, mask swap W, mask swap N]
  else [x swap present, 51, mask swap N, 60] ++ (if present then [] else [y swap])

def gains (swap joint present : Bool) (s : Mask) : Nat :=
  if joint then
    if s = mask swap U then invaders swap U else
    if s = mask swap V then invaders swap V else
    if s = mask swap R then invaders swap R else
    if s = mask swap S then invaders swap S else
    if s = mask swap L then invaders swap L else
    if s = mask swap M then invaders swap M else
    if s = mask swap W then invaders swap W else invaders swap N
  else
    if s = x swap present then 8 else
    if s = 51 then 4 else
    if s = mask swap N then (if swap then 2 else 1) else
    if s = 60 then (if swap then 1 else 2) else 32

/-- C at N selects the eight-support table. Otherwise F at U selects T
instead of U. The agreement hypothesis rules out the opposite bit. -/
def test (swap joint present : Bool) : Bool :=
  (records swap).all fun d => decide (
    (if joint then d.low else d.high).testBit (64*2+(mask swap N).val) ≠ true →
    (if present then d.low else d.high).testBit (64*5+(mask swap U).val) ≠ true →
    ∀ s : Mask, d.scope.testBit s.val = true →
      s ∈ supports swap joint present ∧
      ∀ i : Fin 6, resident s i = false →
        (if (gains swap joint present s).testBit i.val then d.high else d.low).testBit
          (64*i.val+s.val) = true)

theorem checked (swap joint present : Bool) : test swap joint present = true := by
  cases swap <;> cases joint <;> cases present <;> decide +kernel

theorem agrees_of_mem {ds : List Record} {d : Record} {P : Mask → Fin 6 → Prop}
    (agree : (combine ds).agrees P) (mem : d ∈ ds) : d.agrees P := by
  induction ds with
  | nil => simp at mem
  | cons h t ih =>
    have split (s i) (absent : resident s i = false) := agree s i absent
    simp only [combine, Nat.testBit_or, Bool.or_eq_true] at split
    rcases List.mem_cons.mp mem with rfl | later
    · intro s i ha
      exact ⟨fun hi => (split s i ha).1 (.inl hi), fun lo => (split s i ha).2 (.inl lo)⟩
    · apply ih _ later
      intro s i ha
      exact ⟨fun hi => (split s i ha).1 (.inr hi), fun lo => (split s i ha).2 (.inr lo)⟩

theorem opposite {d : Record} {P : Mask → Fin 6 → Prop}
    (agree : d.agrees P) (s : Mask) (i : Fin 6) (absent : resident s i = false)
    (b : Bool) (tag : P s i ↔ b = true) :
    (if b then d.low else d.high).testBit (64*i.val+s.val) ≠ true := by
  cases b
  · exact fun hi => Bool.false_ne_true (tag.mp ((agree s i absent).1 hi))
  · exact fun lo => (agree s i absent).2 lo (tag.mpr rfl)

variable {swap : Bool} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State}

def Describes (v : WeightedFaces σ Q r) (xs : List Mask) (up : Mask → Nat) : Prop :=
  ∀ s, 0 < v.w s → s ∈ xs ∧ ∀ i, resident s i = false →
    (positive σ Q r s i ↔ (up s).testBit i.val = true)

theorem describe {ds : List Record} (sub : ds.Sublist (records swap))
    (agree : (combine ds).agrees (positive σ Q r))
    (v : LocalMixture σ Q r (combine ds)) (joint present : Bool)
    (hn : positive σ Q r (mask swap N) 2 ↔ joint = true)
    (hu : positive σ Q r (mask swap U) 5 ↔ present = true) :
    Describes v.toWeightedFaces (supports swap joint present) (gains swap joint present) := by
  intro s hs
  obtain ⟨d,hd,scope⟩ := (combine_scope ds s).mp (v.inside s hs)
  have a := agrees_of_mem agree hd
  have fact := of_decide_eq_true (List.all_eq_true.mp (checked swap joint present) d (sub.subset hd))
  have info := fact
    (opposite a (mask swap N) 2 (by cases swap <;> decide +kernel) joint hn)
    (opposite a (mask swap U) 5 (by cases swap <;> decide +kernel) present hu) s scope
  refine ⟨info.1, ?_⟩
  intro i absent
  have flag := info.2 i absent
  split at flag
  · rename_i hi
    exact ⟨fun _ => hi, fun _ => (a s i absent).1 flag⟩
  · rename_i lo
    exact ⟨fun gain => ((a s i absent).2 flag gain).elim, fun bit => (lo bit).elim⟩

theorem joint_excluded (h : Realizes (key swap).1 (key swap).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (present : Bool)
    (law : Describes v (supports swap true present) (gains swap true present)) : False := by
  apply Joint60Faces.excludes h v
  · intro s hs
    have mem := (law s hs).1
    change s ∈ [mask swap U, mask swap V, mask swap R, mask swap S, mask swap L,
      mask swap M, mask swap W, mask swap N] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e | e | e | e | e | e | e | e
    · exact ⟨U,e.symm⟩
    · exact ⟨V,e.symm⟩
    · exact ⟨R,e.symm⟩
    · exact ⟨S,e.symm⟩
    · exact ⟨L,e.symm⟩
    · exact ⟨M,e.symm⟩
    · exact ⟨W,e.symm⟩
    · exact ⟨N,e.symm⟩
  · intro j hj i hi
    have eq : gains swap true present (mask swap j) = invaders swap j := by
      cases swap <;> cases j <;> cases present <;> decide +kernel
    rw [← eq]
    exact (law _ hj).2 i hi

/-- At every occupied support other than the target, a marked positive
species can be compensated only at an earlier support in the given order. -/
def descending (xs : List Mask) (up : Mask → Nat) (target : Mask)
    (order : List Mask) : Bool :=
  xs.all fun s => decide (s ≠ target → ∃ i : Fin 6,
    resident s i = false ∧ (up s).testBit i.val = true ∧
    ∀ t ∈ xs, resident t i = false → (up t).testBit i.val ≠ true →
      order.idxOf t < order.idxOf s)

theorem force {xs : List Mask} {up : Mask → Nat} (v : WeightedFaces σ Q r)
    (law : Describes v xs up) (target : Mask) (order : List Mask)
    (pass : descending xs up target order = true) : 0 < v.w target := by
  classical
  obtain ⟨u,hu⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
    (by rw [v.mass]; exact zero_lt_one)
  let occupied := Finset.univ.filter fun t => 0 < v.w t
  have nonempty : occupied.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  obtain ⟨s,hs,minimal⟩ := Finset.exists_min_image occupied (fun t => order.idxOf t) nonempty
  have pos := (Finset.mem_filter.mp hs).2
  by_cases done : s = target
  · exact done ▸ pos
  have step := of_decide_eq_true (List.all_eq_true.mp pass s (law s pos).1)
  obtain ⟨i,absent,gain,earlier⟩ := step done
  obtain ⟨t,ht,loss⟩ := v.compensate s pos i (((law s pos).2 i absent).mpr gain)
  have ht' : resident t i = false := Bool.eq_false_iff.mpr fun yes =>
    loss.ne (v.resident_zero t ht i yes)
  have weak : (up t).testBit i.val ≠ true := fun bit =>
    (not_lt_of_ge loss.le) (((law t ht).2 i ht').mpr bit)
  exact (not_lt_of_ge (minimal t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))
    (earlier t (law t ht).1 ht' weak)).elim

theorem short_excluded (h : Realizes (key swap).1 (key swap).2 (relabel σ Q))
    (v : WeightedFaces σ Q r) (present : Bool)
    (law : Describes v (supports swap false present) (gains swap false present)) : False := by
  have mx := force v law (x swap present)
    [x swap present, y swap, 60, mask swap N, 51]
    (by cases swap <;> cases present <;> decide +kernel)
  have mn := force v law (mask swap N)
    [mask swap N, 51, x swap present, y swap, 60]
    (by cases swap <;> cases present <;> decide +kernel)
  have mz := force v law 60
    [60, mask swap N, 51, x swap present, y swap]
    (by cases swap <;> cases present <;> decide +kernel)
  have atX := read_cell h v _ mx _ (law _ mx).2
  have atN := read_cell h v _ mn _ (law _ mn).2
  have atZ := read_cell h v _ mz _ (law _ mz).2
  exact scalar (Joint60Raw.params h (r ∘ σ)) (pop swap σ Q r (x swap present))
    (pop swap σ Q r (mask swap N)) (pop swap σ Q r 60)
    (atX A .resident (by cases swap <;> cases present <;> decide +kernel))
    (atX B .weak (by cases swap <;> cases present <;> decide +kernel))
    (atX C .resident (by cases swap <;> cases present <;> decide +kernel))
    (atX D .up (by cases swap <;> cases present <;> decide +kernel))
    (atN A .up (by cases swap <;> cases present <;> decide +kernel))
    (atN B .resident (by cases swap <;> cases present <;> decide +kernel))
    (atN C .weak (by cases swap <;> cases present <;> decide +kernel))
    (atN D .resident (by cases swap <;> cases present <;> decide +kernel))
    (atN E .resident (by cases swap <;> cases present <;> decide +kernel))
    (atZ A .weak (by cases swap <;> cases present <;> decide +kernel))
    (atZ B .up (by cases swap <;> cases present <;> decide +kernel))
    (atZ C .resident (by cases swap <;> cases present <;> decide +kernel))
    (atZ D .resident (by cases swap <;> cases present <;> decide +kernel))
    (atZ E .resident (by cases swap <;> cases present <;> decide +kernel))

theorem excludes (h : Realizes (key swap).1 (key swap).2 (relabel σ Q))
    {ds : List Record} (sub : ds.Sublist (records swap))
    (agree : (combine ds).agrees (positive σ Q r))
    (v : LocalMixture σ Q r (combine ds)) : False := by
  classical
  let present := decide (positive σ Q r (mask swap U) 5)
  let joint := decide (positive σ Q r (mask swap N) 2)
  have law := describe sub agree v joint present
    (decide_eq_true_iff.symm) (decide_eq_true_iff.symm)
  cases eq : joint with
  | false =>
    rw [eq] at law
    exact short_excluded h v.toWeightedFaces present law
  | true =>
    rw [eq] at law
    exact joint_excluded h v.toWeightedFaces present law

/-- The only remaining hypotheses are the facet and return refutations
for these exact keys and these exact records. -/
theorem permanent (swap : Bool)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid (key swap).1 (key swap).2 v)
    (returns : Refuted (key swap).1 (key swap).2 (records swap))
    (Q : Interaction) (matchesQ : Realizes (key swap).1 (key swap).2 Q) :
    Maths.LotkaVolterra.QualitativelyPermanent Q := by
  refine qualitative_of_joint_exclusion (entry swap) facet ?_ returns (valid swap) ?_ Q matchesQ
  · cases swap <;> decide +kernel
  intro B r q signs _ _ _ ds _ sub _ _ agree v _
  exact excludes (swap := swap) (σ := Equiv.refl _) signs sub agree v

open Lean Elab Command in
run_cmd do
  for decl in #[``valid, ``checked, ``agrees_of_mem, ``opposite, ``describe, ``joint_excluded, ``force, ``short_excluded, ``excludes, ``permanent] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Joint60Cover

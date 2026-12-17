import Maths.SixSpeciesClassification.MomentDomains
import Maths.SixSpeciesClassification.CondensedGroupForcing
import Mathlib.Data.List.Sublists

/-! Enumerate joint records and compensated positive supports for both
occupation laws. No maximality or separation of the records is assumed. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Support
open ProfileAUVWMixtures (Mask resident)

/-- Choose an arbitrary sublist of records. An additional record may be
prepended when both full sign words are compatible with the retained ones. -/
def join (d t : Record) : Record :=
  ⟨d.scope ||| t.scope, d.high ||| t.high, d.low ||| t.low⟩

def unions : List Record → List Record
  | [] => [⟨0,0,0⟩]
  | d :: ds =>
    let rest := unions ds
    rest ++ (rest.filter fun t =>
      (d.high &&& t.low == 0) && (t.high &&& d.low == 0)).map (join d)

private theorem compatible_union {d : Record} {ts : List Record}
    (good : ∀ t ∈ ts, Compatible d t) : Compatible d (CondensedReturns.combine ts) := by
  induction ts with
  | nil => simp [Compatible, CondensedReturns.combine]
  | cons t ts ih =>
    have a := good t List.mem_cons_self
    have b := ih fun s h => good s (List.mem_cons_of_mem _ h)
    simp only [Compatible, CondensedReturns.combine, Nat.and_or_distrib_left, Nat.and_or_distrib_right]
    rw [a.1,a.2,b.1,b.2]
    exact ⟨rfl,rfl⟩

/-- The empty choice is included. In particular a compatible proper
sublist cannot be overlooked even if more records could be added. -/
theorem mem_unions {ds es : List Record} (sub : ds.Sublist es)
    (pairs : ∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) : CondensedReturns.combine ds ∈ unions es := by
  induction sub with
  | slnil => exact List.mem_cons_self
  | cons a _ ih =>
    rw [unions]
    exact List.mem_append_left _ (ih pairs)
  | cons_cons a _ ih =>
    have h := ih fun d hd t ht =>
      pairs d (List.mem_cons_of_mem _ hd) t (List.mem_cons_of_mem _ ht)
    have c := compatible_union fun t ht => pairs a List.mem_cons_self t (List.mem_cons_of_mem _ ht)
    rw [unions]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,?_⟩,rfl⟩)
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr c.1,beq_iff_eq.mpr c.2⟩

/-- If some face omits a species, at least one occupied face must omit it
without a marked gain. This follows by compensation whenever any omitted
face has a marked gain. -/
def viable (d : Record) (ss : List Mask) : Bool :=
  !ss.isEmpty && (List.finRange 6).all fun i =>
    ss.all (fun s => resident s i) ||
      ss.any fun s => !resident s i && !marked d.high s i

theorem viable_of_possible {d : Record} {ss : List Mask} (p : Possible d ss) :
    viable d ss = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · cases ss with
    | nil => exact (p.1 rfl).elim
    | cons _ _ => rfl
  intro i _
  apply Bool.or_eq_true_iff.mpr
  by_cases h : ∀ s ∈ ss, resident s i = true
  · exact Or.inl (List.all_eq_true.mpr h)
  push Not at h
  obtain ⟨s,hs,off⟩ := h
  have off' : resident s i = false := by simpa using off
  right
  apply List.any_eq_true.mpr
  cases ht : marked d.high s i with
  | false => exact ⟨s,hs,by simp [off',ht]⟩
  | true =>
    obtain ⟨t,mem,absent,unmarked⟩ := p.2.2 s hs i off' ht
    exact ⟨t,mem,by simp [absent,unmarked]⟩

def families (d : Record) : List Nat :=
  let faces := (List.finRange 64).filter fun s => d.scope.testBit s.val
  (faces.sublists.filter (viable d)).map word

/-- Occupied faces are matched as a set. Input order and multiplicities
of an abstract witness do not affect the finite test. -/
theorem mem_families {d : Record} {ss : List Mask} (p : Possible d ss) :
    word ss ∈ families d := by
  let faces := (List.finRange 64).filter fun s => d.scope.testBit s.val
  let xs := faces.filter fun s => ss.contains s
  have eq (s : Mask) : s ∈ xs ↔ s ∈ ss := by
    have inc : s ∈ ss → s ∈ faces := fun h =>
      List.mem_filter.mpr ⟨List.mem_finRange _,p.2.1 s h⟩
    simp only [xs,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨inc h,h⟩⟩
  have poss : Possible d xs := by
    refine ⟨?_,fun s h => p.2.1 s ((eq s).mp h),?_⟩
    · obtain ⟨s,h⟩ := List.exists_mem_of_ne_nil ss p.1
      exact List.ne_nil_of_mem ((eq s).mpr h)
    · intro s hs i a b
      obtain ⟨t,m,r⟩ := p.2.2 s ((eq s).mp hs) i a b
      exact ⟨t,(eq t).mpr m,r⟩
  have same : word xs = word ss := by
    have bits (l : List Mask) (n : Nat) (h : 64 ≤ n) : (word l).testBit n = false := by
      induction l with
      | nil => exact Nat.zero_testBit _
      | cons t ts ih =>
        have ne : n ≠ t.val := ne_of_gt (lt_of_lt_of_le t.isLt h)
        simp [word,Nat.testBit_or,Ne.symm ne,ih]
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases h : n < 64
    · apply Bool.eq_iff_iff.mpr
      exact (bit_word xs ⟨n,h⟩).trans ((eq ⟨n,h⟩).trans (bit_word ss ⟨n,h⟩).symm)
    · rw [bits xs n (le_of_not_gt h),bits ss n (le_of_not_gt h)]
  exact List.mem_map.mpr ⟨xs,List.mem_filter.mpr
    ⟨List.mem_sublists.mpr List.filter_sublist,viable_of_possible poss⟩,same⟩

def usable (d : Record) (code : Nat) (f : Family) : Bool :=
  (f.zero == 0) && (word f.faces == code) &&
  ((f.high &&& residentBits) == 0) && ((f.low &&& residentBits) == 0) &&
  ((f.high &&& d.high) == f.high) && ((f.low &&& d.low) == f.low)

private theorem read_sign {a b : Nat} (off : a &&& residentBits = 0) (subset : a &&& b = a)
    (s : Mask) (i : Fin 6) (h : marked a s i = true) :
    resident s i = false ∧ marked b s i = true := by
  unfold marked at *
  have x := congrArg (fun w : Nat => w.testBit (64*i.val+s.val)) off
  have y := congrArg (fun w : Nat => w.testBit (64*i.val+s.val)) subset
  simp only [Nat.testBit_and,h,residentBits_spec,Nat.zero_testBit,Bool.true_and] at x y
  exact ⟨x,y⟩

theorem usable_sound {d : Record} {ss : List Mask} {f : Family}
    (h : usable d (word ss) f = true) : Matches d ss f := by
  simp only [usable,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨zero,eq⟩,ha⟩,la⟩,hb⟩,lb⟩ := h
  refine ⟨zero,?_,fun s _ i => ⟨read_sign ha hb s i,read_sign la lb s i⟩⟩
  intro s
  rw [← bit_word,← bit_word,eq]

def verified (D : Domain) (d : Record) : Bool :=
  let codes := families d
  D.candidates.any fun gs => codes.all fun k =>
    (gs.any (usable d k)) || D.certificates.any fun c => usable d k c.1

theorem verified_sound {D : Domain} {d : Record}
    (h : verified D d = true) : Covers D d := by
  obtain ⟨gs,mem,ok⟩ := List.any_eq_true.mp h
  refine ⟨gs,mem,?_⟩
  intro ss possible
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok _ (mem_families possible)) with a | a
  · obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp a
    exact Or.inl ⟨f,hf,usable_sound hit⟩
  · obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp a
    exact Or.inr ⟨c,hc,usable_sound hit⟩

def checked (D : Domain) (e : Entry) : Bool :=
  (D.batch.key == e.key) && (unions e.records).all (verified D)

/-- This conclusion is uniform over both occupation laws for a given
combined record. In particular one candidate list suffices for every anchor. -/
theorem all_covers {D : Domain} {e : Entry} (h : checked D e = true) :
    D.batch.key = e.key ∧ ∀ ds : List Record, ds.Sublist e.records →
      (∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) → Covers D (CondensedReturns.combine ds) := by
  obtain ⟨eq,all⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨eq_of_beq eq,fun _ sub pairs =>
    verified_sound (List.all_eq_true.mp all _ (mem_unions sub pairs))⟩

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Support

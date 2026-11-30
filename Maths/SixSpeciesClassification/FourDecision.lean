import Mathlib.Tactic.Eval

/-! Finite sequential-invasion certificates for four-species sign patterns. -/
namespace Maths.SixSpeciesClassification.FourDecision

abbrev Pattern := Nat → Nat → Int
private def vertices := [0,1,2,3]
private def supports := List.range 16
private def pairs := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def types : List (Int × Int) := [(0,0),(1,0),(0,1),(-1,0),(0,-1),(1,-1),(-1,1)]
private def contains (s i : Nat) : Bool := s.testBit i
private def add (s i : Nat) := s ||| (1 <<< i)
private def subset (s t : Nat) : Bool := (s &&& t) == s

def decode (code : Nat) : Pattern := fun i j =>
  if i == j then -1 else
    let position := pairs.idxOf (min i j,max i j)
    let pair := types[(code / 7^position) % 7]!
    if i < j then pair.1 else pair.2

/-- Four vertices permit at most two interior vertices on a simple path.
Callers exclude the two endpoints from the allowed interior set. -/
private def path (A : Pattern) (allowed src dst : Nat) (wanted : Int) : Bool :=
  A dst src == wanted || vertices.any fun i => contains allowed i &&
    (A i src * A dst i == wanted || vertices.any fun j =>
      contains allowed j && i != j && A i src * A j i * A dst j == wanted)

private def reaches (A : Pattern) (P S : Nat) : Bool :=
  let step (a : Nat) := vertices.foldl (fun mask i =>
    if contains S i && vertices.any (fun j => contains a j && A i j == 1)
    then add mask i else mask) a
  (step (step (step (S &&& P)))) == S

private def forced (A : Pattern) (P S i : Nat) : Bool :=
  (contains P i && vertices.all (fun j => !contains S j || A i j != -1)) ||
    vertices.all (fun j => j == i || contains S j || !path A S j i 1)

private def terminal (A : Pattern) (X : Nat) : Bool :=
  let rest := vertices.filter (fun i => !contains X i)
  match rest with
  | [i,j,k] => !((path A X i j (-1) && path A X j k (-1) && path A X k i (-1)) ||
      (path A X i k (-1) && path A X k j (-1) && path A X j i (-1)))
  | _ => rest.length ≤ 2

private def incompatible (i s j t : Nat) : Bool :=
  contains s j && contains t i && (s ^^^ (1 <<< j)) == (t ^^^ (1 <<< i))

/-- Search for blocking supports compatible with the two-by-two exclusion. -/
private def allBlocked : List (Nat × List Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | (i,cs) :: is, used => cs.any (fun s =>
      used.all (fun p => !incompatible i s p.1 p.2) && allBlocked is ((i,s)::used))

private def level (A : Pattern) (P : Nat) (possible : List Nat) (X : Nat)
    (future : Nat → Bool) : Bool :=
  terminal A X || !(allBlocked (vertices.filterMap (fun i =>
    if !contains X i && future (add X i) then
      some (i,possible.filter (fun s => subset X s && !contains s i && !forced A P s i))
    else none)) [])

def certified (code : Nat) : Bool :=
  let A := decode code
  supports.all fun P =>
    !reaches A P 15 ||
    let possible := supports.filter (fun S => S != 15 && reaches A P S)
    let last := fun X => terminal A X
    let middle := fun X => level A P possible X last
    level A P possible 0 middle

def templates : List Nat :=
  [88746,91147,110404,95613,91154,115648,96538,46803,99625,105113,95509,30682,
   47489,66697,46215,96636,46901,73998,45186,95607,82279,115893,82965,74047,
   107661,45235,78849,90469,95271,64058,71947,107325,112127,66508,96895,46817,
   114388,30696,66711,33440,46915,80529,74012,45200,78814,45543,79157,94641,
   49365,99786,90525,95327,78863,91211,79206,107290,114493,66522,61727,95672]

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem all_templates : templates.all certified = true := by decide +kernel


/-- Codes use the six unordered pairs in lexicographic order and seven pair
states, in the order 00, +0, 0+, -0, 0-, +-, -+. -/
abbrev Word := List (Fin 7)
private abbrev Box := List Nat

private def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, remaining => remaining.flatMap fun i =>
      (orders k (remaining.erase i)).map (i :: ·)

private def makeBox (test : Nat → Nat → Int → Int → Bool) : Box :=
  pairs.map fun p => (List.range 7).foldl (fun bits d =>
    let q := types[d]!
    if test p.1 p.2 q.1 q.2 then add bits d else bits) 0

private def templateBox (m : Nat) (order : List Nat) : Box :=
  makeBox fun i j a b =>
    (a == 0 || a == decode m order[i]! order[j]!) &&
    (b == 0 || b == decode m order[j]! order[i]!)

private def accepts : Box → Word → Bool
  | [], [] => true
  | b::bs, d::ds => b.testBit d.val && accepts bs ds
  | _, _ => false

/-- An excluded certificate specifies a signed directed cycle whose number
of negative edges differs from one. The matrix must contain every listed edge. -/
private def cycleBox (cycle : List Nat) (neg : Nat) : Box :=
  makeBox fun i j a b => (List.range cycle.length).all fun k =>
    let src := cycle[k]!
    let dst := cycle[(k+1)%cycle.length]!
    let sign : Int := if neg.testBit k then -1 else 1
    (!(src == j && dst == i) || a == sign) &&
    (!(src == i && dst == j) || b == sign)

private def badBoxes := [3,4].flatMap fun k =>
  ((orders k vertices).filter fun path => path.all (fun j => path.head! ≤ j)).flatMap fun path =>
    ((List.range (2^k)).filter fun neg =>
      ((List.range k).filter neg.testBit).length != 1).map (cycleBox path)

def Admissible (word : Word) : Prop := ∀ b ∈ badBoxes, accepts b word = false

def ExtendsTo (word : Word) (m : Nat) (order : List Nat) : Prop :=
  accepts (templateBox m order) word = true


private def joined (xs : List Nat) := xs.foldr Nat.lor 0

/-- The bit at the base-seven index of a word records membership in the box.
Different first digits occupy disjoint blocks of the same width. -/
private def boxBits : Box → Nat
  | [] => 1
  | b::bs =>
    let width := 7^bs.length
    let tail := boxBits bs &&& (2^width-1)
    joined ((List.range 7).map (fun d => if b.testBit d then tail <<< (d*width) else 0))

private def boxUnion (boxes : List Box) := joined (boxes.map boxBits)

private def index : Word → Nat
  | [] => 0
  | d :: w => d.val * 7^w.length + index w

private theorem index_lt (w : Word) : index w < 7^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    simp only [index,List.length_cons,Nat.pow_succ]
    have h := Nat.mul_le_mul_right (7^w.length) (show d.val+1 ≤ 7 from d.isLt)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega

private theorem joined_sound (xs : List Nat) (i : Nat) (h : (joined xs).testBit i = true) :
    ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [joined] at h
  | cons a xs ih =>
    change (a ||| joined xs).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a,List.mem_cons_self,h⟩
    · obtain ⟨x,hx,hj⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,hj⟩

private theorem bit_sound (b : Box) (w : Word) (hl : b.length = w.length)
    (h : (boxBits b).testBit (index w) = true) : accepts b w = true := by
  induction b generalizing w with
  | nil =>
    cases w <;> simp_all [accepts]
  | cons head tail ih =>
    cases w with
    | nil => simp at hl
    | cons d rest =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      obtain ⟨v,hv,hit⟩ := joined_sound _ _ h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      by_cases hqbit : head.testBit q
      · simp only [hqbit,ite_true,Nat.testBit_shiftLeft,Nat.testBit_and,
          Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at hit
        obtain ⟨lower,hbody,upper⟩ := hit
        rw [hl] at lower hbody upper
        let z := 7^rest.length
        have hpos : 0 < z := Nat.pow_pos (by decide)
        have hp : index rest < z := index_lt rest
        change q*z ≤ d.val*z+index rest at lower
        change d.val*z+index rest-q*z < z at upper
        have eq : q = d.val := by
          by_cases hne : q = d.val
          · exact hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have hm := Nat.mul_le_mul_right z (show q+1 ≤ d.val from hlt)
            rw [Nat.add_mul,Nat.one_mul] at hm
            omega
          · have hm := Nat.mul_le_mul_right z (show d.val+1 ≤ q from hlt)
            rw [Nat.add_mul,Nat.one_mul] at hm
            omega
        subst q
        simp only [index,Nat.add_sub_cancel_left] at hbody
        simp [accepts,hqbit,ih rest hl hbody]
      · simp [hqbit] at hit

private theorem boxUnion_sound {boxes : List Box} {w : Word}
    (lengths : ∀ b ∈ boxes, b.length = w.length)
    (h : (boxUnion boxes).testBit (index w) = true) :
    ∃ b ∈ boxes, accepts b w = true := by
  obtain ⟨v,hv,hit⟩ := joined_sound _ _ h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  exact ⟨b,hb,bit_sound b w (lengths b hb) hit⟩

private theorem template_length (m : Nat) (o : List Nat) : (templateBox m o).length = 6 := by
  simp [templateBox,makeBox,pairs]

private theorem cycle_length (c : List Nat) (n : Nat) : (cycleBox c n).length = 6 := by
  simp [cycleBox,makeBox,pairs]

private theorem bad_length : ∀ b ∈ badBoxes, b.length = 6 := by
  intro b hb
  rw [badBoxes] at hb
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hb
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hk
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
  exact cycle_length _ _

private def templateMask (m : Nat) := boxUnion ((orders 4 vertices).map (templateBox m))
private def fullMask := boxUnion badBoxes ||| joined (templates.map templateMask)


/- Each numeral supplied by eval% is a computational hint. The equality
identifying it with its actual coverage bitmap is proved in the kernel. -/
private abbrev Tile := (m : Nat) × {v : Nat // templateMask m = v}

macro "checked_tile " name:ident n:num : command =>
  `(command| private def $name : Tile :=
    ⟨$n, eval% (templateMask $n), by decide +kernel⟩)

checked_tile tile1 88746
checked_tile tile2 91147
checked_tile tile3 110404
checked_tile tile4 95613
checked_tile tile5 91154
checked_tile tile6 115648
checked_tile tile7 96538
checked_tile tile8 46803
checked_tile tile9 99625
checked_tile tile10 105113
checked_tile tile11 95509
checked_tile tile12 30682
checked_tile tile13 47489
checked_tile tile14 66697
checked_tile tile15 46215
checked_tile tile16 96636
checked_tile tile17 46901
checked_tile tile18 73998
checked_tile tile19 45186
checked_tile tile20 95607
checked_tile tile21 82279
checked_tile tile22 115893
checked_tile tile23 82965
checked_tile tile24 74047
checked_tile tile25 107661
checked_tile tile26 45235
checked_tile tile27 78849
checked_tile tile28 90469
checked_tile tile29 95271
checked_tile tile30 64058
checked_tile tile31 71947
checked_tile tile32 107325
checked_tile tile33 112127
checked_tile tile34 66508
checked_tile tile35 96895
checked_tile tile36 46817
checked_tile tile37 114388
checked_tile tile38 30696
checked_tile tile39 66711
checked_tile tile40 33440
checked_tile tile41 46915
checked_tile tile42 80529
checked_tile tile43 74012
checked_tile tile44 45200
checked_tile tile45 78814
checked_tile tile46 45543
checked_tile tile47 79157
checked_tile tile48 94641
checked_tile tile49 49365
checked_tile tile50 99786
checked_tile tile51 90525
checked_tile tile52 95327
checked_tile tile53 78863
checked_tile tile54 91211
checked_tile tile55 79206
checked_tile tile56 107290
checked_tile tile57 114493
checked_tile tile58 66522
checked_tile tile59 61727
checked_tile tile60 95672
private def tiles : List Tile := [
  tile1,tile2,tile3,tile4,tile5,tile6,tile7,tile8,tile9,tile10,
  tile11,tile12,tile13,tile14,tile15,tile16,tile17,tile18,tile19,tile20,
  tile21,tile22,tile23,tile24,tile25,tile26,tile27,tile28,tile29,tile30,
  tile31,tile32,tile33,tile34,tile35,tile36,tile37,tile38,tile39,tile40,
  tile41,tile42,tile43,tile44,tile45,tile46,tile47,tile48,tile49,tile50,
  tile51,tile52,tile53,tile54,tile55,tile56,tile57,tile58,tile59,tile60]

private def checkedBad : {v : Nat // boxUnion badBoxes = v} :=
  ⟨eval% (boxUnion badBoxes), by decide +kernel⟩

private theorem data_match : tiles.map Sigma.fst = templates := by decide +kernel

private theorem checked_cover : fullMask = 2^(7^6)-1 := by
  have e : templates.map templateMask = tiles.map (fun t => t.2.val) := by
    rw [← data_match,List.map_map]
    apply List.map_congr_left
    exact fun t _ => t.2.property
  unfold fullMask
  rw [e,checkedBad.property]
  decide +kernel

/-- A species permutation is an arrangement of all four distinct indices. -/
def IsOrdering (order : List Nat) : Prop := order ∈ orders 4 vertices

set_option exponentiation.threshold 117649

/-- Every admissible six-pair sign assignment has a certified superpattern
after simultaneous row and column permutation. -/
theorem four_pair_exhaustion (w : Word) (hw : w.length = 6) (h : Admissible w) :
    ∃ m ∈ templates, certified m = true ∧ ∃ o, IsOrdering o ∧ ExtendsTo w m o := by
  have hi : (fullMask).testBit (index w) = true := by
    rw [checked_cover,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,←hw]
    exact index_lt w
  rw [fullMask,Nat.testBit_or,Bool.or_eq_true] at hi
  rcases hi with bad | good
  · obtain ⟨b,hb,yes⟩ := boxUnion_sound (w := w) (boxes := badBoxes)
      (fun b hb => (bad_length b hb).trans hw.symm) bad
    exact False.elim (Bool.noConfusion ((h b hb).symm.trans yes))
  · obtain ⟨v,hv,hbit⟩ := joined_sound _ _ good
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
    have lens : ∀ b ∈ (orders 4 vertices).map (templateBox m), b.length = w.length := by
      intro b hb
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp hb
      exact (template_length _ _).trans hw.symm
    obtain ⟨b,hb,yes⟩ := boxUnion_sound lens hbit
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
    exact ⟨m,hm,(List.all_eq_true (p := certified) (l := templates)).mp all_templates m hm,
      o,ho,yes⟩


end Maths.SixSpeciesClassification.FourDecision

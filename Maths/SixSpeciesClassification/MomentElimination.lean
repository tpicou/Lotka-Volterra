import Maths.SixSpeciesClassification.ResidentCovariance

/-! Verified cancellation of a population coordinate in two signed zero
sums. Rows may be negated first. At every other coordinate, nonzero terms
must have the same sign. There is no comparison of unknown magnitudes. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination
open Maths.Counterexample
open ProfileACanonical (ArcSign RealizesSign)

abbrev Index := Fin 6 ⊕ Fin 6
abbrev Row := Index → ArcSign
abbrev Pattern := Fin 6 → Fin 6 → ArcSign

/-- Signs are exact. Each law may use its own coefficient magnitudes. -/
def Holds (a : Row) (z : Index → ℝ) : Prop :=
  ∃ x : Index → ℝ, (∀ i, RealizesSign (a i) (x i)) ∧ ∑ i, x i * z i = 0

def flip (s : ArcSign) : ArcSign := if s = 1 then 2 else if s = 2 then 1 else 0

private theorem flip_sign {s : ArcSign} {x : ℝ} (h : RealizesSign s x) :
    RealizesSign (flip s) (-x) := by
  fin_cases s
  · rw [h.1 rfl]
    norm_num [RealizesSign,flip]
  · have pos := h.2.1 rfl
    norm_num [RealizesSign,flip,pos]
  · have neg := h.2.2 rfl
    norm_num [RealizesSign,flip,neg]

theorem Holds.flip_row {a : Row} {z : Index → ℝ} (h : Holds a z) :
    Holds (fun i => flip (a i)) z := by
  obtain ⟨x,hx,hz⟩ := h
  refine ⟨fun i => -x i,fun i => flip_sign (hx i),?_⟩
  simp only [neg_mul,Finset.sum_neg_distrib,hz,neg_zero]

def combine (a b c : ArcSign) : Bool :=
  (a == 0 && b == c) || (b == 0 && a == c) || (a == c && b == c)

private theorem scale_sign {a : ArcSign} {x t : ℝ} (h : RealizesSign a x) (ht : 0 < t) :
    RealizesSign a (t*x) :=
  ⟨fun e => by rw [h.1 e,mul_zero], fun e => mul_pos ht (h.2.1 e),
    fun e => mul_neg_of_pos_of_neg ht (h.2.2 e)⟩

private theorem add_sign {a b c : ArcSign} {x y : ℝ} (h : combine a b c = true)
    (hx : RealizesSign a x) (hy : RealizesSign b y) : RealizesSign c (x+y) := by
  simp only [combine,Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq] at h
  rcases h with (⟨ha,hb⟩ | ⟨hb,ha⟩) | ⟨ha,hb⟩
  · rw [hx.1 ha,zero_add,← hb]
    exact hy
  · rw [hy.1 hb,add_zero,← ha]
    exact hx
  · subst a
    subst b
    exact ⟨fun e => by rw [hx.1 e,hy.1 e,zero_add],
      fun e => add_pos (hx.2.1 e) (hy.2.1 e),fun e => add_neg (hx.2.2 e) (hy.2.2 e)⟩

def merges (k : Fin 6) (a b c : Row) : Bool :=
  a (.inl k) == 1 && b (.inl k) == 2 && c (.inl k) == 0 &&
  (List.finRange 6).all fun j =>
    (j == k || combine (a (.inl j)) (b (.inl j)) (c (.inl j))) &&
    combine (a (.inr j)) (b (.inr j)) (c (.inr j))

/-- Multiply the first equation by the negative of the second pivot and
the second by the first pivot. Both multipliers are strictly positive. -/
theorem merges_sound {k : Fin 6} {a b c : Row} {z : Index → ℝ}
    (ok : merges k a b c = true) (ha : Holds a z) (hb : Holds b z) : Holds c z := by
  obtain ⟨x,hx,hxz⟩ := ha
  obtain ⟨y,hy,hyz⟩ := hb
  simp only [merges,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,
    List.mem_finRange,true_implies,Bool.or_eq_true] at ok
  have px := (hx (.inl k)).2.1 ok.1.1.1
  have py := neg_pos.mpr ((hy (.inl k)).2.2 ok.1.1.2)
  refine ⟨fun i => -y (.inl k) * x i + x (.inl k) * y i,?_,?_⟩
  · intro i
    cases i with
    | inl j =>
      rcases (ok.2 j).1 with eq | good
      · subst j
        change RealizesSign (c (.inl k))
          (-y (.inl k) * x (.inl k) + x (.inl k) * y (.inl k))
        rw [ok.1.2,neg_mul,mul_comm (y (.inl k)),neg_add_cancel]
        norm_num [RealizesSign]
      · exact add_sign good (scale_sign (hx _) py) (scale_sign (hy _) px)
    | inr j => exact add_sign (ok.2 j).2 (scale_sign (hx _) py) (scale_sign (hy _) px)
  · simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hxz,hyz,mul_zero,add_zero]

def original (p : Pattern) (i : Fin 6) : Row :=
  Sum.elim (p i) (fun j => if j = i then 2 else 0)

variable {p : Pattern} {B : Interaction} {u v : State}

theorem original_holds (signs : ∀ i j, RealizesSign (p i j) (B i j))
    (balance : ∀ i, v i = ∑ j, B i j * u j) (i : Fin 6) :
    Holds (original p i) (Sum.elim u v) := by
  refine ⟨Sum.elim (B i) (fun j => if j = i then -1 else 0),?_,?_⟩
  · intro j
    cases j with
    | inl j => exact signs i j
    | inr j =>
      by_cases h : j = i <;> norm_num [original,h,RealizesSign]
  · rw [Fintype.sum_sum_type]
    simp [ite_mul,balance i]

/-- Two bits per coefficient. The first six slots multiply population
coordinates and the next six multiply growth coordinates. -/
def unpack (code : Nat) : Row :=
  let read (i : Nat) : ArcSign := Fin.ofNat 3 ((code >>> (2*i)) % 4)
  Sum.elim (fun i => read i.val) (fun j => read (6+j.val))

inductive Rule where
  | source (i : Fin 6)
  | neg (r : Rule)
  | merge (k : Fin 6) (code : Nat) (left right : Rule)

def Rule.row (p : Pattern) : Rule → Row
  | .source i => original p i
  | .neg r => fun i => flip (r.row p i)
  | .merge _ code _ _ => unpack code

def Rule.valid (p : Pattern) : Rule → Bool
  | .source _ => true
  | .neg r => r.valid p
  | .merge k code l r => l.valid p && r.valid p && merges k (l.row p) (r.row p) (unpack code)

/-- Every accepted rule gives a signed zero sum on any vector (u,Bu).
The same proof works for centered observations and resident tilts. -/
theorem Rule.sound (r : Rule) (ok : r.valid p = true)
    (signs : ∀ i j, RealizesSign (p i j) (B i j))
    (balance : ∀ i, v i = ∑ j, B i j * u j) :
    Holds (r.row p) (Sum.elim u v) := by
  induction r with
  | source i => exact original_holds signs balance i
  | neg r ih => exact (ih ok).flip_row
  | merge k code l r hl hr =>
    simp only [valid,Bool.and_eq_true_iff] at ok
    exact merges_sound ok.2 (hl ok.1.1) (hr ok.1.2)

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination

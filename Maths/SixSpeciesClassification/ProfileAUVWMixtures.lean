import Maths.SixSpeciesClassification.ProfileAUVWSource35
import Maths.SixSpeciesClassification.ProfileAUVWSource39
import Maths.SixSpeciesClassification.ResidentMeanBridge

/-! Pool the displayed resident cells using their original masses. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWMixtures
open ProfileAUVWExclusion
noncomputable section

abbrev Mask := Fin 64
def resident (s : Mask) (i : Fin 6) : Bool := s.val.testBit i.val

structure Law (p : Parameters) where
  w : Mask → ℝ
  x : Mask → State
  nonneg : ∀ s, 0 ≤ w s
  present : ∀ s, 0 < w s → ∀ i, resident s i = true →
    0 < x s i ∧ growth p (x s) i = 0
  absent : ∀ s, 0 < w s → ∀ i, resident s i = false → x s i = 0

namespace Law
variable {p : Parameters} (L : Law p) (F : Finset Mask)

def mass := ∑ s ∈ F, L.w s
def mean : State := fun i => (∑ s ∈ F, L.w s * L.x s i) / L.mass F

theorem mass_nonneg : 0 ≤ L.mass F := Finset.sum_nonneg (fun s _ => L.nonneg s)

theorem coord_nonneg (i : Fin 6) : 0 ≤ L.mean F i := by
  apply div_nonneg _ (L.mass_nonneg F)
  apply Finset.sum_nonneg
  intro s _
  rcases (L.nonneg s).eq_or_lt with h | h
  · simp [← h]
  cases e : resident s i with
  | false => simp [L.absent s h i e]
  | true => exact (mul_pos h (L.present s h i e).1).le

theorem coord_zero (i : Fin 6) (allAbsent : ∀ s ∈ F, resident s i = false) :
    L.mean F i = 0 := by
  unfold mean
  rw [Finset.sum_eq_zero, zero_div]
  intro s hs
  rcases (L.nonneg s).eq_or_lt with h | h
  · simp [← h]
  · simp [L.absent s h i (allAbsent s hs)]

theorem coord_pos (hm : 0 < L.mass F) (i : Fin 6) (allPresent : ∀ s ∈ F, resident s i = true) :
    0 < L.mean F i := by
  apply div_pos _ hm
  have witness : ∃ j ∈ F, 0 < L.w j := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos hn)) hm
  obtain ⟨j,hj,hjpos⟩ := witness
  apply Finset.sum_pos' _ ⟨j,hj,mul_pos hjpos (L.present j hjpos i (allPresent j hj)).1⟩
  intro s hs
  rcases (L.nonneg s).eq_or_lt with h | h
  · simp [← h]
  · exact (mul_pos h (L.present s h i (allPresent s hs)).1).le

theorem weighted_growth (i : Fin 6) :
    L.mass F * growth p (L.mean F) i = ∑ s ∈ F, L.w s * growth p (L.x s) i := by
  rcases (L.mass_nonneg F).eq_or_lt with hz | hpos
  · rw [← hz,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro s hs
    have h := Finset.single_le_sum (fun j (_ : j ∈ F) => L.nonneg j) hs
    have he : L.w s = 0 := le_antisymm (h.trans hz.ge) (L.nonneg s)
    simp [he]
  · simp only [growth_eq_perCapita, mean, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul]; rfl
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← mul_assoc, mul_comm (L.w _) (matrix p i j), mul_assoc]
      rw [← Finset.mul_sum]
      field_simp [hpos.ne']

theorem resident_growth (hm : 0 < L.mass F) (i : Fin 6)
    (allPresent : ∀ s ∈ F, resident s i = true) : growth p (L.mean F) i = 0 := by
  apply (mul_eq_zero.mp _).resolve_left hm.ne'
  rw [L.weighted_growth]
  apply Finset.sum_eq_zero
  intro s hs
  rcases (L.nonneg s).eq_or_lt with h | h
  · simp [← h]
  · simp [(L.present s h i (allPresent s hs)).2]

end Law

inductive Route | pool | pair | source35 deriving DecidableEq

/-- The four blocks are source, face 27 (or optional 53), terminal, and face 57. -/
def blocks : Route → Fin 4 → Finset Mask
  | .pool => ![{7,15,23},{27},{44,45,46},{57}]
  | .pair => ![{23,39},{27},{44,45,46},{57}]
  | .source35 => ![{35},{53},{44,46},{57}]

def allowed (route : Route) := Finset.univ.biUnion (blocks route)

theorem grouped_rows {p : Parameters} (L : Law p) (route : Route)
    (support : ∀ s, 0 < L.w s → s ∈ allowed route)
    (sat : ∀ i, ∑ s, L.w s * growth p (L.x s) i ≤ 0) (i : Fin 6) :
    ∑ b, L.mass (blocks route b) * growth p (L.mean (blocks route b)) i ≤ 0 := by
  simp_rw [L.weighted_growth]
  have disj : ∀ a ∈ (Finset.univ : Finset (Fin 4)), ∀ b ∈ Finset.univ,
      a ≠ b → Disjoint (blocks route a) (blocks route b) := by cases route <;> decide
  rw [← Finset.sum_biUnion disj]
  apply le_trans _ (sat i)
  apply le_of_eq
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  have z := le_of_not_gt (fun h => hs (support s h))
  rw [le_antisymm z (L.nonneg s),zero_mul]

def Matches {p : Parameters} (L : Law p) (route : Route) : Prop :=
  (∀ s, 0 < L.w s → s ∈ allowed route) ∧
  (∀ b : Fin 4, (b ≠ 1 ∨ route ≠ .source35) → 0 < L.mass (blocks route b)) ∧
  (route = .pair → 0 < L.w 23)

private def standardData {p : Parameters} (L : Law p) (route : Route) (hr : route ≠ .source35)
    (hm : ∀ b, 0 < L.mass (blocks route b)) : Data p where
  S := L.mean (blocks route 0)
  B := L.mean (blocks route 1)
  C := L.mean (blocks route 2)
  D := L.mean (blocks route 3)
  S2 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  S3 := L.coord_nonneg _ _
  S4 := L.coord_nonneg _ _
  S5 := L.coord_nonneg _ _
  s0 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  s1 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  s2 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  B1 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  B3 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  B4 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  B2 := L.coord_zero _ _ (by cases route <;> first | contradiction | decide)
  B5 := L.coord_zero _ _ (by cases route <;> first | contradiction | decide)
  b0 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  b1 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  b3 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  b4 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  C0 := L.coord_nonneg _ _
  C1 := L.coord_nonneg _ _
  C3 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  C5 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  C4 := L.coord_zero _ _ (by cases route <;> first | contradiction | decide)
  c2 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  c3 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  c5 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  D4 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  D5 := L.coord_pos _ (hm _) _ (by cases route <;> first | contradiction | decide)
  D1 := L.coord_zero _ _ (by cases route <;> first | contradiction | decide)
  D2 := L.coord_zero _ _ (by cases route <;> first | contradiction | decide)
  d0 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  d3 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  d4 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)
  d5 := L.resident_growth _ (hm _) _ (by cases route <;> first | contradiction | decide)

theorem matches_excludes {p : Parameters} (hp : Positive p) (L : Law p) (route : Route)
    (hm : Matches L route) (sat : ∀ i, ∑ s, L.w s * growth p (L.x s) i ≤ 0) : False := by
  let m := fun b => L.mass (blocks route b)
  let z := fun b => L.mean (blocks route b)
  have rows (i : Fin 6) : m 0 * growth p (z 0) i + m 1 * growth p (z 1) i +
      m 2 * growth p (z 2) i + m 3 * growth p (z 3) i ≤ 0 := by
    simpa [Fin.sum_univ_succ, add_assoc, m, z] using grouped_rows L route hm.1 sat i
  have ha := hm.2.1 0 (Or.inl (by decide))
  have hc := hm.2.1 2 (Or.inl (by decide))
  have hd := hm.2.1 3 (Or.inl (by decide))
  cases route with
  | pool =>
    have pos := fun b => hm.2.1 b (Or.inr (by decide))
    exact no_saturated p hp (standardData L .pool (by decide) pos)
      (L.coord_zero _ _ (by decide)) _ _ _ _ ha (pos 1) hc hd rows
  | pair =>
    have pos := fun b => hm.2.1 b (Or.inr (by decide))
    have w := hm.2.2 rfl
    exact ProfileAUVWSource39.no_saturated_of_source23 p hp (standardData L .pair (by decide) pos)
      (L.coord_zero _ _ (by decide)) (L.x 23) (L.present 23 w 2 (by decide)).1
      (L.absent 23 w 3 (by decide)) (L.absent 23 w 5 (by decide))
      (L.present 23 w 2 (by decide)).2 _ _ _ _ ha (pos 1) hc hd rows
  | source35 =>
    refine ProfileAUVWSource35.no_saturated p hp (z 0) (z 2) (z 3) (z 1)
      ?_ ?_ ?_ (m 0) (m 2) (m 3) (m 1) ha hc hd (L.mass_nonneg _) ?_
      (fun i => by linarith only [rows i])
    all_goals dsimp only [z, m]
    all_goals try intro h
    all_goals constructor
    all_goals first
      | exact L.coord_zero _ _ (by decide)
      | exact L.coord_pos _ (by assumption) _ (by decide)
      | exact L.coord_nonneg _ _
      | exact L.resident_growth _ (by assumption) _ (by decide)

end
end Maths.SixSpeciesClassification.ProfileAUVWMixtures

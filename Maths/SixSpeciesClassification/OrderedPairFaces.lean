import Maths.SixSpeciesClassification.OrderedPairGrowth
import Maths.SixSpeciesClassification.CondensedGroupForcing

/-! Check the three comparisons against actual resident means. Each
peeling order is used with just the high signs of the chosen root. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.OrderedPair
open Maths.Counterexample ProfileAFormalFaces ResidentCovariance
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)
noncomputable section

structure Step where
  s : Mask
  order : List (Mask × Fin 6)

def Step.ok (x : Step) (d : Record) : Bool := forces d x.s x.order

private def weak (d : Record) (s : Mask) (i : Fin 6) :=
  resident s i || d.low.testBit (64*i.val+s.val)

private def gain (d : Record) (s : Mask) (i : Fin 6) :=
  !resident s i && d.high.testBit (64*i.val+s.val)

private def meanCheck (d : Record) (x y : Mask) : Bool :=
  (List.finRange 64).all fun s =>
    !d.scope.testBit s.val ||
      ((s == y || !resident s 1) &&
       (((s == x || !resident x 5) || resident s 2) || gain d s 2))

inductive Plan where
  | pair (x y : Step)
  | average (x y : Step)
  | triple (x y z : Step)

private def commonCheck (d : Record) (x y : Step) : Bool :=
  decide (x.ok d = true ∧ y.ok d = true ∧
    resident x.s 2 = false ∧ resident x.s 3 = false ∧ resident y.s 3 = false ∧
    weak d x.s 2 = true ∧ weak d x.s 5 = true ∧ resident y.s 5 = true)

def Plan.valid (d : Record) : Plan → Bool
  | .pair x y => commonCheck d x y && decide (
      resident x.s 1 = false ∧ resident y.s 1 = true ∧ resident y.s 2 = true ∧
      weak d x.s 1 = true)
  | .average x y => commonCheck d x y && decide (
      resident x.s 1 = false ∧ resident y.s 1 = true ∧ resident x.s 0 = true ∧ resident x.s 4 = true ∧
      gain d y.s 2 = true ∧ meanCheck d x.s y.s = true)
  | .triple x y z => commonCheck d x y && decide (
      z.ok d = true ∧ resident x.s 0 = true ∧ resident y.s 0 = false ∧
      resident z.s 0 = false ∧ resident y.s 2 = true ∧ resident z.s 2 = false ∧
      resident x.s 1 = true ∧ resident y.s 1 = true ∧ resident z.s 1 = true ∧
      resident z.s 3 = true ∧ resident z.s 4 = true ∧ weak d z.s 0 = true ∧
      gain d z.s 2 = true ∧ weak d y.s 3 = true ∧ weak d y.s 4 = true)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} {d : Record}

private def point (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (s : Mask) : State :=
  fun i => pop σ B r i s

private def avg (v : WeightedFaces σ B r) : State :=
  fun i => mean v (pop σ B r i)

private theorem rate_at (s : Mask) (i : Fin 6) :
    perCapita (relabel σ B) (r ∘ σ) (point σ B r s) i = rate σ B r i s :=
  congrArg (fun z : ℝ => r (σ i) + z) (Equiv.sum_comp σ
    (fun j => B (σ i) j * formalFace B r (cell ((encode σ).symm s)) j))

private theorem mean_rate (v : WeightedFaces σ B r) (i : Fin 6) :
    perCapita (relabel σ B) (r ∘ σ) (avg v) i ≤ 0 := by
  have eq : mean v (rate σ B r i) = perCapita (relabel σ B) (r ∘ σ) (avg v) i := by
    have h := center_rate v i 0
    simp only [center] at h
    rw [← rate_at] at h
    simp only [perCapita, relabel, point, Function.comp_apply,
      mul_sub, Finset.sum_sub_distrib] at h
    simp only [perCapita, relabel, avg, Function.comp_apply]
    linarith only [h]
  rw [← eq]
  exact v.saturated i

private theorem nil_at {s : Mask} {i : Fin 6} (h : resident s i = false) :
    point σ B r s i = 0 := absent s i h

variable (v : LocalMixture σ B r d) (agree : d.agrees (positive σ B r))
  {s : Mask} {i : Fin 6}

private theorem pos_at (hs : 0 < v.w s) (hi : resident s i = true) :
    0 < point σ B r s i :=
  v.physical s hs _ ((mem_display σ s i).mpr hi)

private theorem nonneg_at (hs : 0 < v.w s) (i : Fin 6) :
    0 ≤ point σ B r s i := by
  cases h : resident s i with
  | true => exact (pos_at v hs h).le
  | false => exact (nil_at h).ge

private theorem avg_nonneg (i : Fin 6) :
    0 ≤ avg v.toWeightedFaces i := by
  unfold avg mean
  apply Finset.sum_nonneg
  intro t _
  rcases (v.nonneg t).eq_or_lt with eq | ht
  · simp only [← eq,zero_mul,le_refl]
  exact mul_nonneg ht.le (nonneg_at v ht i)

private theorem zero_rate (hs : 0 < v.w s) (hi : resident s i = true) :
    perCapita (relabel σ B) (r ∘ σ) (point σ B r s) i = 0 := by
  rw [rate_at]
  exact v.resident_zero s hs i hi

include agree in
private theorem weak_rate (hs : 0 < v.w s) (hi : weak d s i = true) :
    perCapita (relabel σ B) (r ∘ σ) (point σ B r s) i ≤ 0 := by
  cases h : resident s i with
  | true => exact (zero_rate v hs h).le
  | false =>
    rw [rate_at]
    exact le_of_not_gt ((agree s i h).2 (by simpa [weak,h] using hi))

include agree in
private theorem gain_rate (hi : gain d s i = true) :
    0 < perCapita (relabel σ B) (r ∘ σ) (point σ B r s) i := by
  rw [rate_at]
  simp only [gain,Bool.and_eq_true,Bool.not_eq_true'] at hi
  exact (agree s i hi.1).1 hi.2

/-- Only the face y contains species 1. The distinct face x has positive
mass, so the mean abundance of that species falls strictly below y's. -/
private theorem first_abundance {x y : Mask} (hx : 0 < v.w x) (hy : 0 < v.w y)
    (hx1 : resident x 1 = false) (hy1 : resident y 1 = true)
    (test : meanCheck d x y = true) :
    avg v.toWeightedFaces 1 < point σ B r y 1 := by
  apply sub_pos.mp
  change 0 < center v.toWeightedFaces (pop σ B r 1) y
  rw [center_as_diff]
  have lower := pos_at v hy hy1
  refine Finset.sum_pos' ?_ ⟨x,Finset.mem_univ _,mul_pos hx (sub_pos.mpr
    (lt_of_eq_of_lt (nil_at hx1) lower))⟩
  intro t _
  rcases (v.nonneg t).eq_or_lt with eq | ht
  · simp only [← eq,zero_mul,le_refl]
  have check := List.all_eq_true.mp test t (List.mem_finRange t)
  have bit : d.scope.testBit t.val = true := v.inside t ht
  simp only [bit, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at check
  apply mul_nonneg ht.le
  rcases check.1 with rfl | off
  · exact sub_nonneg.mpr le_rfl
  exact sub_nonneg.mpr (le_of_eq_of_le (nil_at off) lower.le)

include agree in
/-- At x, species 5 is either absent or no more abundant than at any
other occupied face. In the second case use row 2 at each such face. -/
private theorem fifth_abundance (signs : Selected (relabel σ B)) {x y : Mask}
    (hx : 0 < v.w x) (hx2 : resident x 2 = false) (low : weak d x 2 = true)
    (test : meanCheck d x y = true) :
    point σ B r x 5 ≤ avg v.toWeightedFaces 5 := by
  apply sub_nonpos.mp
  change center v.toWeightedFaces (pop σ B r 5) x ≤ 0
  rw [center_as_diff]
  apply Finset.sum_nonpos
  intro t _
  rcases (v.nonneg t).eq_or_lt with eq | ht
  · simp only [← eq,zero_mul,le_refl]
  have check := List.all_eq_true.mp test t (List.mem_finRange t)
  have bit : d.scope.testBit t.val = true := v.inside t ht
  simp only [bit, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at check
  apply mul_nonpos_of_nonneg_of_nonpos ht.le
  apply sub_nonpos.mpr
  have h := weak_rate v agree hx low
  rcases check.2 with ((same | off) | present) | high
  · rw [same]
  · exact le_of_eq_of_le (nil_at off) (nonneg_at v ht 5)
  · have lt : point σ B r x 2 < point σ B r t 2 :=
      lt_of_eq_of_lt (nil_at hx2) (pos_at v ht present)
    exact (row2 signs lt.le (h.trans_eq (zero_rate v ht present).symm) (.inl lt)).le
  · have lt := lt_of_le_of_lt h (gain_rate agree high)
    exact (row2 signs (le_of_eq_of_le (nil_at hx2) (nonneg_at v ht 2)) lt.le (.inr lt)).le

include v agree in
/-- The contradiction holds for a single law, without selecting any
preferred endpoint. The order of coordinates is the catalogue order. -/
theorem Plan.excludes (p : Plan) (ok : p.valid d = true)
    (h : Selected (relabel σ B)) : False := by
  cases p with
  | pair x y =>
    simp only [Plan.valid,commonCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,b⟩ := ok
    obtain ⟨i,j,x2,x3,y3,xr2,xr5,y5⟩ := a
    obtain ⟨x1,y1,y2,xr1⟩ := b
    have hx := forced agree x.s x.order i v
    have hy := forced agree y.s y.order j v
    exact pair_conflict h
      (lt_of_eq_of_lt (nil_at x1) (pos_at v hy y1))
      (lt_of_eq_of_lt (nil_at x2) (pos_at v hy y2))
      ((nil_at x3).trans (nil_at y3).symm)
      ((weak_rate v agree hx xr1).trans_eq (zero_rate v hy y1).symm)
      ((weak_rate v agree hx xr2).trans_eq (zero_rate v hy y2).symm)
      ((weak_rate v agree hx xr5).trans_eq (zero_rate v hy y5).symm)
  | average x y =>
    simp only [Plan.valid,commonCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,b⟩ := ok
    obtain ⟨i,j,x2,x3,y3,xr2,xr5,y5⟩ := a
    obtain ⟨x1,y1,x0,x4,yr2,test⟩ := b
    have hx := forced agree x.s x.order i v
    have hy := forced agree y.s y.order j v
    exact mean_conflict h
      (first_abundance v hx hy x1 y1 test)
      (le_of_eq_of_le (nil_at x2) (nonneg_at v hy 2))
      (le_of_eq_of_le (nil_at x2) (avg_nonneg v 2))
      ((nil_at x3).trans (nil_at y3).symm)
      (le_of_eq_of_le (nil_at y3) (avg_nonneg v 3))
      (fifth_abundance v agree h hx x2 xr2 test)
      ((mean_rate v.toWeightedFaces 0).trans_eq (zero_rate v hx x0).symm)
      ((mean_rate v.toWeightedFaces 1).trans_eq (zero_rate v hy y1).symm)
      (lt_of_le_of_lt (weak_rate v agree hx xr2) (gain_rate agree yr2))
      ((mean_rate v.toWeightedFaces 4).trans_eq (zero_rate v hx x4).symm)
      ((weak_rate v agree hx xr5).trans_eq (zero_rate v hy y5).symm)
  | triple x y z =>
    simp only [Plan.valid,commonCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,b⟩ := ok
    obtain ⟨i,j,x2,x3,y3,xr2,xr5,y5⟩ := a
    obtain ⟨k,x0,y0,z0,y2,z2,x1,y1,z1,z3,z4,zr0,zr2,yr3,yr4⟩ := b
    have hx := forced agree x.s x.order i v
    have hy := forced agree y.s y.order j v
    have hz := forced agree z.s z.order k v
    exact triple_conflict h
      (lt_of_eq_of_lt (nil_at z0) (pos_at v hx x0))
      ((nil_at y0).trans (nil_at z0).symm)
      (lt_of_eq_of_lt (nil_at x2) (pos_at v hy y2))
      ((nil_at x2).trans (nil_at z2).symm)
      ((nil_at x3).trans (nil_at y3).symm)
      (le_of_eq_of_le (nil_at x3) (pos_at v hz z3).le)
      ((weak_rate v agree hz zr0).trans_eq (zero_rate v hx x0).symm)
      ((zero_rate v hy y1).trans (zero_rate v hx x1).symm)
      ((zero_rate v hx x1).trans (zero_rate v hz z1).symm)
      ((weak_rate v agree hx xr2).trans_eq (zero_rate v hy y2).symm)
      (lt_of_le_of_lt (weak_rate v agree hx xr2) (gain_rate agree zr2))
      ((weak_rate v agree hy yr3).trans_eq (zero_rate v hz z3).symm)
      ((weak_rate v agree hy yr4).trans_eq (zero_rate v hz z4).symm)
      ((weak_rate v agree hx xr5).trans_eq (zero_rate v hy y5).symm)

end
end Maths.SixSpeciesClassification.CondensedReturns.OrderedPair

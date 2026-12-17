import Maths.SixSpeciesClassification.CondensedTemplate
import Maths.SixSpeciesClassification.CondensedRealMatch
import Maths.SixSpeciesClassification.CondensedMonomial

/-! Direct cofactor comparisons for the four-gain certificate. Each
positive part is bounded separately, including crossings with no
positive monomial. The comparisons allow zero entry magnitudes. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.FourGain

def Tri (C : Fin 6 → Fin 6 → ℝ) (i j k : Fin 6) : Prop :=
  max (C i j) 0 * (max (C j k) 0 * max (C k i) 0) ≤ C i i * (C j j * C k k)

def Quad (C : Fin 6 → Fin 6 → ℝ) (i j k l : Fin 6) : Prop :=
  max (C i j) 0 * (max (C j k) 0 * (max (C k l) 0 * max (C l i) 0)) ≤
    C i i * (C j j * (C k k * C l l))

structure Direct (C : Fin 6 → Fin 6 → ℝ) : Prop where
  t0 : Tri C 0 1 2
  t1 : Tri C 1 2 3
  t2 : Tri C 2 3 0
  t3 : Tri C 3 0 1
  q : Quad C 0 1 2 3

def DirectBound (u : Template) : Prop :=
  ∀ A : Matrix (Fin 6) (Fin 6) ℝ, WeakSigns u.arcs u.neg A →
    Direct (fun i j => A.adjugate i j)

private theorem eval_nonnegative (x : Nat → ℝ) (hx : ∀ i, 0 ≤ x i) (p : Poly) :
    0 ≤ ev x p := by
  have hm (m : Mon) : 0 ≤ mon x m := by
    induction m with
    | nil => simp [mon]
    | cons i m ih =>
      change 0 ≤ x i * mon x m
      exact mul_nonneg (hx i) ih
  induction p with
  | nil => simp [ev]
  | cons m p ih =>
    change 0 ≤ mon x m + ev x p
    exact add_nonneg (hm m) ih

variable {x : Nat → ℝ} {C : Fin 6 → Fin 6 → ℝ} {i j k l : Fin 6}
    {b c d e f g h m : Poly}

theorem direct_tri (hx : ∀ i, 0 ≤ x i)
    (h₀ : C i j ≤ ev x b) (h₁ : C j k ≤ ev x c) (h₂ : C k i ≤ ev x d)
    (d₀ : C i i = ev x f) (d₁ : C j j = ev x g) (d₂ : C k k = ev x h)
    (bound : value x [b,c,d] ≤ value x [f,g,h]) : Tri C i j k := by
  have nn := eval_nonnegative x hx
  unfold Tri
  rw [d₀,d₁,d₂]
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at bound
  refine le_trans ?_ bound
  exact mul_le_mul (max_le h₀ (nn _))
    (mul_le_mul (max_le h₁ (nn _)) (max_le h₂ (nn _)) (le_max_right _ _) (nn _))
    (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (nn _)

theorem direct_quad (hx : ∀ i, 0 ≤ x i)
    (h₀ : C i j ≤ ev x b) (h₁ : C j k ≤ ev x c)
    (h₂ : C k l ≤ ev x d) (h₃ : C l i ≤ ev x e)
    (d₀ : C i i = ev x f) (d₁ : C j j = ev x g)
    (d₂ : C k k = ev x h) (d₃ : C l l = ev x m)
    (bound : value x [b,c,d,e] ≤ value x [f,g,h,m]) : Quad C i j k l := by
  have nn := eval_nonnegative x hx
  unfold Quad
  rw [d₀,d₁,d₂,d₃]
  simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at bound
  refine le_trans ?_ bound
  exact mul_le_mul (max_le h₀ (nn _))
    (mul_le_mul (max_le h₁ (nn _))
      (mul_le_mul (max_le h₂ (nn _)) (max_le h₃ (nn _)) (le_max_right _ _) (nn _))
      (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (nn _))
    (mul_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))) (nn _)

end Maths.SixSpeciesClassification.CondensedReturns.FourGain

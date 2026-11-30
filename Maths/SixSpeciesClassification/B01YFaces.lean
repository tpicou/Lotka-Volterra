import Maths.SixSpeciesClassification.B01PooledExclusion

/-! Faces of the B01 matrix with the inputs `x = M[5][4]` and `y = M[1][2]`.

With `a = m = p = 0` (the y-classes), species 1 enters only row 4. On a face where species
1 is resident and species 2 absent, moving coordinate 1 up by `y` gives the base face at
`i + h*y` and `p + x/c`. Faces without species 1 see `y` only in their row-1 entry. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

def growthXY (z : Parameters) (x y : ℝ) (s : State) : State :=
  fun i => growthX z x s i + if i = 1 then y*(s 2-1) else 0

structure FacePhysicalXY (z : Parameters) (x y : ℝ) (mask : ℕ) (s : State) : Prop where
  absent : ∀ i, ¬Present mask i → s i=0
  positive : ∀ i, Present mask i → 0<s i
  resident : ∀ i, Present mask i → growthXY z x y s i=0

def shiftI (z : Parameters) (δ : ℝ) : Parameters := { z with i := z.i+δ }

/-- Raise coordinate 1 by `y`. -/
def raise1 (s : State) (y : ℝ) : State := Function.update s 1 (s 1+y)

/-- The base parameters of a y-face with species 1 resident and species 2 absent. -/
noncomputable def zY (z : Parameters) (x y : ℝ) : Parameters := shiftP (shiftI z (z.h*y)) (x/z.c)

theorem growthXY_ne1 (z : Parameters) (x y : ℝ) (s : State) {i : Fin 6} (hi : i ≠ 1) :
    growthXY z x y s i = growthX z x s i := by
  simp [growthXY, hi]

theorem physicalX_of_no1 {z : Parameters} {x y : ℝ} {mask : ℕ} {s : State}
    (hs : FacePhysicalXY z x y mask s) (h1 : ¬Present mask 1) : FacePhysicalX z x mask s := by
  refine ⟨hs.absent, hs.positive, fun i hi => ?_⟩
  have : i ≠ 1 := by rintro rfl; exact h1 hi
  rw [← growthXY_ne1 z x y s this]; exact hs.resident i hi

theorem Base.zY {z : Parameters} (hz : Base z) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    Base (zY z x y) := by
  have hc := hz.c
  refine ⟨hz.a,hz.b,hz.c,hz.d,hz.e,hz.f,hz.g,hz.h,?_,hz.j,hz.k,hz.l,hz.m,hz.n,hz.t,?_⟩
  · show 0<z.i+z.h*y; have := hz.i; have := hz.h; positivity
  · show 0≤z.p+x/z.c; have := hz.p; positivity

/-- Transport of a y-face with species 1 resident and species 2 absent. -/
theorem growthXY_eq_zY (z : Parameters) (ha : z.a=0) (hm : z.m=0) (hp : z.p=0) (hc : z.c ≠ 0)
    (x y : ℝ) (s : State) (h2 : s 2=0) (h1 : growthXY z x y s 1=0) :
    growthXY z x y s = growth (zY z x y) (raise1 s y) := by
  have hr : s 1+y-1 = z.c*(s 4-1) := by
    simp [growthXY, growthX, growth, h2] at h1; linarith
  funext i
  fin_cases i <;> simp [growthXY, growthX, growth, zY, shiftP, shiftI, raise1, Function.update, ha, hm, hp, h2]
  · ring
  · linarith
  · rw [show x*(s 4-1) = x/z.c*(s 1+y-1) by rw [hr]; field_simp]; ring

theorem physical_zY {z : Parameters} (ha : z.a=0) (hm : z.m=0) (hp : z.p=0) (hc : z.c ≠ 0)
    {x y : ℝ} (hy : 0≤y) {mask : ℕ} {s : State} (hs : FacePhysicalXY z x y mask s)
    (h1 : Present mask 1) (h2 : ¬Present mask 2) :
    FacePhysical (zY z x y) mask (raise1 s y) := by
  have heq := growthXY_eq_zY z ha hm hp hc x y s (hs.absent 2 h2) (hs.resident 1 h1)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have : i ≠ 1 := by rintro rfl; exact hi h1
    simp [raise1, Function.update, this, hs.absent i hi]
  · by_cases h : i = 1
    · subst h; simp [raise1]; have := hs.positive 1 h1; linarith
    · simp [raise1, Function.update, h, hs.positive i hi]
  · rw [← heq]; exact hs.resident i hi

/-! Face 49 = {0,4,5} of the x-model. -/

theorem coordinate49_4 {z : Parameters} {x : ℝ} {s : State} (hs : FacePhysicalX z x 49 s) :
    s 4 = 1+z.h+z.i-z.j := by
  have h4 := hs.resident 4 (by decide)
  have z1 := hs.absent 1 (by decide); have z2 := hs.absent 2 (by decide); have z3 := hs.absent 3 (by decide)
  rw [growthX_ne5 z x s (by decide)] at h4
  simp [growth, z1, z2, z3] at h4; linarith

theorem coordinate49_5 {z : Parameters} {x : ℝ} {s : State} (hs : FacePhysicalX z x 49 s) :
    z.P*(s 5-1) = (z.k*z.n+x)*(z.h+z.i-z.j)-z.k*(z.a+z.t)-z.p-z.l := by
  have h0 := hs.resident 0 (by decide)
  have h5 := hs.resident 5 (by decide)
  have h4 := coordinate49_4 hs
  have z1 := hs.absent 1 (by decide); have z2 := hs.absent 2 (by decide); have z3 := hs.absent 3 (by decide)
  rw [growthX_ne5 z x s (by decide)] at h0
  rw [growthX_5] at h5
  simp [growth, z1, z2, z3] at h0 h5
  rw [h4] at h0 h5
  dsimp [P]
  linear_combination (-z.k)*h0 + (-1:ℝ)*h5

theorem growth49_2 {z : Parameters} {x : ℝ} {s : State} (hs : FacePhysicalX z x 49 s) :
    growthX z x s 2 = 1-z.m+z.d*(z.h+z.i-z.j)+z.e*(s 5-1) := by
  have h4 := coordinate49_4 hs
  have z1 := hs.absent 1 (by decide); have z2 := hs.absent 2 (by decide)
  rw [growthX_ne5 z x s (by decide)]
  simp [growth, z1, z2, h4]; ring

theorem growth49_3 {z : Parameters} {x : ℝ} {s : State} (hs : FacePhysicalX z x 49 s) :
    growthX z x s 3 = 1+z.f-z.g*(s 5-1) := by
  have z2 := hs.absent 2 (by decide); have z3 := hs.absent 3 (by decide)
  rw [growthX_ne5 z x s (by decide)]
  simp [growth, z2, z3]

end Maths.SixSpeciesClassification.B01Pooled

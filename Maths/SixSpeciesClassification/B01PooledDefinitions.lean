import Maths.SixSpeciesClassification.BulkDistinctResidents

/-! The B01 four-input family: the bulk distinct literal matrix with one further
optional input `x = M[5][4]`, and the base entry `a` allowed to vanish.

Every face of the `x`-matrix is a face of the base matrix at shifted `p`:
on faces without species 1 and 4 the term `x*(s4-1)` equals `(p+x)`-shift, and on
faces with species 1 resident it equals the `(p+x/c)`-shift. Face 28 is unchanged
except for its row 5. This lets the base resident identities be reused verbatim. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

/-- Base positivity with `a` allowed to vanish. -/
structure Base (z : Parameters) : Prop where
  a : 0 ≤ z.a
  b : 0 < z.b
  c : 0 < z.c
  d : 0 < z.d
  e : 0 < z.e
  f : 0 < z.f
  g : 0 < z.g
  h : 0 < z.h
  i : 0 < z.i
  j : 0 < z.j
  k : 0 < z.k
  l : 0 < z.l
  m : 0 ≤ z.m
  n : 0 ≤ z.n
  t : 0 ≤ z.t
  p : 0 ≤ z.p

/-- Replace `p` by `p+δ`. -/
def shiftP (z : Parameters) (δ : ℝ) : Parameters := { z with p := z.p+δ }

/-- Growth of the matrix with the extra entry `x` at row 5, column 4. -/
def growthX (z : Parameters) (x : ℝ) (s : State) : State :=
  fun i => growth z s i + if i = 5 then x*(s 4-1) else 0

structure FacePhysicalX (z : Parameters) (x : ℝ) (mask : ℕ) (s : State) : Prop where
  absent : ∀ i, ¬Present mask i → s i=0
  positive : ∀ i, Present mask i → 0<s i
  resident : ∀ i, Present mask i → growthX z x s i=0

theorem Base.shift {z : Parameters} (hz : Base z) {δ : ℝ} (hδ : 0 ≤ δ) : Base (shiftP z δ) := by
  refine ⟨hz.a,hz.b,hz.c,hz.d,hz.e,hz.f,hz.g,hz.h,hz.i,hz.j,hz.k,hz.l,hz.m,hz.n,hz.t,?_⟩
  show 0 ≤ z.p+δ
  have := hz.p; linarith

theorem growthX_ne5 (z : Parameters) (x : ℝ) (s : State) {i : Fin 6} (hi : i ≠ 5) :
    growthX z x s i = growth z s i := by
  simp [growthX,hi]

theorem growthX_5 (z : Parameters) (x : ℝ) (s : State) :
    growthX z x s 5 = growth z s 5 + x*(s 4-1) := by
  simp [growthX]

/-- Faces without species 1 and 4: `x` is the shift `p ↦ p+x`. -/
theorem growthX_shift_of_absent (z : Parameters) (x : ℝ) (s : State)
    (h1 : s 1=0) (h4 : s 4=0) : growthX z x s = growth (shiftP z x) s := by
  funext i
  fin_cases i <;> (simp [growthX,growth,shiftP,h1,h4]; try ring)

/-- Faces with species 1 resident: `x` is the shift `p ↦ p+x/c`. -/
theorem growthX_shift_of_res1 (z : Parameters) (x : ℝ) (s : State)
    (hc : z.c ≠ 0) (h1 : growth z s 1=0) : growthX z x s = growth (shiftP z (x/z.c)) s := by
  have hs : s 1-1 = z.c*(s 4-1) := by
    simp [growth] at h1; linarith
  funext i
  fin_cases i
  all_goals simp [growthX,growth,shiftP]
  · rw [hs]; field_simp; ring

theorem physical_shift_of_absent {z : Parameters} {x : ℝ} {mask : ℕ} {s : State}
    (hs : FacePhysicalX z x mask s) (h1 : ¬Present mask 1) (h4 : ¬Present mask 4) :
    FacePhysical (shiftP z x) mask s := by
  have heq := growthX_shift_of_absent z x s (hs.absent 1 h1) (hs.absent 4 h4)
  exact ⟨hs.absent, hs.positive, fun i hi => by rw [← heq]; exact hs.resident i hi⟩

theorem physical_shift_of_res1 {z : Parameters} {x : ℝ} {mask : ℕ} {s : State}
    (hc : z.c ≠ 0) (hs : FacePhysicalX z x mask s) (h1 : Present mask 1) :
    FacePhysical (shiftP z (x/z.c)) mask s := by
  have hr1 : growth z s 1=0 := by
    rw [← growthX_ne5 z x s (by decide)]; exact hs.resident 1 h1
  have heq := growthX_shift_of_res1 z x s hc hr1
  exact ⟨hs.absent, hs.positive, fun i hi => by rw [← heq]; exact hs.resident i hi⟩

/-- Face 28: residents 2,3,4 do not involve row 5, so the face is the base face. -/
theorem physical28_base {z : Parameters} {x : ℝ} {s : State}
    (hs : FacePhysicalX z x 28 s) : FacePhysical z 28 s := by
  refine ⟨hs.absent, hs.positive, fun i hi => ?_⟩
  have h5 : i ≠ 5 := by
    intro h; subst h; exact absurd hi (by decide)
  rw [← growthX_ne5 z x s h5]; exact hs.resident i hi

/-- Face 27 without species 0 is face 26: rows 1, 3 and 4 do not involve species 0. -/
theorem physicalX26_of_27 {z : Parameters} {x : ℝ} {s : State} (hs : FacePhysicalX z x 27 s) :
    FacePhysicalX z x 26 (Function.update s 0 0) := by
  have h1 := hs.resident 1 (by decide)
  have h3 := hs.resident 3 (by decide)
  have h4 := hs.resident 4 (by decide)
  have p1 := hs.positive 1 (by decide)
  have p3 := hs.positive 3 (by decide)
  have p4 := hs.positive 4 (by decide)
  have a2 := hs.absent 2 (by decide)
  have a5 := hs.absent 5 (by decide)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases i
    · simp
    all_goals first
      | exact absurd (by decide) hi
      | simpa [Function.update] using a2
      | simpa [Function.update] using a5
  · fin_cases i
    all_goals first
      | exact absurd hi (by decide)
      | simpa [Function.update] using p1
      | simpa [Function.update] using p3
      | simpa [Function.update] using p4
  · fin_cases i
    all_goals first
      | exact absurd hi (by decide)
      | simpa [growthX, growth, Function.update] using h1
      | simpa [growthX, growth, Function.update] using h3
      | simpa [growthX, growth, Function.update] using h4

end Maths.SixSpeciesClassification.B01Pooled

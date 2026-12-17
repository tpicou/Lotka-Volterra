import Maths.SixSpeciesClassification.Hybrid.DualEightLaw

/-! Input in local coordinates. The deficit vector at a face is one minus
the population divided by the positive equilibrium, not the population.
The growth rows are in units of the corresponding positive row speeds.
No signs are imposed on missing growth rates. -/
namespace Maths.SixSpeciesClassification.Hybrid.DualEight
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Pop := Fin 6 → ℝ

def masks : List ℕ := [6,22,38,37,44,48,49,52]

def total (f : ℕ → ℝ) :=
  (f 6 + f 22 + f 38) + (f 37 + f 44 + (f 48 + f 49 + f 52))

namespace Params

variable (p : Params) (z : Pop)

def g0 := z 0+p.u*z 2+p.d*z 3-p.R*z 4+p.e*z 5
def g1 := z 1-p.f*z 2-p.r*z 3
def g2 := -p.a*z 0+p.b*z 1+z 2+p.i*z 3-p.L*z 4+p.k*z 5
def g3 := z 3-p.l*z 5
def g4 := z 4+p.m*z 5
def g5 := -p.h*z 1-p.n*z 2+p.s*z 3-p.p*z 4+z 5

def growth (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => p.g0 z
  | 1 => p.g1 z
  | 2 => p.g2 z
  | 3 => p.g3 z
  | 4 => p.g4 z
  | _ => p.g5 z

end Params

structure Faces (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) : Prop where
  nn : ∀ m ∈ masks, 0 ≤ w m
  mass : 0 < total w
  absent : ∀ m ∈ masks, ∀ i : Fin 6, m.testBit i.val = false → x m i = 1
  resident : ∀ m ∈ masks, ∀ i : Fin 6, m.testBit i.val = true → p.growth (x m) i = 0
  feasible : ∀ m ∈ masks, 0 < w m → ∀ i : Fin 6, m.testBit i.val = true → x m i < 1
  mean : ∀ i, total (fun m => w m * p.growth (x m) i) ≤ 0

def Z (w : ℕ → ℝ) (x : ℕ → Pop) (m : ℕ) : Pop := fun i => w m * x m i

def data (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) : Data p :=
  ⟨w 6,w 22,w 38,w 37,w 44,w 48+w 49,w 52,
    Z w x 6 2+Z w x 22 2,Z w x 38 2,Z w x 38 5,
    Z w x 37 2,Z w x 37 5,Z w x 37 0,x 44 2,x 44 5,
    w 48+Z w x 49 0,Z w x 48 5+Z w x 49 5,
    w 48+w 49+Z w x 52 2,Z w x 48 5+Z w x 49 5+Z w x 52 5⟩

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem Params.scale (p : Params) (v : Pop) (a : ℝ) (i : Fin 6) :
    p.growth (fun j => a*v j) i = a*p.growth v i := by
  have cases6 : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
  rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl
  · change p.g0 (fun j => a*v j) = a*p.g0 v
    unfold g0
    ring
  · change p.g1 (fun j => a*v j) = a*p.g1 v
    unfold g1
    ring
  · change p.g2 (fun j => a*v j) = a*p.g2 v
    unfold g2
    ring
  · change p.g3 (fun j => a*v j) = a*p.g3 v
    unfold g3
    ring
  · change p.g4 (fun j => a*v j) = a*p.g4 v
    unfold g4
    ring
  · change p.g5 (fun j => a*v j) = a*p.g5 v
    unfold g5
    ring

theorem Faces.off (h : Faces p w x) (m : ℕ) (hm : m ∈ masks) (i : Fin 6)
    (e : m.testBit i.val = false) : Z w x m i = w m := by
  rw [Z,h.absent m hm i e,mul_one]

theorem Faces.res (h : Faces p w x) (m : ℕ) (hm : m ∈ masks) (i : Fin 6)
    (e : m.testBit i.val = true) : p.growth (Z w x m) i = 0 := by
  change p.growth (fun j => w m * x m j) i = 0
  rw [p.scale,h.resident m hm i e,mul_zero]

theorem Faces.bound (h : Faces p w x) (m : ℕ) (hm : m ∈ masks) (i : Fin 6)
    (e : m.testBit i.val = true) : Z w x m i ≤ w m := by
  unfold Z
  rcases (h.nn m hm).eq_or_lt with z|pos
  · rw [← z,zero_mul]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.feasible m hm pos i e).le pos.le

theorem Faces.sum_rows (h : Faces p w x) (i : Fin 6) :
    total (fun m => p.growth (Z w x m) i) ≤ 0 := by
  change total (fun m => p.growth (fun j => w m * x m j) i) ≤ 0
  simp only [Params.scale]
  exact h.mean i

theorem Params.sum_rate (p : Params) (z : ℕ → Pop) (i : Fin 6) :
    p.growth (fun j => total (fun m => z m j)) i = total (fun m => p.growth (z m) i) := by
  have cases6 : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
  rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl
  · change p.g0 (fun j => total (fun m => z m j)) = total (fun m => p.g0 (z m))
    unfold g0 total
    ring
  · change p.g1 (fun j => total (fun m => z m j)) = total (fun m => p.g1 (z m))
    unfold g1 total
    ring
  · change p.g2 (fun j => total (fun m => z m j)) = total (fun m => p.g2 (z m))
    unfold g2 total
    ring
  · change p.g3 (fun j => total (fun m => z m j)) = total (fun m => p.g3 (z m))
    unfold g3 total
    ring
  · change p.g4 (fun j => total (fun m => z m j)) = total (fun m => p.g4 (z m))
    unfold g4 total
    ring
  · change p.g5 (fun j => total (fun m => z m j)) = total (fun m => p.g5 (z m))
    unfold g5 total
    ring

theorem Faces.y_A (h : Faces p w x) (m : ℕ) (hm : m ∈ masks)
    (hy : m.testBit 1 = true) (ht : m.testBit 3 = false) :
    Z w x m 1 = p.f*Z w x m 2+p.r*w m := by
  have g : p.g1 (Z w x m) = 0 := h.res m hm 1 hy
  rw [Params.g1,h.off m hm 3 ht] at g
  linarith only [g]

theorem Faces.h_D (h : Faces p w x) (m : ℕ) (hm : m ∈ masks)
    (he : m.testBit 4 = true) : Z w x m 4 = -(p.m*Z w x m 5) := by
  have g : p.g4 (Z w x m) = 0 := h.res m hm 4 he
  unfold Params.g4 at g
  linarith only [g]

theorem Faces.t_C (h : Faces p w x) :
    Z w x 44 3 = p.l*Z w x 44 5 := by
  have g : p.g3 (Z w x 44) = 0 := h.res 44 (by decide +kernel) 3 rfl
  unfold Params.g3 at g
  linarith only [g]

theorem Faces.h_L (h : Faces p w x) : Z w x 22 4 = -(p.m*w 22) := by
  rw [h.h_D 22 (by decide +kernel) rfl,h.off 22 (by decide +kernel) 5 rfl]

/-- Identifications for the six total deficits. -/
theorem Faces.moments (h : Faces p w x) :
    total (fun m => Z w x m 0) = (data p w x).J ∧
    total (fun m => Z w x m 1) = (data p w x).Y ∧
    total (fun m => Z w x m 2) = (data p w x).X ∧
    total (fun m => Z w x m 3) = (data p w x).T ∧
    total (fun m => Z w x m 4) = (data p w x).H ∧
    total (fun m => Z w x m 5) = (data p w x).V := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · dsimp only [total]
    rw [h.off 6 (by decide +kernel) 0 rfl,
      h.off 22 (by decide +kernel) 0 rfl,
      h.off 38 (by decide +kernel) 0 rfl,
      h.off 44 (by decide +kernel) 0 rfl,
      h.off 48 (by decide +kernel) 0 rfl,
      h.off 52 (by decide +kernel) 0 rfl]
    dsimp only [Data.J,Data.JD,Data.wA,Data.wL,data]
    unfold Z
    ring
  · dsimp only [total]
    rw [h.y_A 6 (by decide +kernel) rfl rfl,
      h.y_A 22 (by decide +kernel) rfl rfl,
      h.y_A 38 (by decide +kernel) rfl rfl,
      h.off 37 (by decide +kernel) 1 rfl,
      h.off 44 (by decide +kernel) 1 rfl,
      h.off 48 (by decide +kernel) 1 rfl,
      h.off 49 (by decide +kernel) 1 rfl,
      h.off 52 (by decide +kernel) 1 rfl]
    dsimp only [Data.Y,Data.XA,Data.wN,Data.wD,Data.wA,Data.wL,data]
    unfold Z
    ring
  · dsimp only [total]
    rw [h.off 48 (by decide +kernel) 2 rfl,
      h.off 49 (by decide +kernel) 2 rfl]
    dsimp only [Data.X,Data.XA,Data.XN,Data.XC,data]
    unfold Z
    ring
  · dsimp only [total]
    rw [h.off 6 (by decide +kernel) 3 rfl,
      h.off 22 (by decide +kernel) 3 rfl,
      h.off 38 (by decide +kernel) 3 rfl,
      h.off 37 (by decide +kernel) 3 rfl,
      h.t_C,
      h.off 48 (by decide +kernel) 3 rfl,
      h.off 49 (by decide +kernel) 3 rfl,
      h.off 52 (by decide +kernel) 3 rfl]
    dsimp only [Data.T,Data.wA,Data.wL,Data.TN,Data.wD,Data.VC,data]
    unfold Z
    ring
  · dsimp only [total]
    rw [h.off 6 (by decide +kernel) 4 rfl,
      h.h_L,
      h.off 38 (by decide +kernel) 4 rfl,
      h.off 37 (by decide +kernel) 4 rfl,
      h.off 44 (by decide +kernel) 4 rfl,
      h.h_D 48 (by decide +kernel) rfl,
      h.h_D 49 (by decide +kernel) rfl,
      h.h_D 52 (by decide +kernel) rfl]
    dsimp only [Data.H,Data.HA,Data.HL,Data.HN,data]
    unfold Z
    ring
  · dsimp only [total]
    rw [h.off 6 (by decide +kernel) 5 rfl,
      h.off 22 (by decide +kernel) 5 rfl]
    dsimp only [Data.V,Data.VA,Data.VN,Data.VC,Data.wL,data]
    unfold Z
    ring

theorem Faces.means (h : Faces p w x) :
    (data p w x).J+p.u*(data p w x).X+p.d*(data p w x).T-p.R*(data p w x).H+p.e*(data p w x).V ≤ 0 ∧
    (data p w x).Y-p.f*(data p w x).X-p.r*(data p w x).T ≤ 0 ∧
    -p.a*(data p w x).J+p.b*(data p w x).Y+(data p w x).X+p.i*(data p w x).T-p.L*(data p w x).H+p.k*(data p w x).V ≤ 0 ∧
    (data p w x).T-p.l*(data p w x).V ≤ 0 ∧
    (data p w x).H+p.m*(data p w x).V ≤ 0 ∧
    (data p w x).V-p.h*(data p w x).Y-p.n*(data p w x).X+p.s*(data p w x).T-p.p*(data p w x).H ≤ 0 := by
  obtain ⟨ej,ey,ex,et,eh,ev⟩ := h.moments
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have g := h.sum_rows 0
    rw [← p.sum_rate] at g
    change p.g0 (fun j => total (fun m => Z w x m j)) ≤ 0 at g
    rw [Params.g0,ej,ex,et,eh,ev] at g
    exact g
  · have g := h.sum_rows 1
    rw [← p.sum_rate] at g
    change p.g1 (fun j => total (fun m => Z w x m j)) ≤ 0 at g
    rw [Params.g1,ey,ex,et] at g
    exact g
  · have g := h.sum_rows 2
    rw [← p.sum_rate] at g
    change p.g2 (fun j => total (fun m => Z w x m j)) ≤ 0 at g
    rw [Params.g2,ej,ey,ex,et,eh,ev] at g
    exact g
  · have g := h.sum_rows 3
    rw [← p.sum_rate] at g
    change p.g3 (fun j => total (fun m => Z w x m j)) ≤ 0 at g
    rw [Params.g3,et,ev] at g
    exact g
  · have g := h.sum_rows 4
    rw [← p.sum_rate] at g
    change p.g4 (fun j => total (fun m => Z w x m j)) ≤ 0 at g
    rw [Params.g4,eh,ev] at g
    exact g
  · have g := h.sum_rows 5
    rw [← p.sum_rate] at g
    change p.g5 (fun j => total (fun m => Z w x m j)) ≤ 0 at g
    rw [Params.g5,ey,ex,et,eh,ev] at g
    linarith only [g]

open Lean Elab Command in
run_cmd do
  for decl in #[``Params.scale, ``Faces.off, ``Faces.res, ``Faces.bound, ``Faces.sum_rows, ``Params.sum_rate, ``Faces.y_A, ``Faces.h_D, ``Faces.t_C, ``Faces.h_L, ``Faces.moments, ``Faces.means] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.DualEight

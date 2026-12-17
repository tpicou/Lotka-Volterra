import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Growth on the eight optional faces of point 1745.
A deficit is one minus the population divided by the positive equilibrium
coordinate. Each row is normalized by its positive speed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Pop := Fin 6 → ℝ

def masks : List ℕ := [22,23,28,29,35,38,56,58]

def total (f : ℕ → ℝ) :=
  (f 22 + f 23 + f 28 + f 29) + (f 35 + f 38 + f 56 + f 58)

structure Params where
  a05 : ℝ
  a13 : ℝ
  a14 : ℝ
  a15 : ℝ
  a20 : ℝ
  a21 : ℝ
  a25 : ℝ
  a34 : ℝ
  a41 : ℝ
  a42 : ℝ
  a43 : ℝ
  a50 : ℝ
  a52 : ℝ
  a53 : ℝ
  a54 : ℝ
  h05 : 0 ≤ a05
  h13 : 0 ≤ a13
  h14 : 0 ≤ a14
  h15 : 0 ≤ a15
  h20 : 0 ≤ a20
  h21 : 0 ≤ a21
  h25 : 0 ≤ a25
  h34 : 0 ≤ a34
  h41 : 0 ≤ a41
  h42 : 0 ≤ a42
  h43 : 0 ≤ a43
  h50 : 0 ≤ a50
  h52 : 0 ≤ a52
  h53 : 0 ≤ a53
  h54 : 0 ≤ a54

namespace Params

variable (p : Params) (z : Pop)

def g0 := z 0 + p.a05*z 5
def g1 := z 1 - p.a13*z 3 - p.a14*z 4 - p.a15*z 5
def g2 := z 2 - p.a20*z 0 + p.a21*z 1 + p.a25*z 5
def g3 := z 3 - p.a34*z 4
def g4 := z 4 + p.a41*z 1 - p.a42*z 2 + p.a43*z 3
def g5 := z 5 - p.a50*z 0 - p.a52*z 2 - p.a53*z 3 - p.a54*z 4

def G (i : Fin 6) : ℝ :=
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
  resident : ∀ m ∈ masks, ∀ i : Fin 6, m.testBit i.val = true → p.G (x m) i = 0
  feasible : ∀ m ∈ masks, 0 < w m → ∀ i : Fin 6, m.testBit i.val = true → x m i < 1
  mean : ∀ i, total (fun m => w m * p.G (x m) i) ≤ 0

theorem Params.scale (p : Params) (v : Pop) (a : ℝ) (i : Fin 6) :
    p.G (fun j => a*v j) i = a*p.G v i := by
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

theorem Params.diff_rate (p : Params) (a b : Pop) (i : Fin 6) :
    p.G (fun j => a j - b j) i = p.G a i - p.G b i := by
  have cases6 : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
  rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl
  · change p.g0 (fun j => a j - b j) = p.g0 a - p.g0 b
    unfold g0
    ring
  · change p.g1 (fun j => a j - b j) = p.g1 a - p.g1 b
    unfold g1
    ring
  · change p.g2 (fun j => a j - b j) = p.g2 a - p.g2 b
    unfold g2
    ring
  · change p.g3 (fun j => a j - b j) = p.g3 a - p.g3 b
    unfold g3
    ring
  · change p.g4 (fun j => a j - b j) = p.g4 a - p.g4 b
    unfold g4
    ring
  · change p.g5 (fun j => a j - b j) = p.g5 a - p.g5 b
    unfold g5
    ring

open Lean Elab Command in
run_cmd do
  for decl in #[``Params.scale, ``Params.diff_rate] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745

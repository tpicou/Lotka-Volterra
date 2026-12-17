import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Growth on the eight optional faces of point 1702.
A deficit is one minus the population divided by the positive equilibrium
coordinate. Each row is normalized by its positive speed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1702
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Pop := Fin 6 → ℝ

def masks : List ℕ := [18,22,40,42,49,50,52,56]

def total (f : ℕ → ℝ) :=
  (f 18 + f 22 + f 49 + f 50) + (f 40 + f 42 + f 52 + f 56)

structure Params where
  a02 : ℝ
  a04 : ℝ
  a13 : ℝ
  a14 : ℝ
  a15 : ℝ
  a20 : ℝ
  a24 : ℝ
  a25 : ℝ
  a35 : ℝ
  a41 : ℝ
  a43 : ℝ
  a45 : ℝ
  a52 : ℝ
  a53 : ℝ
  a54 : ℝ
  h02 : 0 ≤ a02
  h04 : 0 ≤ a04
  h13 : 0 ≤ a13
  h14 : 0 ≤ a14
  h15 : 0 ≤ a15
  h20 : 0 ≤ a20
  h24 : 0 ≤ a24
  h25 : 0 ≤ a25
  h35 : 0 ≤ a35
  h41 : 0 ≤ a41
  h43 : 0 ≤ a43
  h45 : 0 ≤ a45
  h52 : 0 ≤ a52
  h53 : 0 ≤ a53
  h54 : 0 ≤ a54

namespace Params

variable (p : Params) (z : Pop)

def g0 := z 0 - p.a02*z 2 - p.a04*z 4
def g1 := z 1 - p.a13*z 3 + p.a14*z 4 - p.a15*z 5
def g2 := z 2 + p.a20*z 0 + p.a24*z 4 + p.a25*z 5
def g3 := z 3 - p.a35*z 5
def g4 := z 4 - p.a41*z 1 - p.a43*z 3 - p.a45*z 5
def g5 := z 5 - p.a52*z 2 + p.a53*z 3 + p.a54*z 4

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
end Maths.SixSpeciesClassification.Hybrid.Opt1702

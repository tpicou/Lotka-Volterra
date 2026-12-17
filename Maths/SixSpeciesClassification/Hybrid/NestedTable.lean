import Maths.SixSpeciesClassification.Hybrid.NestedCore

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

def row (p : Params) (z : Pop) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => g0 p z
  | 1 => g1 p z
  | 2 => g2 p z
  | 3 => g3 p z
  | 4 => g4 p z
  | _ => g5 p z

structure Normal (p : Params) : Prop where
  r0 : p.r 0 = 1 - p.a + p.b + p.c
  r1 : p.r 1 = 1 - p.u + p.d
  r2 : p.r 2 = 1 - p.e
  r3 : p.r 3 = 1 + p.f - p.g - p.h
  r4 : p.r 4 = 1 - p.j + p.k + p.l + p.m
  r5 : p.r 5 = 1 - p.n - p.v - p.p
  au : p.a = 0 ∨ p.u = 0
  hv : p.h = 0 ∨ p.v = 0
  uv : p.u = 0 ∨ p.v = 0

structure F25 (p : Params) (z : Pop) : Prop where
  x0 : 0 < z 0
  r0 : g0 p z = 0
  x1 : z 1 = 0
  x2 : z 2 = 0
  x3 : 0 < z 3
  r3 : g3 p z = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : z 5 = 0

structure F27 (p : Params) (z : Pop) : Prop where
  x0 : 0 < z 0
  r0 : g0 p z = 0
  x1 : 0 < z 1
  r1 : g1 p z = 0
  x2 : z 2 = 0
  x3 : 0 < z 3
  r3 : g3 p z = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : z 5 = 0

structure F28 (p : Params) (z : Pop) : Prop where
  x0 : z 0 = 0
  x1 : z 1 = 0
  x2 : 0 < z 2
  r2 : g2 p z = 0
  x3 : 0 < z 3
  r3 : g3 p z = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : z 5 = 0

structure F30 (p : Params) (z : Pop) : Prop where
  x0 : z 0 = 0
  x1 : 0 < z 1
  r1 : g1 p z = 0
  x2 : 0 < z 2
  r2 : g2 p z = 0
  x3 : 0 < z 3
  r3 : g3 p z = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : z 5 = 0

structure F34 (p : Params) (z : Pop) : Prop where
  x0 : z 0 = 0
  x1 : 0 < z 1
  r1 : g1 p z = 0
  x2 : z 2 = 0
  x3 : z 3 = 0
  x4 : z 4 = 0
  x5 : 0 < z 5
  r5 : g5 p z = 0

structure F35 (p : Params) (z : Pop) : Prop where
  x0 : 0 < z 0
  r0 : g0 p z = 0
  x1 : 0 < z 1
  r1 : g1 p z = 0
  x2 : z 2 = 0
  x3 : z 3 = 0
  x4 : z 4 = 0
  x5 : 0 < z 5
  r5 : g5 p z = 0

structure F49 (p : Params) (z : Pop) : Prop where
  x0 : 0 < z 0
  r0 : g0 p z = 0
  x1 : z 1 = 0
  x2 : z 2 = 0
  x3 : z 3 = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : 0 < z 5
  r5 : g5 p z = 0

structure F50 (p : Params) (z : Pop) : Prop where
  x0 : z 0 = 0
  x1 : 0 < z 1
  r1 : g1 p z = 0
  x2 : z 2 = 0
  x3 : z 3 = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : 0 < z 5
  r5 : g5 p z = 0

structure F60 (p : Params) (z : Pop) : Prop where
  x0 : z 0 = 0
  x1 : z 1 = 0
  x2 : 0 < z 2
  r2 : g2 p z = 0
  x3 : 0 < z 3
  r3 : g3 p z = 0
  x4 : 0 < z 4
  r4 : g4 p z = 0
  x5 : 0 < z 5
  r5 : g5 p z = 0

structure Table (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) : Prop where
  norm : Normal p
  nn : ∀ m, 0 ≤ w m
  total : w 25 + w 27 + w 28 + w 30 + w 34 + w 35 + w 49 + w 50 + w 60 = 1
  mean : ∀ i, w 25 * row p (x 25) i +
    w 27 * row p (x 27) i +
    w 28 * row p (x 28) i +
    w 30 * row p (x 30) i +
    w 34 * row p (x 34) i +
    w 35 * row p (x 35) i +
    w 49 * row p (x 49) i +
    w 50 * row p (x 50) i +
    w 60 * row p (x 60) i ≤ 0
  f25 : 0 < w 25 → F25 p (x 25)
  f27 : 0 < w 27 → F27 p (x 27)
  f28 : 0 < w 28 → F28 p (x 28)
  f30 : 0 < w 30 → F30 p (x 30)
  f34 : 0 < w 34 → F34 p (x 34)
  f35 : 0 < w 35 → F35 p (x 35)
  f49 : 0 < w 49 → F49 p (x 49)
  f50 : 0 < w 50 → F50 p (x 50)
  f60 : 0 < w 60 → F60 p (x 60)
  gain : ∀ m, 0 < w m → ∃ i, 0 < row p (x m) i
  pairA : 0 < w 25 → 0 < w 27 → 0 < g1 p (x 25)
  pairB : 0 < w 28 → 0 < w 30 → 0 < g1 p (x 28)
  pairC : 0 < w 49 → 0 < w 50 → 0 < g1 p (x 49) ∨ 0 < g0 p (x 50)
  pairE : 0 < w 49 → 0 < w 35 → 0 < g1 p (x 49) ∨ 0 < g4 p (x 35)
  pair3450 : 0 < w 34 → 0 < w 50 → 0 < g4 p (x 34)
  pair5060 : 0 < w 50 → 0 < w 60 → 0 < g1 p (x 60) ∨ 0 < g2 p (x 50) ∨ 0 < g3 p (x 50)
  pair3550 : 0 < w 35 → 0 < w 50 → 0 < g0 p (x 50) ∨ 0 < g4 p (x 35)
  pair3460 : 0 < w 34 → 0 < w 60 → 0 < g1 p (x 60) ∨ 0 < g2 p (x 34) ∨ 0 < g3 p (x 34) ∨ 0 < g4 p (x 34)
  pair2860 : 0 < w 28 → 0 < w 60 → 0 < g5 p (x 28)

theorem Table.occupied {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop} (h : Table p w x) :
    0 < w 25 ∨ 0 < w 27 ∨ 0 < w 28 ∨ 0 < w 30 ∨ 0 < w 34 ∨ 0 < w 35 ∨ 0 < w 49 ∨ 0 < w 50 ∨ 0 < w 60 := by
  by_contra! bad
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := bad
  linarith only [h.total,a,b,c,d,e,f,g,i,j]

open Lean Elab Command in
run_cmd do
  for decl in #[``Table.occupied] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested

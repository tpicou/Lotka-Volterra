import Maths.SixSpeciesClassification.Hybrid.PortfolioFourResident
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFirst
open Maths.Counterexample
open PortfolioFourResident
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

structure Piece (t : Gains) where
  w : ℝ
  x : State
  z : State
  nn : 0 ≤ w
  zero : w = 0 → ∀ i, x i = 0
  eq : Equations t x z

structure System (t : Gains) (q : State) where
  a : Piece t
  b : Piece t
  c : Piece t
  d : Piece t
  e : Piece t
  f : Piece t
  g : Piece t
  h : Piece t
  pa : a.x 0 = a.w*q 0 ∧ a.z 1 = 0 ∧ a.z 2 = 0 ∧ a.x 3 = a.w*q 3 ∧ a.x 4 = a.w*q 4 ∧ a.x 5 = a.w*q 5
  pb : b.x 0 = b.w*q 0 ∧ b.z 1 = 0 ∧ b.z 2 = 0 ∧ b.x 3 = b.w*q 3 ∧ b.z 4 = 0 ∧ b.x 5 = b.w*q 5
  pc : c.x 0 = c.w*q 0 ∧ c.z 1 = 0 ∧ c.z 2 = 0 ∧ c.x 3 = c.w*q 3 ∧ c.x 4 = c.w*q 4 ∧ c.z 5 = 0
  pd : d.z 0 = 0 ∧ d.x 1 = d.w*q 1 ∧ d.z 2 = 0 ∧ d.x 3 = d.w*q 3 ∧ d.x 4 = d.w*q 4 ∧ d.z 5 = 0
  pe : e.x 0 = e.w*q 0 ∧ e.x 1 = e.w*q 1 ∧ e.z 2 = 0 ∧ e.z 3 = 0 ∧ e.x 4 = e.w*q 4 ∧ e.z 5 = 0
  pf : f.x 0 = f.w*q 0 ∧ f.x 1 = f.w*q 1 ∧ f.x 2 = f.w*q 2 ∧ f.x 3 = f.w*q 3 ∧ f.z 4 = 0 ∧ f.z 5 = 0
  pg : g.z 0 = 0 ∧ g.x 1 = g.w*q 1 ∧ g.x 2 = g.w*q 2 ∧ g.x 3 = g.w*q 3 ∧ g.z 4 = 0 ∧ g.z 5 = 0
  ph : h.x 0 = h.w*q 0 ∧ h.x 1 = h.w*q 1 ∧ h.z 2 = 0 ∧ h.x 3 = h.w*q 3 ∧ h.z 4 = 0 ∧ h.z 5 = 0
  mass : a.w+b.w+c.w+d.w+e.w+f.w+g.w+h.w = 1
  mean : ∀ i, a.z i+b.z i+c.z i+d.z i+e.z i+f.z i+g.z i+h.z i ≤ 0

theorem System.mean5 {t : Gains} {q : State} (s : System t q) : s.a.z 5+s.b.z 5 ≤ 0 := by
  have h := s.mean 5
  simpa only [s.pc.2.2.2.2.2,s.pd.2.2.2.2.2,s.pe.2.2.2.2.2,s.pf.2.2.2.2.2,
    s.pg.2.2.2.2.2,s.ph.2.2.2.2.2,add_zero] using h

open Lean Elab Command in
run_cmd do
  for decl in #[``System.mean5] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.PortfolioFirst

import Maths.SixSpeciesClassification.Hybrid.FilteredSystem

/-! Local face mixtures in the original six coordinates.
x m i is the deficit at face m and species i. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
noncomputable section
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace System
def G (p : System) (x : Pop) (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => p.G0 x
  | 1 => p.G1 x
  | 2 => p.G2 x
  | 3 => p.G3 x
  | 4 => p.G4 x
  | _ => p.G5 x

def Host1706 (p : System) : Prop :=
  0 ≤ p.a ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧ 0 ≤ p.h ∧ 0 ≤ p.l ∧ p.m = 0
def Host1723 (p : System) : Prop :=
  p.a ≤ 0 ∧ p.d = 0 ∧ p.e ≤ 0 ∧ p.h ≤ 0 ∧ p.l ≤ 0 ∧ 0 ≤ p.m
end System

def total (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | m::ms => f m + total f ms

structure Pool (p : System) (ms : List ℕ) (w : ℕ → ℝ) (x : ℕ → Pop) : Prop where
  reversal : ∀ d : Pop, (∃ i, d i ≠ 0) → ∃ i, 0 < d i * p.G d i
  nn : ∀ m ∈ ms, 0 ≤ w m
  occupied : ∃ m ∈ ms, 0 < w m
  absent : ∀ m ∈ ms, ∀ i : Fin 6, m.testBit i.val = false → x m i = 1
  resident : ∀ m ∈ ms, ∀ i : Fin 6, m.testBit i.val = true → p.G (x m) i = 0
  feasible : ∀ m ∈ ms, 0 < w m → ∀ i : Fin 6, m.testBit i.val = true → x m i < 1
  mean : ∀ i : Fin 6, total (fun m => w m * p.G (x m) i) ms ≤ 0

private theorem positive_total (f : ℕ → ℝ) (ms : List ℕ)
    (nn : ∀ m ∈ ms, 0 ≤ f m) :
    0 ≤ total f ms ∧ (∀ m ∈ ms, 0 < f m → 0 < total f ms) := by
  induction ms with
  | nil => simp [total]
  | cons n ns ih =>
    obtain ⟨na,nb⟩ := ih (fun m hm => nn m (List.mem_cons_of_mem _ hm))
    have a := nn n (by simp)
    refine ⟨add_nonneg a na,?_⟩
    intro m hm pos
    rcases List.mem_cons.mp hm with rfl|t
    · exact add_pos_of_pos_of_nonneg pos na
    · exact add_pos_of_nonneg_of_pos a (nb m t pos)

theorem Pool.loss {p : System} {ms : List ℕ} {w : ℕ → ℝ} {x : ℕ → Pop}
    (h : Pool p ms w x) :
    ∀ m ∈ ms, ∀ i : Fin 6, m.testBit i.val = false → 0 < w m → 0 < p.G (x m) i →
    ∃ n ∈ ms, n.testBit i.val = false ∧ 0 < w n ∧ p.G (x n) i < 0 := by
  intro m hm i _ wm g
  by_contra no
  have nn : ∀ n ∈ ms, 0 ≤ w n * p.G (x n) i := by
    intro n hn
    rcases (h.nn n hn).eq_or_lt with e | pos
    · rw [← e,zero_mul]
    apply mul_nonneg pos.le
    cases z : n.testBit i.val with
    | false => exact le_of_not_gt fun bad => no ⟨n,hn,z,pos,bad⟩
    | true => exact (h.resident n hn i z).symm.le
  exact (h.mean i).not_gt ((positive_total (fun n => w n * p.G (x n) i) ms nn).2 m hm
    (mul_pos wm g))

open Lean Elab Command in
run_cmd do
  for decl in #[``Pool.loss] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
